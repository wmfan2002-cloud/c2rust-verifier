"""Content-addressed persistent SMT proof cache for C-to-Rust Verifier v1.5.

SOUNDNESS INVARIANTS:
  1. Cache keys are SHA-256 digests over:
     - Full C project source & header contents (sorted relative paths + file SHA-256)
     - Full Rust crate source & Cargo.toml/Cargo.lock contents
     - Canonicalized mapping entry + contract spec + compiler/profile flags
     - Canonicalized compositional callee summary digests (invalidates callers automatically!)
     - Exact SHA-256 of every verifier checker module in `automatch/`
     - Exact tool versions (`clang`, `rustc`, `cvc5`)
  2. Any 1-byte change to C source, Rust source, contract, callee summary, flags, or
     verifier implementation produces a strictly different SHA-256 cache key (guaranteed miss).
  3. Cache ONLY stores completed verification records with intact evidence metadata;
     never weakens contracts or skips validation on uncached inputs.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import threading
import time

CACHE_SCHEMA_VERSION = 5
_TOOL_VERSION_CACHE: dict[str, str] | None = None
_CHECKER_DIGEST_CACHE: str | None = None
_LOCK = threading.Lock()

def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def compute_checker_digest(force_refresh: bool = False) -> str:
    """Compute SHA-256 over all verifier checking modules so code edits auto-invalidate cache."""
    global _CHECKER_DIGEST_CACHE
    with _LOCK:
        pkg_root = Path(__file__).resolve().parent
        h = hashlib.sha256()
        for rel in sorted(p.relative_to(pkg_root).as_posix() for p in pkg_root.rglob("*.py")):
            p = pkg_root / rel
            if p.is_file():
                h.update(rel.encode("utf-8"))
                h.update(b"\x00")
                h.update(_sha256_file(p).encode("ascii"))
                h.update(b"\n")
        digest = h.hexdigest()
        _CHECKER_DIGEST_CACHE = digest
        return digest


def _tool_versions() -> dict[str, str]:
    global _TOOL_VERSION_CACHE
    with _LOCK:
        if _TOOL_VERSION_CACHE is not None:
            return dict(_TOOL_VERSION_CACHE)
        vers: dict[str, str] = {}
        for tool in ("clang", "rustc", "cargo", "cvc5"):
            exe = shutil.which(tool)
            if not exe:
                vers[tool] = "missing"
                continue
            try:
                p = subprocess.run([exe, "--version"], capture_output=True, text=True, timeout=5)
                vers[tool] = (p.stdout or p.stderr).splitlines()[0].strip() if (p.stdout or p.stderr) else f"rc={p.returncode}"
            except Exception:
                vers[tool] = "error"
        try:
            import cvc5  # type: ignore
            vers["cvc5_py"] = getattr(cvc5, "__version__", "unknown")
        except Exception:
            vers["cvc5_py"] = "missing"
        _TOOL_VERSION_CACHE = vers
        return dict(vers)


def compute_tree_fingerprint(root: Path, extensions: tuple[str, ...], extra_names: tuple[str, ...] = ()) -> str:
    """Deterministic SHA-256 over all relevant source files under root (excluding target/.git)."""
    root = Path(root).resolve()
    if root.is_file():
        return _sha256_file(root)
    h = hashlib.sha256()
    skip_dirs = {"target", ".git", "__pycache__"}
    files: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in skip_dirs)
        for fname in sorted(filenames):
            # Include build scripts, generated headers, dotfiles and embedded binary data.
            files.append(Path(dirpath) / fname)
    for fp in sorted(files):
        rel = fp.relative_to(root).as_posix()
        h.update(rel.encode("utf-8"))
        h.update(b"\x00")
        h.update(_sha256_file(fp).encode("ascii"))
        h.update(b"\n")
    return h.hexdigest()


def _proof_leaves(record, directory):
    """Only explicit obligations may delegate to a separate case directory."""
    layout = [(record[k],field) for k,field in (
        ('topologies','directory'), ('extent_results','artifacts'),
        ('topology_results','artifacts')) if k in record]
    if not layout:
        return {directory}
    if len(layout)!=1:
        return set()
    rows, field = layout[0]
    leaves=set()
    for row in rows:
        rel=Path(row[field])
        if (row['status']!='PROVED_SCOPED' or len(rel.parts)!=1 or rel.is_absolute()
                or '..' in rel.parts or str(rel)!=row[field]):
            return set()
        leaves.add(directory/rel)
    return leaves if len(leaves)==len(rows) else set()


def _leaf_consistent(leaf, hashes, *, domain_replay=False):
    """Require the worker and the solver to have discharged the same domain."""
    def read(name):
        return json.loads((leaf/name).read_bytes())
    v=read('result.json')
    if (v.get('status')!='PROVED_SCOPED' or v.get('source_inputs_unchanged') is not True
            or v.get('query_replay',{}).get('matches') is not True):
        return False
    worker={'worker-input.json','worker-result.json','solver-result.json'}
    if worker.intersection(hashes) or any((leaf/f).exists() for f in worker):
        if not worker.issubset(hashes):
            return False
        s=read('solver-result.json')
        w=read('worker-result.json')
        q=w.get('query_replay',{})
        return (w.get('status')==s.get('status')=='PROVED_SCOPED'
                and s.get('memory_safety_query')==s.get('solver_result')=='unsat'
                and q.get('matches') is True and q.get('result')=='unsat'
                and q.get('memory_safety',q.get('definedness'))=='unsat'
                and ('domain.smt2' not in hashes or q.get('domain')=='sat'
                     or (domain_replay and 'domain' not in q))
                and w.get('solver')==s==v.get('solver') and q==v.get('query_replay')
                and (s.get('byte_constraints') or [])==
                    (read('worker-input.json').get('byte_constraints') or []))
    if 'solver' in v or v.get('backend'):
        # Non-worker backends report each domain and safety goal explicitly.
        return all(v['solver'][Path(name).stem]==('sat' if name.startswith('domain') else 'unsat')
                   for name in hashes if name.endswith('.smt2'))
    # Legacy metadata without a verifier backend cannot be used by a pipeline
    # lookup. Keep the low-level, evidence-only cache interface available.
    return not v.get('candidate')


def _proof_files_complete(record, directory, evidence):
    """Never use a nested conditional success as the parent's proof.

    Require both the declared and on-disk SMT obligation sets to be exact.
    This also rejects orphan SAT safety goals without sibling equivalence files.
    """
    try:
        if (record.get('status')!='PROVED_SCOPED'
                or record.get('source_inputs_unchanged') is not True
                or record.get('query_replay',{}).get('matches') is not True):
            return False
        path=directory/'result.json'
        if str(path) not in evidence or json.loads(path.read_bytes())!=record:
            return False
        leaves=_proof_leaves(record,directory)
        if not leaves:
            return False
        actual={p for p in directory.rglob('*.smt2') if p.is_file()}
        if (actual!={Path(k) for k in evidence if k.endswith('.smt2')} or
                {p.parent for p in actual}!=leaves):
            return False
        if directory not in leaves and any((directory/f).exists() for f in
                ('solver-result.json','worker-result.json','worker-input.json')):
            return False
        for leaf in leaves:
            manifest=leaf/'artifact-sha256.json'
            if str(manifest) not in evidence or leaf.is_symlink() or manifest.is_symlink():
                return False
            hashes=json.loads(manifest.read_bytes())
            smt={p.name for p in actual if p.parent==leaf}
            if ({f for f in hashes if f.endswith('.smt2')}!=smt or
                    not {'query.smt2','memory-safety.smt2'}<=smt or
                    any(not k.startswith('domain') for k in smt-{'query.smt2','memory-safety.smt2'})):
                return False
            names=smt|{'c.ll','rust.ll','adapter.c','adapter.rs','source-sha256.json'}
            names.update({'worker-input.json','worker-result.json','solver-result.json','result.json'}.intersection(hashes))
            if any(not hashes.get(n) or hashes[n]!=evidence.get(str(leaf/n))
                   or (leaf/n).is_symlink() for n in names):
                return False
            if not _leaf_consistent(leaf,hashes):
                return False
        return True
    except (OSError,ValueError,TypeError,KeyError,AttributeError):
        return False


class ProofCache:
    """Thread-safe persistent JSON proof cache stored under a configurable directory."""

    def __init__(self, cache_dir: Path | None = None, enabled: bool = True):
        self.enabled = bool(enabled)
        self.cache_dir = Path(cache_dir).resolve() if cache_dir is not None else (
            Path.home() / ".cache" / "c2rust-verifier" / "proof-cache-v15"
        )
        self._lock = threading.Lock()
        self.hits = 0
        self.misses = 0
        self.writes = 0
        self.saved_seconds = 0.0
        if self.enabled:
            self.cache_dir.mkdir(parents=True, exist_ok=True)

    def make_key(
        self,
        *,
        c_fingerprint: str,
        rust_fingerprint: str,
        entry: dict,
        c_build_cfg: dict | None = None,
        rust_build_cfg: dict | None = None,
        callee_summaries: list[dict] | None = None,
        extra: dict | None = None,
        checker_digest: str | None = None,
    ) -> str:
        """Compute canonical SHA-256 content-addressed key for a verification unit."""
        summary_digests = []
        for s in (callee_summaries or []):
            s_clean = {k: v for k, v in s.items() if k not in {"artifact_directory", "solver_seconds"}} if isinstance(s, dict) else s
            summary_digests.append({
                "name": s.get("name") or s.get("c_name") if isinstance(s, dict) else "",
                "digest": hashlib.sha256(
                    json.dumps(s_clean, sort_keys=True, default=str).encode("utf-8")
                ).hexdigest(),
            })
        summary_digests.sort(key=lambda x: (str(x.get("name", "")), str(x.get("digest", ""))))

        payload = {
            "schema_version": CACHE_SCHEMA_VERSION,
            "c_fingerprint": c_fingerprint,
            "rust_fingerprint": rust_fingerprint,
            "entry": entry,
            "c_build": c_build_cfg or {},
            "rust_build": rust_build_cfg or {},
            "callee_summaries": summary_digests,
            "extra": extra or {},
            "checker_digest": checker_digest or compute_checker_digest(),
            "tools": _tool_versions(),
            "environment": {k:os.getenv(k) for k in ("CC","CFLAGS","CPPFLAGS","CPATH",
                "C_INCLUDE_PATH","SDKROOT","MACOSX_DEPLOYMENT_TARGET","RUSTC","RUSTFLAGS",
                "CARGO_ENCODED_RUSTFLAGS","RUSTUP_TOOLCHAIN","CARGO_BUILD_TARGET","RUSTC_WRAPPER",
                "RUSTC_WORKSPACE_WRAPPER","LD_LIBRARY_PATH","LIBRARY_PATH","PATH")},
            "cargo_config": {k:_sha256_file(p) for k in ("config","config.toml")
                if (p:=Path(os.environ.get("CARGO_HOME",Path.home()/".cargo"))/k).is_file()},
        }
        raw = json.dumps(payload, sort_keys=True, separators=(",", ":"), default=str).encode("utf-8")
        return _sha256_bytes(raw)

    def _entry_path(self, key: str) -> Path:
        return self.cache_dir / key[:2] / f"{key}.json"

    def get_entry(self, key: str) -> tuple[dict | None, dict | None]:
        """Return (cached_record, cached_summary_or_None) on hit, or (None, None) on miss."""
        if not self.enabled:
            return None, None
        path = self._entry_path(key)
        with self._lock:
            if not path.is_file():
                self.misses += 1
                return None, None
            try:
                blob = json.loads(path.read_text(encoding="utf-8"))
                if blob.get("schema_version") != CACHE_SCHEMA_VERSION or blob.get("key") != key:
                    self.misses += 1
                    return None, None
                checksum=blob.pop("payload_sha256",None)
                if checksum != _sha256_bytes(json.dumps(blob,sort_keys=True).encode()):
                    raise ValueError("corrupt cache payload")
                if any(not Path(f).is_file() or _sha256_file(Path(f))!=h for f,h in blob["evidence"].items()):
                    raise ValueError("missing or modified proof artifact")
                record = json.loads(json.dumps(blob["record"]))  # deep copy
                summary = json.loads(json.dumps(blob["summary"])) if blob.get("summary") is not None else None
                if record.get('status')=='PROVED_SCOPED' and blob['evidence_directory'] is not None:
                    if not _proof_files_complete(record, Path(blob['evidence_directory']), blob['evidence']):
                        raise ValueError('incomplete or inconsistent proof evidence')
                orig_s = float(blob.get("original_seconds", 0.0))
                self.hits += 1
                self.saved_seconds += orig_s
                record["proof_cache"] = {
                    "evidence_files": len(blob["evidence"]),
                    "original_artifacts": record.get("artifacts"),
                    "hit": True,
                    "key": key,
                    "original_seconds": round(orig_s, 4),
                    "cached_at": blob.get("cached_at"),
                }
                return record, summary
            except Exception:
                self.misses += 1
                return None, None

    def get(self, key: str) -> dict | None:
        record, _ = self.get_entry(key)
        return record

    def put(
        self,
        key: str,
        record: dict,
        elapsed_seconds: float = 0.0,
        summary: dict | None = None,
        evidence_dir: Path | None = None,
    ) -> None:
        if not self.enabled:
            return
        status = record.get("status")
        if status not in {"PROVED_SCOPED", "DIFFERENT", "UNKNOWN"}:
            return
        # Never cache transient timeout failures so future runs with higher timeouts retry cleanly.
        reason = str(record.get("reason") or "").lower()
        if status == "UNKNOWN" and "timeout" in reason:
            return
        clean_rec = json.loads(json.dumps(record, default=str))
        clean_rec.pop("proof_cache", None)
        clean_sum = json.loads(json.dumps(summary, default=str)) if summary is not None else None
        evidence={}
        if evidence_dir is not None:
            d=Path(evidence_dir).resolve()
            for f in d.rglob("*"):
                if f.is_file() and (f.suffix in {".smt2",".ll"} or f.name in
                     {"result.json","adapter.rs","adapter.c","source-sha256.json",
                      "worker-input.json","worker-result.json","solver-result.json","footprint.json","artifact-sha256.json"}):
                    evidence[str(f)]=_sha256_file(f)
            if status=="PROVED_SCOPED" and not _proof_files_complete(clean_rec,d,evidence):
                return
        blob = {
            "evidence":evidence,
            "evidence_directory":str(d) if evidence_dir is not None else None,
            "schema_version": CACHE_SCHEMA_VERSION,
            "key": key,
            "cached_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "original_seconds": round(float(elapsed_seconds), 4),
            "record": clean_rec,
            "summary": clean_sum,
        }
        blob["payload_sha256"]=_sha256_bytes(json.dumps(blob,sort_keys=True).encode())
        path = self._entry_path(key)
        with self._lock:
            path.parent.mkdir(parents=True, exist_ok=True)
            tmp = path.with_suffix(f".tmp.{os.getpid()}.{threading.get_ident()}")
            tmp.write_text(json.dumps(blob, indent=2) + "\n", encoding="utf-8")
            tmp.replace(path)
            self.writes += 1

    def stats(self) -> dict:
        with self._lock:
            total = self.hits + self.misses
            return {
                "enabled": self.enabled,
                "cache_dir": str(self.cache_dir),
                "hits": self.hits,
                "misses": self.misses,
                "writes": self.writes,
                "hit_rate_pct": round(100.0 * self.hits / total, 2) if total else 0.0,
                "estimated_saved_seconds": round(self.saved_seconds, 3),
            }
