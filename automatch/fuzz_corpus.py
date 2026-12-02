"""Fixed, deduplicated, held-out fuzz corpus management & llvm-cov measurement.

Manages deterministic coverage-guided corpus generation, SHA-256 deduplication,
immutable freezing (`corpus-manifest.json`), and exact LLVM source-based line &
branch coverage reporting filtered strictly to the target repository's C sources
(excluding harness/driver glue so coverage is never inflated).
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys


def _llvm_tool(name: str) -> list[str]:
    """Resolve llvm-profdata / llvm-cov on both macOS (xcrun) and Linux."""
    if sys.platform == "darwin" and shutil.which("xcrun"):
        p = subprocess.run(["xcrun", "--find", name], capture_output=True, text=True)
        if p.returncode == 0 and p.stdout.strip():
            return ["xcrun", name]
    found = shutil.which(name)
    if found:
        return [found]
    raise RuntimeError(f"required LLVM coverage tool not found: {name}")


def deduplicate_and_freeze_corpus(
    raw_dir: Path,
    frozen_dir: Path,
    metadata: dict | None = None,
    exclude_sha256: set[str] | None = None,
) -> dict:
    """Deduplicate raw fuzz inputs by exact SHA-256 and freeze into an immutable corpus.

    When `exclude_sha256` is supplied, any input whose SHA-256 appears in the exclusion
    set is omitted so that independent final evaluation corpora are guaranteed strictly
    disjoint from repair-validation corpora.
    """
    raw_dir = Path(raw_dir).resolve()
    frozen_dir = Path(frozen_dir).resolve()
    if frozen_dir.exists():
        shutil.rmtree(frozen_dir)
    frozen_dir.mkdir(parents=True, exist_ok=True)

    excluded = set(exclude_sha256 or ())
    excluded_overlap = 0
    seen_hashes: set[str] = set()
    entries: list[dict] = []
    raw_files = sorted(p for p in raw_dir.iterdir() if p.is_file() and not p.name.startswith("."))

    for idx, src in enumerate(raw_files):
        data = src.read_bytes()
        h = hashlib.sha256(data).hexdigest()
        if h in excluded:
            excluded_overlap += 1
            continue
        if h in seen_hashes:
            continue
        seen_hashes.add(h)
        name = f"test_{len(entries):05d}_{h[:12]}.bin"
        (frozen_dir / name).write_bytes(data)
        entries.append({"name": name, "bytes": len(data), "sha256": h})

    corpus_digest = hashlib.sha256(
        json.dumps([(e["name"], e["sha256"]) for e in entries], separators=(",", ":")).encode()
    ).hexdigest()

    manifest = {
        "schema_version": 1,
        "frozen": True,
        "raw_files_seen": len(raw_files),
        "deduplicated_count": len(entries),
        "duplicates_removed": len(raw_files) - len(entries) - excluded_overlap,
        "excluded_overlap_count": excluded_overlap,
        "total_bytes": sum(e["bytes"] for e in entries),
        "corpus_sha256": corpus_digest,
        "metadata": dict(metadata or {}),
        "files": entries,
    }
    (frozen_dir.parent / f"{frozen_dir.name}-manifest.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )
    return manifest


def verify_frozen_corpus(frozen_dir: Path, manifest_path: Path | None = None) -> dict:
    """Verify SHA-256 integrity of a frozen held-out corpus before evaluation."""
    frozen_dir = Path(frozen_dir).resolve()
    manifest_path = manifest_path or (frozen_dir.parent / f"{frozen_dir.name}-manifest.json")
    manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    mismatches = []
    for item in manifest["files"]:
        p = frozen_dir / item["name"]
        if not p.is_file():
            mismatches.append(f"missing:{item['name']}")
            continue
        actual = hashlib.sha256(p.read_bytes()).hexdigest()
        if actual != item["sha256"]:
            mismatches.append(f"sha256:{item['name']}")
    return {
        "verified": len(mismatches) == 0,
        "count": len(manifest["files"]),
        "corpus_sha256": manifest["corpus_sha256"],
        "mismatches": mismatches,
    }


def measure_c_coverage(
    cov_binary: Path,
    corpus_dir: Path,
    work_dir: Path,
    target_source_roots: list[Path],
    target_files: list[str] | None = None,
    timeout_s: float = 120.0,
) -> dict:
    """Execute cov_binary on corpus_dir and return exact llvm-cov line & branch coverage.

    Coverage is filtered strictly to files under target_source_roots (and matching
    target_files basenames/suffixes if specified), excluding harness & fuzzer driver files.
    """
    work_dir = Path(work_dir).resolve()
    work_dir.mkdir(parents=True, exist_ok=True)
    profraw = work_dir / "coverage.profraw"
    profdata = work_dir / "coverage.profdata"
    eval_json = work_dir / "cov_run.json"

    env = dict(os.environ)
    env["LLVM_PROFILE_FILE"] = str(profraw)
    proc = subprocess.run(
        [str(cov_binary), "--eval-corpus", str(corpus_dir), "--out", str(eval_json)],
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    if proc.returncode != 0 or not profraw.is_file():
        return {
            "ok": False,
            "error": f"coverage runner failed (rc={proc.returncode}): {(proc.stderr or proc.stdout)[:400]}",
        }

    profdata_cmd = _llvm_tool("llvm-profdata")
    cov_cmd = _llvm_tool("llvm-cov")

    m = subprocess.run(
        [*profdata_cmd, "merge", "-sparse", str(profraw), "-o", str(profdata)],
        capture_output=True,
        text=True,
        timeout=60,
    )
    if m.returncode != 0:
        return {"ok": False, "error": f"llvm-profdata merge failed: {m.stderr[:400]}"}

    exp = subprocess.run(
        [*cov_cmd, "export", str(cov_binary), f"-instr-profile={profdata}", "-summary-only"],
        capture_output=True,
        text=True,
        timeout=60,
    )
    if exp.returncode != 0:
        return {"ok": False, "error": f"llvm-cov export failed: {exp.stderr[:400]}"}

    raw_cov = json.loads(exp.stdout)
    resolved_roots = [str(Path(r).resolve()) for r in target_source_roots]
    target_set = set(target_files or [])

    lines_tot = lines_cov = 0
    branches_tot = branches_cov = 0
    regions_tot = regions_cov = 0
    funcs_tot = funcs_cov = 0
    per_file = []

    for datum in raw_cov.get("data", []):
        for fobj in datum.get("files", []):
            fname = str(Path(fobj["filename"]).resolve())
            in_root = any(fname.startswith(r) for r in resolved_roots)
            if not in_root:
                continue
            if target_set and not any(fname.endswith(tf) or Path(fname).name == tf for tf in target_set):
                continue
            summ = fobj.get("summary", {})
            ln = summ.get("lines", {})
            br = summ.get("branches", {})
            rg = summ.get("regions", {})
            fn = summ.get("functions", {})
            lines_tot += int(ln.get("count", 0))
            lines_cov += int(ln.get("covered", 0))
            branches_tot += int(br.get("count", 0))
            branches_cov += int(br.get("covered", 0))
            regions_tot += int(rg.get("count", 0))
            regions_cov += int(rg.get("covered", 0))
            funcs_tot += int(fn.get("count", 0))
            funcs_cov += int(fn.get("covered", 0))
            per_file.append({
                "file": Path(fname).name,
                "lines_covered": int(ln.get("covered", 0)),
                "lines_total": int(ln.get("count", 0)),
                "line_pct": round(float(ln.get("percent", 0.0)), 2),
                "branches_covered": int(br.get("covered", 0)),
                "branches_total": int(br.get("count", 0)),
                "branch_pct": round(float(br.get("percent", 0.0)), 2),
            })

    line_pct = round(100.0 * lines_cov / lines_tot, 2) if lines_tot else 0.0
    branch_pct = round(100.0 * branches_cov / branches_tot, 2) if branches_tot else 0.0
    region_pct = round(100.0 * regions_cov / regions_tot, 2) if regions_tot else 0.0
    func_pct = round(100.0 * funcs_cov / funcs_tot, 2) if funcs_tot else 0.0

    return {
        "ok": True,
        "lines_covered": lines_cov,
        "lines_total": lines_tot,
        "line_coverage_pct": line_pct,
        "branches_covered": branches_cov,
        "branches_total": branches_tot,
        "branch_coverage_pct": branch_pct,
        "regions_covered": regions_cov,
        "regions_total": regions_tot,
        "region_coverage_pct": region_pct,
        "functions_covered": funcs_cov,
        "functions_total": funcs_tot,
        "function_coverage_pct": func_pct,
        "meets_80pct_line_coverage": line_pct >= 80.0,
        "per_file": per_file,
    }
