#!/usr/bin/env python3
"""Controlled quantitative evaluation & performance ablation for C-to-Rust Verifier v1.5.

Compares frozen v1.4 baselines (outputs/v14/evaluation_summary_v14.json) against
live v1.5 runs under 100%-identical budgets and frozen denominators:
  - --k 3 --rounds 1 --permutations 2 --timeout 60 --loop-bound 16 --max-functions 80 --max-checks 400
  - --memory-max-elements 1 on frozen Sets A, B, C, D
  - --memory-max-elements 3 --buffer-max-length 3 on frozen Set E
  - Direct-pair head-to-head live v1.4 vs v1.5 (j1, j4 cold, j4 warm cached) on new Set G (18 fns)

Strictly separates real-repository benchmarks (Sets A, B, F) from synthetic benchmarks (Sets C, D, E, G).
"""
from __future__ import annotations

import argparse
import csv
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time

V15_ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = V15_ROOT.parents[1]
V14_ROOT = PROJECT_ROOT / "work" / "v14-development"
V14_EVAL_JSON = PROJECT_ROOT / "outputs" / "v14" / "evaluation_summary_v14.json"
FROZEN_DEV = PROJECT_ROOT / "outputs" / "v11" / "frozen-development"
V12_SUITE = V15_ROOT / "benchmarks" / "v12-suite"
V13_SUITE = V15_ROOT / "benchmarks" / "v13-suite"
V14_SUITE = V15_ROOT / "benchmarks" / "v14-suite"
V15_SUITE = V15_ROOT / "benchmarks" / "v15-extended-suite"
DEFAULT_OUT = PROJECT_ROOT / "outputs" / "v15"

SET_A_REPOS = ["chtrie", "kd3", "lib2bit"]
SET_B_REPOS = [
    "bzip2", "chtrie", "csyncmers", "kd3", "lib2bit",
    "libvcd", "quadtree", "rect_pack_h", "rubiksolver",
]
REPO_FLAGS = {"rect_pack_h": ["-DRECT_PACK_H_IMPL"]}

if str(V15_ROOT) not in sys.path:
    sys.path.insert(0, str(V15_ROOT))


def _tool_version(cmd: list[str]) -> str:
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=15)
        out = (p.stdout or p.stderr).strip()
        return out.splitlines()[0] if out else "unknown"
    except Exception:
        return "unavailable"


def _prune_cargo_targets(run_dir: Path) -> None:
    """Remove bulky Cargo build intermediates after capturing all JSON/SMT2/log artifacts."""
    for tgt in list(run_dir.rglob("cargo-target")) + list(run_dir.rglob("_shared_cargo_target")) + list(run_dir.rglob("_shared_cargo")):
        if tgt.is_dir():
            shutil.rmtree(tgt, ignore_errors=True)


def _run_pipeline(
    *,
    codebase: Path,
    project: str,
    c_root: Path,
    rust_root: Path,
    out_dir: Path,
    solver_python: str,
    extra_flags: list[str],
    c_flags: list[str] | None = None,
    memory_max_elements: int = 1,
    buffer_max_length: int | None = None,
) -> tuple[int, float]:
    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.parent.mkdir(parents=True, exist_ok=True)
    cmd = [
        solver_python, "-m", "automatch.pipeline",
        "--project", project,
        "--c-root", str(c_root),
        "--rust-root", str(rust_root),
        "--out", str(out_dir),
        "--k", "3",
        "--rounds", "1",
        "--permutations", "2",
        "--timeout", "60",
        "--loop-bound", "16",
        "--memory-max-elements", str(memory_max_elements),
        "--max-functions", "80",
        "--max-checks", "400",
        *extra_flags,
    ]
    if buffer_max_length is not None:
        cmd.extend(["--buffer-max-length", str(buffer_max_length)])
    for fl in (c_flags or []):
        cmd.append(f"--c-flag={fl}")
    env = dict(os.environ)
    env["PYTHONPATH"] = str(codebase)
    env["AUTOMATCH_SOLVER_PYTHON"] = solver_python
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=str(codebase), env=env, capture_output=True, text=True, timeout=1800)
    elapsed = round(time.monotonic() - t0, 2)
    if out_dir.is_dir():
        (out_dir / "eval-runner.log").write_text(p.stdout + "\n" + p.stderr, encoding="utf-8")
    _prune_cargo_targets(out_dir)
    return p.returncode, elapsed


def _parse_pipeline_run(out_dir: Path, wall_s: float, expected: dict[str, str] | None = None) -> dict:
    results_path = out_dir / "results.json"
    summary_path = out_dir / "summary.json"
    if not results_path.is_file():
        return {"error": "results.json missing", "functions_total": 0, "functions_proved": 0, "functions_different": 0, "functions_unknown": 0, "false_proofs": 0, "solver_seconds": 0.0, "total_seconds": wall_s}
    rows = json.loads(results_path.read_text(encoding="utf-8"))
    summ = json.loads(summary_path.read_text(encoding="utf-8")) if summary_path.is_file() else {}

    proved = diff = unk = 0
    checks_attempted = checks_proved = 0
    solver_secs = 0.0
    comp_proofs = mem_proofs = hg_proofs = str_proofs = ind_proofs = own_proofs = io_proofs = 0
    pbt_hits = smt_pruned = cache_hits = unvalidated = 0
    fn_statuses: dict[str, str] = {}

    for row in rows:
        st = row.get("status", "UNKNOWN")
        cname = row.get("c_name", "")
        fn_statuses[cname] = st
        if st == "PROVED_SCOPED_CANDIDATE":
            proved += 1
        elif st == "CANDIDATE_DIFFERENCES":
            diff += 1
        else:
            unk += 1

        row_comp = row_mem = row_hg = row_str = row_unb = row_own = row_io = False
        for att in row.get("attempts", []):
            checks_attempted += 1
            ver = att.get("verification") or {}
            vst = ver.get("status")
            if ver.get("proof_cache", {}).get("hit"):
                cache_hits += 1

            s_sec = float((ver.get("solver") or {}).get("seconds") or 0.0)
            att_dir = out_dir / str(att.get("artifact_directory") or "")
            if s_sec == 0.0 and att_dir.is_dir():
                sr = att_dir / "solver-result.json"
                if sr.is_file():
                    try:
                        s_sec += float(json.loads(sr.read_text()).get("seconds") or 0.0)
                    except Exception:
                        pass
                else:
                    for sub_sr in sorted(list(att_dir.glob("extent-*/solver-result.json")) + list(att_dir.glob("topo-*/solver-result.json"))):
                        try:
                            s_sec += float(json.loads(sub_sr.read_text()).get("seconds") or 0.0)
                        except Exception:
                            pass
            solver_secs += s_sec

            st_dict = (ver.get("solver") or {}).get("solver_stats") or {}
            smt_pruned += int(st_dict.get("smt_branches_pruned") or 0)
            if vst == "DIFFERENT" and (ver.get("counterexample") or {}).get("discovery_tier") == "native_pbt_prefilter":
                pbt_hits += 1

            if vst == "PROVED_SCOPED":
                checks_proved += 1
                if not (ver.get("native_validation", {}).get("all_agree") and ver.get("query_replay", {}).get("matches")):
                    unvalidated += 1
                if int((att.get("compositional") or {}).get("composition_depth", 0)) > 0:
                    row_comp = True
                if (ver.get("unbounded_induction") or {}).get("verified"):
                    row_unb = True
                am = att.get("argument_mapping")
                if isinstance(am, dict):
                    kind = am.get("kind", "")
                    if kind == "bounded_heap_graph":
                        row_hg = row_mem = True
                    elif kind == "bounded_c_string_slice":
                        row_str = row_mem = True
                    elif kind == "bounded_ownership":
                        row_own = row_mem = True
                    elif kind == "bounded_stream_io":
                        row_io = row_mem = True
                    elif kind in {"bounded_memory", "logical_state", "record_return", "flat_record", "bounded_buffer"}:
                        row_mem = True

        if st == "PROVED_SCOPED_CANDIDATE":
            if row_comp: comp_proofs += 1
            if row_mem: mem_proofs += 1
            if row_hg: hg_proofs += 1
            if row_str: str_proofs += 1
            if row_own: own_proofs += 1
            if row_io: io_proofs += 1
            if row_unb: ind_proofs += 1

    false_proofs = unvalidated
    gt_matches = gt_total = None
    if expected:
        gt_matches = 0
        gt_total = len(expected)
        for fn_name, exp_st in expected.items():
            actual = fn_statuses.get(fn_name, "MISSING")
            if actual == exp_st:
                gt_matches += 1
            if exp_st != "PROVED_SCOPED_CANDIDATE" and actual == "PROVED_SCOPED_CANDIDATE":
                false_proofs += 1

    total = len(rows)
    return {
        "functions_total": total,
        "functions_proved": proved,
        "functions_different": diff,
        "functions_unknown": unk,
        "coverage_pct": round(100.0 * proved / total, 2) if total else 0.0,
        "unknown_rate_pct": round(100.0 * unk / total, 2) if total else 0.0,
        "checks_attempted": checks_attempted,
        "checks_proved": checks_proved,
        "check_proof_rate_pct": round(100.0 * checks_proved / checks_attempted, 2) if checks_attempted else 0.0,
        "compositional_proofs": comp_proofs,
        "memory_related_proofs": mem_proofs,
        "heap_graph_proofs": hg_proofs,
        "string_slice_proofs": str_proofs,
        "ownership_proofs": own_proofs,
        "stream_io_proofs": io_proofs,
        "unbounded_induction_proofs": ind_proofs,
        "pbt_prefilter_hits": pbt_hits,
        "smt_branches_pruned": smt_pruned,
        "proof_cache_hits": cache_hits,
        "proof_cache_stats": (summ.get("performance") or {}).get("proof_cache"),
        "false_proofs": false_proofs,
        "solver_seconds": round(solver_secs, 4),
        "total_seconds": round(wall_s, 2),
        "ground_truth_matches": gt_matches,
        "ground_truth_total": gt_total,
    }


def _aggregate_metrics(items: list[dict]) -> dict:
    keys_sum = [
        "functions_total", "functions_proved", "functions_different", "functions_unknown",
        "checks_attempted", "checks_proved", "compositional_proofs", "memory_related_proofs",
        "heap_graph_proofs", "string_slice_proofs", "ownership_proofs", "stream_io_proofs",
        "unbounded_induction_proofs", "pbt_prefilter_hits", "smt_branches_pruned",
        "proof_cache_hits", "false_proofs",
    ]
    agg = {k: sum(int(m.get(k, 0) or 0) for m in items) for k in keys_sum}
    tot = agg["functions_total"]
    chk = agg["checks_attempted"]
    agg["coverage_pct"] = round(100.0 * agg["functions_proved"] / tot, 2) if tot else 0.0
    agg["unknown_rate_pct"] = round(100.0 * agg["functions_unknown"] / tot, 2) if tot else 0.0
    agg["check_proof_rate_pct"] = round(100.0 * agg["checks_proved"] / chk, 2) if chk else 0.0
    agg["solver_seconds"] = round(sum(float(m.get("solver_seconds", 0.0) or 0.0) for m in items), 4)
    agg["total_seconds"] = round(sum(float(m.get("total_seconds", 0.0) or 0.0) for m in items), 2)
    gt_tots = [m["ground_truth_total"] for m in items if m.get("ground_truth_total") is not None]
    if gt_tots:
        agg["ground_truth_matches"] = sum(int(m.get("ground_truth_matches") or 0) for m in items)
        agg["ground_truth_total"] = sum(int(x) for x in gt_tots)
    else:
        agg["ground_truth_matches"] = None
        agg["ground_truth_total"] = None
    return agg


def _evaluate_set_g_direct(out_root: Path, solver_python: str) -> dict:
    """Head-to-head Set G direct-pair benchmark: frozen v1.4 vs v1.5 serial vs v1.5 parallel vs v1.5 cached."""
    c_root, r_root = V15_SUITE / "c", V15_SUITE / "rust"

    def _run_codebase_direct(codebase: Path, mode_label: str, jobs: int, use_cache: bool, cache_dir: Path | None) -> dict:
        run_dir = out_root / f"set_g_{mode_label}"
        if run_dir.exists():
            shutil.rmtree(run_dir)
        run_dir.mkdir(parents=True)
        helper = f"""
import dataclasses, json, time
from pathlib import Path
import automatch
assert str(Path(automatch.__file__).resolve()).startswith(str(Path({json.dumps(str(codebase))}).resolve())), f"Wrong automatch imported: {{automatch.__file__}}"
from automatch.extract import extract_c, extract_rust
from automatch.memory import proposals as mem_proposals
from automatch.correspondence import argument_maps
from automatch.verify import verify_pair
try:
    from automatch.ownership_contracts import detect_relation as detect_own
    from automatch.io_contracts import detect_relation as detect_io
    from automatch.parallel import run_parallel_map
    from automatch.proof_cache import ProofCache, compute_tree_fingerprint
    HAS_V15 = True
except ImportError:
    HAS_V15 = False

c_root = Path({json.dumps(str(c_root))})
r_root = Path({json.dumps(str(r_root))})
out = Path({json.dumps(str(run_dir))})
manifest = json.loads(Path({json.dumps(str(V15_SUITE / "manifest.json"))}).read_text())
def td(x): return x if isinstance(x, dict) else dataclasses.asdict(x)
c_inv = {{td(f)["name"]: td(f) for f in extract_c(c_root)}}
r_inv = {{td(f)["name"]: td(f) for f in extract_rust(r_root)}}
crate_cfg = {{"manifest": "Cargo.toml", "profile": "release"}}
if HAS_V15:
    crate_cfg["shared_target_dir"] = str(out / "_shared_cargo_target")
cache = ProofCache(cache_dir=Path({json.dumps(str(cache_dir))}) if {bool(cache_dir)} else None, enabled={bool(use_cache)}) if HAS_V15 else None
c_fp = compute_tree_fingerprint(c_root, (".c", ".h")) if (cache and cache.enabled) else ""
r_fp = compute_tree_fingerprint(r_root, (".rs",), ("Cargo.toml",)) if (cache and cache.enabled) else ""

t0 = time.monotonic()
def run_one(item):
    idx, entry = item
    name = entry["name"]
    cf, rf = c_inv[name], r_inv[name]
    mapping = None
    if HAS_V15:
        mapping = detect_own(cf, rf) or detect_io(cf, rf)
    if mapping is None:
        mp = mem_proposals(cf, rf, 3, 4, 16, advanced_memory=True)
        if mp:
            mapping = mp[0]
        else:
            am = argument_maps(cf, rf, 4)
            mapping = am[0] if am else None
    if mapping is None:
        return entry, {{"status": "UNKNOWN", "reason": "no supported relation in codebase"}}
    ck = None
    if cache and cache.enabled:
        ck = cache.make_key(c_fingerprint=c_fp, rust_fingerprint=r_fp, entry={{"c": name, "r": name, "mapping": mapping}})
        hit = cache.get(ck)
        if hit is not None:
            return entry, hit
    t1 = time.monotonic()
    res = verify_pair(cf, rf, mapping, c_root, r_root, out / f"fn_{{idx:02d}}_{{name}}", timeout_s=25, crate_config=crate_cfg)
    if cache and cache.enabled and ck is not None:
        cache.put(ck, res, time.monotonic() - t1)
    return entry, res

items = list(enumerate(manifest["functions"]))
if HAS_V15 and {jobs} > 1:
    rows = run_parallel_map(items, run_one, max_workers={jobs})
else:
    rows = [run_one(it) for it in items]
elapsed = round(time.monotonic() - t0, 2)

proved = diff = unk = gt_match = false_proofs = cache_hits = 0
solver_s = 0.0
per_fn = []
for entry, res in rows:
    got = res.get("status", "UNKNOWN")
    exp = entry["ground_truth"]
    if got == "PROVED_SCOPED": proved += 1
    elif got == "DIFFERENT": diff += 1
    else: unk += 1
    if got == exp: gt_match += 1
    if got == "PROVED_SCOPED" and exp != "PROVED_SCOPED": false_proofs += 1
    if (res.get("proof_cache") or {{}}).get("hit"): cache_hits += 1
    solver_s += float((res.get("solver") or {{}}).get("seconds") or 0.0)
    per_fn.append({{"name": entry["name"], "category": entry["category"], "expected": exp, "status": got, "match": got == exp, "backend": res.get("backend"), "reason": res.get("reason")}})

summary = {{
    "functions_total": len(rows),
    "functions_proved": proved,
    "functions_different": diff,
    "functions_unknown": unk,
    "coverage_pct": round(100.0 * proved / len(rows), 2),
    "unknown_rate_pct": round(100.0 * unk / len(rows), 2),
    "ground_truth_matches": gt_match,
    "ground_truth_total": len(rows),
    "false_proofs": false_proofs,
    "proof_cache_hits": cache_hits,
    "solver_seconds": round(solver_s, 4),
    "total_seconds": elapsed,
    "functions": per_fn,
}}
(out / "set_g_result.json").write_text(json.dumps(summary, indent=2) + "\\n")
"""
        env = dict(os.environ)
        env["PYTHONPATH"] = str(codebase)
        env["AUTOMATCH_SOLVER_PYTHON"] = solver_python
        p = subprocess.run([solver_python, "-c", helper], cwd=str(codebase), env=env, capture_output=True, text=True, timeout=600)
        _prune_cargo_targets(run_dir)
        if p.returncode != 0:
            raise RuntimeError(f"Set G {mode_label} failed (rc={p.returncode}): {p.stderr[-800:]}")
        return json.loads((run_dir / "set_g_result.json").read_text(encoding="utf-8"))

    cache_dir = out_root / "set_g_proof_cache"
    if cache_dir.exists():
        shutil.rmtree(cache_dir)

    print("[Set G] Running frozen v1.4 baseline...", flush=True)
    r_v14 = _run_codebase_direct(V14_ROOT, "v14_baseline", jobs=1, use_cache=False, cache_dir=None)
    print(f"[Set G] v1.4: proved={r_v14['functions_proved']}/18 gt={r_v14['ground_truth_matches']}/18 in {r_v14['total_seconds']}s", flush=True)

    print("[Set G] Running v1.5 serial (--jobs 1, cold)...", flush=True)
    r_v15_j1 = _run_codebase_direct(V15_ROOT, "v15_cold_j1", jobs=1, use_cache=False, cache_dir=None)
    print(f"[Set G] v1.5 j1: proved={r_v15_j1['functions_proved']}/18 gt={r_v15_j1['ground_truth_matches']}/18 in {r_v15_j1['total_seconds']}s", flush=True)

    print("[Set G] Running v1.5 parallel (--jobs 4, cold + populate cache)...", flush=True)
    r_v15_j4 = _run_codebase_direct(V15_ROOT, "v15_cold_j4", jobs=4, use_cache=True, cache_dir=cache_dir)
    print(f"[Set G] v1.5 j4 cold: proved={r_v15_j4['functions_proved']}/18 gt={r_v15_j4['ground_truth_matches']}/18 in {r_v15_j4['total_seconds']}s", flush=True)

    print("[Set G] Running v1.5 warm cached (--jobs 4, --proof-cache)...", flush=True)
    r_v15_warm = _run_codebase_direct(V15_ROOT, "v15_warm_cached", jobs=4, use_cache=True, cache_dir=cache_dir)
    print(f"[Set G] v1.5 warm: proved={r_v15_warm['functions_proved']}/18 hits={r_v15_warm['proof_cache_hits']} in {r_v15_warm['total_seconds']}s", flush=True)

    return {
        "v1.4": r_v14,
        "v1.5_cold_j1": r_v15_j1,
        "v1.5_cold_j4": r_v15_j4,
        "v1.5_warm_cached": r_v15_warm,
    }


def _load_synth_projects() -> dict[str, tuple[dict[str, dict], int, int | None]]:
    # Set C (v1.2 suite, 23 fns)
    m_c = json.loads((V12_SUITE / "manifest.json").read_text(encoding="utf-8"))
    projs_c = {
        name: {"c_root": V12_SUITE / spec["c_root"], "rust_root": V12_SUITE / spec["rust_root"], "expected": spec["expected"]}
        for name, spec in m_c["projects"].items()
    }
    # Set D (v1.3 suite, 27 fns)
    m_d = json.loads((V13_SUITE / "manifest.json").read_text(encoding="utf-8"))
    projs_d = {
        name: {"c_root": V13_SUITE / spec["c_root"], "rust_root": V13_SUITE / spec["rust_root"], "expected": spec["expected"]}
        for name, spec in m_d["projects"].items()
    }
    # Set E (v1.4 cross-paper suite, 26 fns)
    m_e = json.loads((V14_SUITE / "manifest.json").read_text(encoding="utf-8"))
    projs_e = {
        spec["name"]: {
            "c_root": V14_SUITE / spec["c_root"],
            "rust_root": V14_SUITE / spec["rust_root"],
            "expected": {fn: meta["expected"] for fn, meta in spec["ground_truth"].items()},
        }
        for spec in m_e["projects"]
    }
    return {
        "set_c_synth_v12": (projs_c, 1, None),
        "set_d_synth_v13": (projs_d, 1, None),
        "set_e_crosspaper_v14": (projs_e, 3, 3),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--jobs", type=int, default=4)
    args = ap.parse_args()

    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    runs_dir = out / "eval_runs"
    runs_dir.mkdir(exist_ok=True)
    cache_root = out / "eval_proof_cache"
    if cache_root.exists():
        shutil.rmtree(cache_root)

    solver_python = os.environ.get("AUTOMATCH_SOLVER_PYTHON", sys.executable)
    v14_ref = json.loads(V14_EVAL_JSON.read_text(encoding="utf-8"))

    env_info = {
        "platform": platform.platform(),
        "machine": platform.machine(),
        "cpu_count": os.cpu_count(),
        "python": platform.python_version(),
        "cvc5": _tool_version([solver_python, "-c", "import cvc5; print(cvc5.__version__)"]),
        "clang": _tool_version(["clang", "--version"]),
        "rustc": _tool_version(["rustc", "--version"]),
        "jobs": args.jobs,
    }

    v15_cold_flags = [
        "--compositional", "--advanced-memory", "--pbt-prefilter",
        "--unbounded-induction", "--export-verus", "--adaptive-timeout",
        "--jobs", str(args.jobs),
    ]

    t_start = time.monotonic()

    # 1. Set G (New v1.5 Extended Suite — live head-to-head v1.4 vs v1.5 serial/parallel/cached)
    set_g = _evaluate_set_g_direct(runs_dir, solver_python)

    # 2. Frozen Synthetic Sets C, D, E (multi-subproject exact mirror of evaluate_v14.py!)
    synth_sets = {}
    for set_key, (projs, mem_max, buf_max) in _load_synth_projects().items():
        cold_list, warm_list = [], []
        for pname, pspec in projs.items():
            pcache = cache_root / set_key / pname
            print(f"[{set_key}] {pname}: v1.5 cold parallel (--jobs {args.jobs})...", flush=True)
            _, wc = _run_pipeline(
                codebase=V15_ROOT, project=pname,
                c_root=pspec["c_root"], rust_root=pspec["rust_root"],
                out_dir=runs_dir / set_key / "cold" / pname,
                solver_python=solver_python,
                extra_flags=v15_cold_flags + ["--proof-cache-dir", str(pcache)],
                memory_max_elements=mem_max, buffer_max_length=buf_max,
            )
            mc = _parse_pipeline_run(runs_dir / set_key / "cold" / pname, wc, expected=pspec.get("expected"))
            mc["project"] = pname
            cold_list.append(mc)

            print(f"[{set_key}] {pname}: v1.5 warm cached...", flush=True)
            _, ww = _run_pipeline(
                codebase=V15_ROOT, project=pname,
                c_root=pspec["c_root"], rust_root=pspec["rust_root"],
                out_dir=runs_dir / set_key / "warm" / pname,
                solver_python=solver_python,
                extra_flags=v15_cold_flags + ["--proof-cache-dir", str(pcache)],
                memory_max_elements=mem_max, buffer_max_length=buf_max,
            )
            mw = _parse_pipeline_run(runs_dir / set_key / "warm" / pname, ww, expected=pspec.get("expected"))
            mw["project"] = pname
            warm_list.append(mw)
            print(f"  {pname}: proved={mc['functions_proved']}/{mc['functions_total']} cold={wc}s warm={ww}s hits={mw['proof_cache_hits']} fp={mc['false_proofs']}", flush=True)

        m_cold = _aggregate_metrics(cold_list)
        m_warm = _aggregate_metrics(warm_list)
        v14_prev = v14_ref["sets"][set_key]["v1.4"]["aggregate"]
        synth_sets[set_key] = {
            "v1.4_frozen": v14_prev,
            "v1.5_cold_parallel": m_cold,
            "v1.5_warm_cached": m_warm,
            "per_project_cold": cold_list,
        }
        print(f"[{set_key} AGG] v1.4={v14_prev['functions_proved']}/{v14_prev['functions_total']} ({v14_prev['total_seconds']}s) | v1.5 cold={m_cold['functions_proved']}/{m_cold['functions_total']} ({m_cold['total_seconds']}s) | warm={m_warm['total_seconds']}s", flush=True)

    # 3. Frozen Real Set A (3 repos, 52 fns — cold parallel + warm cached)
    set_a_cold_repos, set_a_warm_repos = [], []
    for repo in SET_A_REPOS:
        rcache = cache_root / "set_a" / repo
        print(f"[Set A] {repo}: v1.5 cold parallel (--jobs {args.jobs})...", flush=True)
        _, wc = _run_pipeline(
            codebase=V15_ROOT, project=repo,
            c_root=FROZEN_DEV / repo / "c", rust_root=FROZEN_DEV / repo / "rust",
            out_dir=runs_dir / "set_a" / "cold" / repo,
            solver_python=solver_python,
            extra_flags=v15_cold_flags + ["--proof-cache-dir", str(rcache)],
            c_flags=REPO_FLAGS.get(repo, []),
            memory_max_elements=1,
        )
        mc = _parse_pipeline_run(runs_dir / "set_a" / "cold" / repo, wc)
        mc["repo"] = repo
        set_a_cold_repos.append(mc)

        print(f"[Set A] {repo}: v1.5 warm cached...", flush=True)
        _, ww = _run_pipeline(
            codebase=V15_ROOT, project=repo,
            c_root=FROZEN_DEV / repo / "c", rust_root=FROZEN_DEV / repo / "rust",
            out_dir=runs_dir / "set_a" / "warm" / repo,
            solver_python=solver_python,
            extra_flags=v15_cold_flags + ["--proof-cache-dir", str(rcache)],
            c_flags=REPO_FLAGS.get(repo, []),
            memory_max_elements=1,
        )
        mw = _parse_pipeline_run(runs_dir / "set_a" / "warm" / repo, ww)
        mw["repo"] = repo
        set_a_warm_repos.append(mw)
        print(f"  [Set A] {repo}: proved={mc['functions_proved']}/{mc['functions_total']} cold={wc}s warm={ww}s hits={mw['proof_cache_hits']}", flush=True)

    set_a_cold_agg = _aggregate_metrics(set_a_cold_repos)
    set_a_warm_agg = _aggregate_metrics(set_a_warm_repos)

    # 4. Frozen Real Set B (9 repos, 188 fns — reuse Set A cold results + run remaining 6!)
    set_b_cold_repos = list(set_a_cold_repos)
    for repo in SET_B_REPOS:
        if repo in SET_A_REPOS:
            continue
        print(f"[Set B] {repo}: v1.5 cold parallel (--jobs {args.jobs})...", flush=True)
        _, wc = _run_pipeline(
            codebase=V15_ROOT, project=repo,
            c_root=FROZEN_DEV / repo / "c", rust_root=FROZEN_DEV / repo / "rust",
            out_dir=runs_dir / "set_b" / "cold" / repo,
            solver_python=solver_python,
            extra_flags=v15_cold_flags,
            c_flags=REPO_FLAGS.get(repo, []),
            memory_max_elements=1,
        )
        mc = _parse_pipeline_run(runs_dir / "set_b" / "cold" / repo, wc)
        mc["repo"] = repo
        set_b_cold_repos.append(mc)
        print(f"  [Set B] {repo}: proved={mc['functions_proved']}/{mc['functions_total']} cold={wc}s", flush=True)
    set_b_cold_agg = _aggregate_metrics(set_b_cold_repos)

    def _speedup(old_s: float, new_s: float) -> float:
        return round(old_s / new_s, 2) if new_s > 0 else 0.0

    def _pct_red(old_s: float, new_s: float) -> float:
        return round(100.0 * (old_s - new_s) / old_s, 1) if old_s > 0 else 0.0

    v14_a = v14_ref["sets"]["set_a_real3"]["v1.4"]["aggregate"]
    v14_b = v14_ref["sets"]["set_b_real9"]["v1.4"]["aggregate"]
    v14_c = v14_ref["sets"]["set_c_synth_v12"]["v1.4"]["aggregate"]
    v14_d = v14_ref["sets"]["set_d_synth_v13"]["v1.4"]["aggregate"]
    v14_e = v14_ref["sets"]["set_e_crosspaper_v14"]["v1.4"]["aggregate"]

    ablation = {
        "set_a_real3": {
            "v14_wall_s": v14_a["total_seconds"],
            "v15_cold_parallel_s": set_a_cold_agg["total_seconds"],
            "v15_warm_cached_s": set_a_warm_agg["total_seconds"],
            "cold_speedup_x": _speedup(v14_a["total_seconds"], set_a_cold_agg["total_seconds"]),
            "cold_time_reduction_pct": _pct_red(v14_a["total_seconds"], set_a_cold_agg["total_seconds"]),
            "warm_speedup_x": _speedup(v14_a["total_seconds"], set_a_warm_agg["total_seconds"]),
            "warm_time_reduction_pct": _pct_red(v14_a["total_seconds"], set_a_warm_agg["total_seconds"]),
        },
        "set_b_real9": {
            "v14_wall_s": v14_b["total_seconds"],
            "v15_cold_parallel_s": set_b_cold_agg["total_seconds"],
            "cold_speedup_x": _speedup(v14_b["total_seconds"], set_b_cold_agg["total_seconds"]),
            "cold_time_reduction_pct": _pct_red(v14_b["total_seconds"], set_b_cold_agg["total_seconds"]),
        },
        "set_c_synth_v12": {
            "v14_wall_s": v14_c["total_seconds"],
            "v15_cold_parallel_s": synth_sets["set_c_synth_v12"]["v1.5_cold_parallel"]["total_seconds"],
            "v15_warm_cached_s": synth_sets["set_c_synth_v12"]["v1.5_warm_cached"]["total_seconds"],
            "cold_speedup_x": _speedup(v14_c["total_seconds"], synth_sets["set_c_synth_v12"]["v1.5_cold_parallel"]["total_seconds"]),
            "warm_speedup_x": _speedup(v14_c["total_seconds"], synth_sets["set_c_synth_v12"]["v1.5_warm_cached"]["total_seconds"]),
        },
        "set_d_synth_v13": {
            "v14_wall_s": v14_d["total_seconds"],
            "v15_cold_parallel_s": synth_sets["set_d_synth_v13"]["v1.5_cold_parallel"]["total_seconds"],
            "v15_warm_cached_s": synth_sets["set_d_synth_v13"]["v1.5_warm_cached"]["total_seconds"],
            "cold_speedup_x": _speedup(v14_d["total_seconds"], synth_sets["set_d_synth_v13"]["v1.5_cold_parallel"]["total_seconds"]),
            "warm_speedup_x": _speedup(v14_d["total_seconds"], synth_sets["set_d_synth_v13"]["v1.5_warm_cached"]["total_seconds"]),
        },
        "set_e_crosspaper_v14": {
            "v14_wall_s": v14_e["total_seconds"],
            "v15_cold_parallel_s": synth_sets["set_e_crosspaper_v14"]["v1.5_cold_parallel"]["total_seconds"],
            "v15_warm_cached_s": synth_sets["set_e_crosspaper_v14"]["v1.5_warm_cached"]["total_seconds"],
            "cold_speedup_x": _speedup(v14_e["total_seconds"], synth_sets["set_e_crosspaper_v14"]["v1.5_cold_parallel"]["total_seconds"]),
            "warm_speedup_x": _speedup(v14_e["total_seconds"], synth_sets["set_e_crosspaper_v14"]["v1.5_warm_cached"]["total_seconds"]),
        },
        "set_g_extended_v15": {
            "v15_cold_serial_j1_s": set_g["v1.5_cold_j1"]["total_seconds"],
            "v15_cold_parallel_j4_s": set_g["v1.5_cold_j4"]["total_seconds"],
            "v15_warm_cached_j4_s": set_g["v1.5_warm_cached"]["total_seconds"],
            "parallel_speedup_vs_j1_x": _speedup(set_g["v1.5_cold_j1"]["total_seconds"], set_g["v1.5_cold_j4"]["total_seconds"]),
            "warm_speedup_vs_j1_x": _speedup(set_g["v1.5_cold_j1"]["total_seconds"], set_g["v1.5_warm_cached"]["total_seconds"]),
        },
    }

    diff_fuzz_path = out / "diff_fuzz_benchmark_v15.json"
    diff_fuzz_summary = None
    if diff_fuzz_path.is_file():
        df = json.loads(diff_fuzz_path.read_text(encoding="utf-8"))
        diff_fuzz_summary = {k: v for k, v in df.items() if k not in {"repos", "repairs", "injected_defect_trials"}}

    final_report = {
        "schema_version": 1,
        "version": "1.5.0",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "environment": env_info,
        "total_benchmark_wall_seconds": round(time.monotonic() - t_start, 2),
        "real_repository_formal_sets": {
            "set_a_real3": {
                "v1.4_frozen": v14_a,
                "v1.5_cold_parallel": {"summary": set_a_cold_agg, "repos": set_a_cold_repos},
                "v1.5_warm_cached": {"summary": set_a_warm_agg, "repos": set_a_warm_repos},
            },
            "set_b_real9": {
                "v1.4_frozen": v14_b,
                "v1.5_cold_parallel": {"summary": set_b_cold_agg, "repos": set_b_cold_repos},
            },
        },
        "real_repository_differential_fuzzing_set_f": diff_fuzz_summary,
        "synthetic_formal_sets": {
            **synth_sets,
            "set_g_extended_v15": set_g,
        },
        "performance_ablation": ablation,
    }

    (out / "evaluation_summary_v15.json").write_text(json.dumps(final_report, indent=2) + "\n", encoding="utf-8")
    (out / "perf_ablation_v15.json").write_text(json.dumps(ablation, indent=2) + "\n", encoding="utf-8")

    csv_rows = [
        ("Set A (Real 3-Repo, 52 fns)", "real", "v1.4", v14_a),
        ("Set A (Real 3-Repo, 52 fns)", "real", "v1.5_cold_j4", set_a_cold_agg),
        ("Set A (Real 3-Repo, 52 fns)", "real", "v1.5_warm_cache", set_a_warm_agg),
        ("Set B (Real 9-Repo, 188 fns)", "real", "v1.4", v14_b),
        ("Set B (Real 9-Repo, 188 fns)", "real", "v1.5_cold_j4", set_b_cold_agg),
        ("Set C (Synth v1.2, 23 fns)", "synthetic", "v1.4", v14_c),
        ("Set C (Synth v1.2, 23 fns)", "synthetic", "v1.5_cold_j4", synth_sets["set_c_synth_v12"]["v1.5_cold_parallel"]),
        ("Set C (Synth v1.2, 23 fns)", "synthetic", "v1.5_warm_cache", synth_sets["set_c_synth_v12"]["v1.5_warm_cached"]),
        ("Set D (Synth v1.3, 27 fns)", "synthetic", "v1.4", v14_d),
        ("Set D (Synth v1.3, 27 fns)", "synthetic", "v1.5_cold_j4", synth_sets["set_d_synth_v13"]["v1.5_cold_parallel"]),
        ("Set D (Synth v1.3, 27 fns)", "synthetic", "v1.5_warm_cache", synth_sets["set_d_synth_v13"]["v1.5_warm_cached"]),
        ("Set E (Synth v1.4, 26 fns)", "synthetic", "v1.4", v14_e),
        ("Set E (Synth v1.4, 26 fns)", "synthetic", "v1.5_cold_j4", synth_sets["set_e_crosspaper_v14"]["v1.5_cold_parallel"]),
        ("Set E (Synth v1.4, 26 fns)", "synthetic", "v1.5_warm_cache", synth_sets["set_e_crosspaper_v14"]["v1.5_warm_cached"]),
        ("Set G (Synth v1.5, 18 fns)", "synthetic", "v1.4", set_g["v1.4"]),
        ("Set G (Synth v1.5, 18 fns)", "synthetic", "v1.5_cold_j1", set_g["v1.5_cold_j1"]),
        ("Set G (Synth v1.5, 18 fns)", "synthetic", "v1.5_cold_j4", set_g["v1.5_cold_j4"]),
        ("Set G (Synth v1.5, 18 fns)", "synthetic", "v1.5_warm_cache", set_g["v1.5_warm_cached"]),
    ]
    with (out / "v14_vs_v15_comparison.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["benchmark_set", "kind", "version", "functions_total", "functions_proved", "coverage_pct", "functions_different", "functions_unknown", "false_proofs", "solver_seconds", "total_seconds"])
        for bname, kind, ver, m in csv_rows:
            w.writerow([bname, kind, ver, m.get("functions_total"), m.get("functions_proved"), m.get("coverage_pct"), m.get("functions_different"), m.get("functions_unknown"), m.get("false_proofs", 0), m.get("solver_seconds"), m.get("total_seconds")])

    print(f"\n[EVALUATION v1.5 COMPLETE] {out / 'evaluation_summary_v15.json'} in {final_report['total_benchmark_wall_seconds']}s")
    print(json.dumps(ablation, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
