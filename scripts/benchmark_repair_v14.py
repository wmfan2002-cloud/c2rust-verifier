#!/usr/bin/env python3
"""Controlled repair benchmark for C-to-Rust Verifier v1.4.

Compares v1.3 single-round baseline offline repair (`--repair-rounds 1` on v1.3)
against v1.4 iterative counterexample-guided + deterministic rustc diagnostic repair
(`--repair-rounds 3` on v1.4) across Set E buggy functions + a dedicated compiler-error
repair micro-benchmark (E0384 mutability, E0308 semicolon/borrow/deref, mismatched
delimiters from VERT Figs. 4-6).

Measures accepted repairs, rejections, regressions, rounds executed, counterexamples
accumulated, rustc auto-fixes applied, and wall-clock time, writing
outputs/v14/repair_benchmark_v14.json.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

V14_ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = V14_ROOT.parents[1]
V13_ROOT = PROJECT_ROOT / "work" / "v13-development"
V14_SUITE = V14_ROOT / "benchmarks" / "v14-suite"
DEFAULT_OUT = PROJECT_ROOT / "outputs" / "v14"

sys.path.insert(0, str(V14_ROOT))
from automatch import rustc_repair


def _run_repair_suite(codebase: Path, extra_flags: list[str], suite: str, out_dir: Path, solver_python: str) -> dict:
    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    base = V14_SUITE / suite
    argv = [
        solver_python,
        "-m",
        "automatch.pipeline",
        "--project",
        suite,
        "--c-root",
        str(base / "c"),
        "--rust-root",
        str(base / "rust"),
        "--out",
        str(out_dir),
        "--k",
        "2",
        "--rounds",
        "1",
        "--permutations",
        "2",
        "--timeout",
        "60",
        "--loop-bound",
        "16",
        "--memory-max-elements",
        "3",
        "--buffer-max-length",
        "3",
        "--max-functions",
        "30",
        "--max-checks",
        "120",
        "--max-agent-calls",
        "0",
        "--repair",
        "--repair-max-functions",
        "10",
        "--repair-max-patches",
        "8",
        *extra_flags,
    ]
    env = dict(os.environ)
    env["AUTOMATCH_SOLVER_PYTHON"] = solver_python
    t0 = time.monotonic()
    proc = subprocess.run(argv, cwd=str(codebase), env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=1800)
    elapsed = round(time.monotonic() - t0, 3)
    (out_dir / "repair.run.log").write_text(proc.stdout)
    rs_path = out_dir / "repair-summary.json"
    rep = json.loads(rs_path.read_text()) if rs_path.is_file() else {"attempted": 0, "accepted_candidate_repairs": 0, "results": []}
    results = rep.get("results", [])
    accepted_names = []
    rejected_regressions = 0
    total_rounds = 0
    total_cexs = 0
    total_rustc_fixes = 0
    patch_kinds = []
    for item in results:
        total_rounds += int(item.get("rounds_executed") or 1)
        total_cexs += int(item.get("counterexamples_collected") or 1)
        total_rustc_fixes += int(item.get("rustc_repairs_applied") or 0)
        if item.get("status") == "REJECTED_REPOSITORY_REGRESSION":
            rejected_regressions += 1
        if item.get("accepted"):
            for p in item.get("patches", []):
                if p.get("status") == "ACCEPTED_CANDIDATE_PATCH":
                    ed = p.get("edit", {})
                    accepted_names.append(ed.get("qualified_name") or item.get("rust_entry"))
                    patch_kinds.append(ed.get("kind"))
    return {
        "returncode": proc.returncode,
        "wall_seconds": elapsed,
        "attempted_targets": int(rep.get("attempted", 0)),
        "accepted_repairs": int(rep.get("accepted_candidate_repairs", 0)),
        "accepted_functions": accepted_names,
        "accepted_patch_kinds": patch_kinds,
        "rejected_repository_regressions": rejected_regressions,
        "total_rounds_executed": total_rounds,
        "total_counterexamples_collected": total_cexs,
        "total_rustc_repairs_applied": total_rustc_fixes,
        "original_sources_modified": bool(rep.get("original_sources_modified", False)),
    }


def _benchmark_rustc_diagnostic_cases() -> dict:
    """Test real rustc compilation failures repaired by automatch.rustc_repair (VERT Figs. 4-6)."""
    cases = [
        {
            "id": "vert_fig4_mismatched_delimiter",
            "src": "pub fn f(x: u32) -> u32 {\n    let y = (x + 1];\n    y\n}\n",
            "fn": {"line": 1, "column": 1, "end_line": 4, "end_column": 2},
        },
        {
            "id": "vert_fig6_e0384_missing_mut",
            "src": "pub fn f(x: u32) -> u32 {\n    let acc = x;\n    acc = acc.wrapping_add(1);\n    acc\n}\n",
            "fn": {"line": 1, "column": 1, "end_line": 5, "end_column": 2},
        },
        {
            "id": "vert_fig5_e0308_trailing_semicolon",
            "src": "pub fn f(x: u32) -> u32 {\n    x.wrapping_add(1);\n}\n",
            "fn": {"line": 1, "column": 1, "end_line": 3, "end_column": 2},
        },
        {
            "id": "vert_fig5_e0308_missing_borrow",
            "src": "fn helper(v: &u32) -> u32 { *v }\npub fn f(x: u32) -> u32 {\n    helper(x)\n}\n",
            "fn": {"line": 2, "column": 1, "end_line": 4, "end_column": 2},
        },
        {
            "id": "vert_fig5_e0308_missing_deref",
            "src": "pub fn f(x: &u32) -> u32 {\n    x\n}\n",
            "fn": {"line": 1, "column": 1, "end_line": 3, "end_column": 2},
        },
    ]
    rows = []
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        for case in cases:
            rs = t / f"{case['id']}.rs"
            rlib = t / f"lib{case['id']}.rlib"
            rs.write_text(case["src"])
            p1 = subprocess.run(["rustc", "--crate-type=lib", str(rs), "-o", str(rlib)], capture_output=True, text=True)
            repaired_src, applied = rustc_repair.apply_rustc_repairs(case["fn"], case["src"], p1.stderr)
            compiles_after = False
            if applied:
                rs.write_text(repaired_src)
                p2 = subprocess.run(["rustc", "--crate-type=lib", str(rs), "-o", str(rlib)], capture_output=True, text=True)
                compiles_after = p2.returncode == 0
            rows.append({
                "id": case["id"],
                "initial_compile_failed": p1.returncode != 0,
                "fixes_applied": applied,
                "compiles_after_repair": compiles_after,
            })
    return {
        "total_cases": len(rows),
        "repaired_and_compiled": sum(1 for r in rows if r["initial_compile_failed"] and r["compiles_after_repair"]),
        "cases": rows,
    }


def main():
    out = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else DEFAULT_OUT
    out.mkdir(parents=True, exist_ok=True)
    solver_python = sys.executable

    print("[repair-bench] Running real rustc diagnostic repair micro-benchmark ...", flush=True)
    rustc_diag = _benchmark_rustc_diagnostic_cases()
    print(f"  rustc diagnostic auto-repairs: {rustc_diag['repaired_and_compiled']}/{rustc_diag['total_cases']}", flush=True)

    suites = ["rustassure_strings_suite", "vert_pointer_suite"]
    comparison = {"v1.3_baseline_single_round": {}, "v1.4_iterative_guided": {}}
    for suite in suites:
        print(f"[repair-bench] v1.3 baseline repair -> {suite} ...", flush=True)
        comparison["v1.3_baseline_single_round"][suite] = _run_repair_suite(
            V13_ROOT,
            ["--compositional", "--advanced-memory"],
            suite,
            out / "runs" / "repair_bench" / "v1.3" / suite,
            solver_python,
        )
        print("  v1.3:", comparison["v1.3_baseline_single_round"][suite], flush=True)

        print(f"[repair-bench] v1.4 iterative guided repair -> {suite} ...", flush=True)
        comparison["v1.4_iterative_guided"][suite] = _run_repair_suite(
            V14_ROOT,
            ["--compositional", "--advanced-memory", "--pbt-prefilter", "--repair-rounds", "3"],
            suite,
            out / "runs" / "repair_bench" / "v1.4" / suite,
            solver_python,
        )
        print("  v1.4:", comparison["v1.4_iterative_guided"][suite], flush=True)

    summary = {
        "schema_version": 1,
        "version": "1.4.0",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "rustc_diagnostic_microbenchmark": rustc_diag,
        "suite_comparison": comparison,
        "totals": {
            cfg: {
                "attempted_targets": sum(s["attempted_targets"] for s in d.values()),
                "accepted_repairs": sum(s["accepted_repairs"] for s in d.values()),
                "accepted_functions": [fn for s in d.values() for fn in s["accepted_functions"]],
                "rejected_repository_regressions": sum(s["rejected_repository_regressions"] for s in d.values()),
                "wall_seconds": round(sum(s["wall_seconds"] for s in d.values()), 3),
            }
            for cfg, d in comparison.items()
        },
    }
    dest = out / "repair_benchmark_v14.json"
    dest.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Saved repair benchmark to {dest}", flush=True)


if __name__ == "__main__":
    main()
