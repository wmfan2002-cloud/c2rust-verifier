#!/usr/bin/env python3
"""Controlled 5-way quantitative evaluation harness for C-to-Rust Verifier v1.2.

Compares:
  1. v1.1               (frozen v1.1 baseline codebase)
  2. v1.2-base          (v1.2 --no-compositional --no-advanced-memory)
  3. v1.2-compositional (v1.2 --compositional --no-advanced-memory)
  4. v1.2-memory        (v1.2 --no-compositional --advanced-memory)
  5. v1.2-full          (v1.2 --compositional --advanced-memory)

Preserves separate denominators for:
  - Set A: Frozen 3-repo baseline (chtrie, kd3, lib2bit; 52 C functions)
  - Set B: Frozen 9-repo corpus (188 C functions)
  - Set C: v1.2 dedicated Compositional & Pointer/Memory suite (23 C functions)
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time


V12_ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = V12_ROOT.parents[1]
V11_ROOT = PROJECT_ROOT / "work" / "v11-development"
FROZEN_DEV = PROJECT_ROOT / "outputs" / "v11" / "frozen-development"
V11_FROZEN_RESULTS = PROJECT_ROOT / "outputs" / "v11" / "candidate-11"
V12_SUITE = V12_ROOT / "benchmarks" / "v12-suite"
DEFAULT_OUT = PROJECT_ROOT / "outputs" / "v12"

SET_A_REPOS = ["chtrie", "kd3", "lib2bit"]
SET_B_REPOS = [
    "bzip2",
    "chtrie",
    "csyncmers",
    "kd3",
    "lib2bit",
    "libvcd",
    "quadtree",
    "rect_pack_h",
    "rubiksolver",
]
REPO_FLAGS = {
    "rect_pack_h": ["-DRECT_PACK_H_IMPL"],
}

CONFIGS = {
    "v1.1": {"codebase": V11_ROOT, "flags": []},
    "v1.2-base": {"codebase": V12_ROOT, "flags": ["--no-compositional", "--no-advanced-memory"]},
    "v1.2-compositional": {"codebase": V12_ROOT, "flags": ["--compositional", "--no-advanced-memory"]},
    "v1.2-memory": {"codebase": V12_ROOT, "flags": ["--no-compositional", "--advanced-memory"]},
    "v1.2-full": {"codebase": V12_ROOT, "flags": ["--compositional", "--advanced-memory"]},
}


def _run_cmd(argv: list[str], cwd: Path, env: dict[str, str], timeout_s: int = 1200) -> tuple[int, str, float]:
    t0 = time.monotonic()
    proc = subprocess.run(
        argv,
        cwd=str(cwd),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=timeout_s,
    )
    return proc.returncode, proc.stdout, round(time.monotonic() - t0, 3)


def _tool_version(cmd: list[str]) -> str:
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=15)
        return (p.stdout or p.stderr).strip().splitlines()[0] if (p.stdout or p.stderr).strip() else "unknown"
    except Exception:
        return "unavailable"


def _environment_info(solver_python: str) -> dict:
    cvc5_ver = _tool_version([solver_python, "-c", "import cvc5; print(cvc5.__version__)"])
    return {
        "platform": platform.platform(),
        "machine": platform.machine(),
        "python": platform.python_version(),
        "solver_python": solver_python,
        "cvc5": cvc5_ver,
        "clang": _tool_version(["clang", "--version"]),
        "rustc": _tool_version(["rustc", "--version"]),
        "cargo": _tool_version(["cargo", "--version"]),
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }


def _parse_run_metrics(out_dir: Path, expected: dict[str, str] | None = None) -> dict:
    cov = json.loads((out_dir / "verification-coverage.json").read_text())
    summ = json.loads((out_dir / "summary.json").read_text())
    results = json.loads((out_dir / "results.json").read_text())

    fn_statuses = {f["name"]: f["status"] for f in cov.get("functions", [])}
    fn_proved = int(cov.get("functions_with_scoped_candidate_proof", 0))
    fn_total = int(cov.get("functions_in_inventory", 0))
    fn_attempted = int(cov.get("functions_attempted", 0))
    fn_diff = sum(1 for f in cov.get("functions", []) if f["status"] == "CANDIDATE_DIFFERENCES")
    fn_unk = sum(1 for f in cov.get("functions", []) if f["status"] == "UNKNOWN")

    checks_attempted = int(cov.get("candidate_checks_attempted", 0))
    checks_proved = int(cov.get("candidate_checks_proved", 0))
    checks_diff = 0
    checks_unk = 0
    build_attempts = 0
    build_failures = 0
    solver_seconds = 0.0
    alias_topos = Counter()
    aliasing_defects = 0
    heap_proofs = 0
    unknown_causes = Counter()

    for row in results:
        for att in row.get("attempts", []):
            v = att.get("verification", {})
            st = v.get("status", "UNKNOWN")
            if st == "DIFFERENT":
                checks_diff += 1
            elif st == "UNKNOWN":
                checks_unk += 1
            s_sec = float(v.get("solver", {}).get("seconds") or 0.0)
            if s_sec == 0.0 and att.get("artifact_directory"):
                att_dir = out_dir / att["artifact_directory"]
                sr = att_dir / "solver-result.json"
                if sr.exists():
                    try:
                        s_sec += float(json.loads(sr.read_text()).get("seconds") or 0.0)
                    except Exception:
                        pass
                else:
                    for esr in sorted(att_dir.glob("extent-*/solver-result.json")):
                        try:
                            s_sec += float(json.loads(esr.read_text()).get("seconds") or 0.0)
                        except Exception:
                            pass
            solver_seconds += s_sec
            # Track build failures
            diag = att.get("diagnosis", {})
            cat = diag.get("category", "")
            build_attempts += 1
            if cat == "build_or_configuration":
                build_failures += 1
            # Track pointer/memory topologies and heap proofs
            for er in v.get("extent_results", []):
                mode = er.get("topology_mode", "disjoint")
                if er.get("status") == "PROVED_SCOPED":
                    alias_topos[mode] += 1
                elif er.get("status") == "DIFFERENT" and mode == "aliased":
                    aliasing_defects += 1
            ce = v.get("counterexample", {})
            if st == "DIFFERENT" and ce.get("topology_mode") == "aliased":
                aliasing_defects = max(aliasing_defects, 1)
            obs_c = v.get("observation_contract") or {}
            if st == "PROVED_SCOPED" and (
                obs_c.get("memory", {}).get("policy") == "heap_constructor_return_and_adapter_output"
                or obs_c.get("bounded_vec_fields")
            ):
                heap_proofs += 1

    # Function-level unknown breakdown
    for f in cov.get("functions", []):
        if f["status"] == "UNKNOWN":
            res_stage = (f.get("resolution") or {}).get("stage", "unknown")
            causes = (f.get("resolution") or {}).get("causes", [])
            if causes:
                cats = Counter(c.get("category", res_stage) for c in causes)
                top_cat = cats.most_common(1)[0][0]
            else:
                top_cat = res_stage
            unknown_causes[top_cat] += 1

    comp = cov.get("compositional_verification") or {
        "enabled": False,
        "functions_proved_independently": fn_proved,
        "functions_proved_compositionally": 0,
        "summaries_generated": 0,
        "unique_summaries_reused": 0,
        "ir_call_sites_summarized": 0,
        "composition_failures": {},
    }

    false_proofs = []
    expected_matches = 0
    if expected:
        for fname, exp_status in expected.items():
            got = fn_statuses.get(fname, "MISSING")
            if got == exp_status:
                expected_matches += 1
            if got == "PROVED_SCOPED_CANDIDATE" and exp_status != "PROVED_SCOPED_CANDIDATE":
                false_proofs.append({"function": fname, "expected": exp_status, "got": got})

    return {
        "functions_total": fn_total,
        "functions_attempted": fn_attempted,
        "functions_proved": fn_proved,
        "functions_different": fn_diff,
        "functions_unknown": fn_unk,
        "function_proof_coverage": round(fn_proved / fn_total, 4) if fn_total else 0.0,
        "eligible_success_rate": round(fn_proved / fn_attempted, 4) if fn_attempted else 0.0,
        "checks_attempted": checks_attempted,
        "checks_proved": checks_proved,
        "checks_different": checks_diff,
        "checks_unknown": checks_unk,
        "check_proof_rate": round(checks_proved / checks_attempted, 4) if checks_attempted else 0.0,
        "build_success_rate": round((build_attempts - build_failures) / build_attempts, 4) if build_attempts else 1.0,
        "build_failures": build_failures,
        "total_seconds": float(summ.get("seconds", 0.0)),
        "solver_seconds": round(max(float(cov.get("solver_execution_seconds") or 0.0), solver_seconds), 4),
        "source_integrity": bool(summ.get("source_integrity", False)),
        "compositional": comp,
        "pointer_memory": {
            "alias_topologies_proved": dict(alias_topos),
            "aliasing_defects_detected": aliasing_defects,
            "heap_or_vec_proofs": heap_proofs,
            "functions_with_final_memory_proof": int(cov.get("functions_with_final_memory_proof", 0)),
            "functions_with_record_state_proof": int(cov.get("functions_with_record_state_proof", 0)),
            "functions_with_record_return_proof": int(cov.get("functions_with_record_return_proof", 0)),
            "functions_with_bounded_buffer_proof": int(cov.get("functions_with_bounded_buffer_proof", 0)),
        },
        "unknown_causes": dict(unknown_causes),
        "diagnosis_counts": cov.get("diagnosis_counts", {}),
        "function_statuses": fn_statuses,
        "false_proof_count": len(false_proofs),
        "false_proofs": false_proofs,
        "expected_matches": expected_matches if expected else None,
        "expected_total": len(expected) if expected else None,
    }


def run_single(
    config_name: str,
    project: str,
    c_root: Path,
    rust_root: Path,
    out_dir: Path,
    solver_python: str,
    *,
    c_flags: list[str] | None = None,
    memory_max_elements: int = 1,
    timeout: int = 60,
    expected: dict[str, str] | None = None,
    reuse_existing: bool = True,
) -> dict:
    if reuse_existing and (out_dir / "verification-coverage.json").exists() and (out_dir / "summary.json").exists():
        print(f"  [reuse] {config_name} / {project}", flush=True)
        return _parse_run_metrics(out_dir, expected=expected)

    if out_dir.exists():
        shutil.rmtree(out_dir)

    cfg = CONFIGS[config_name]
    env = dict(os.environ)
    env["PYTHONPATH"] = str(cfg["codebase"])
    env["AUTOMATCH_SOLVER_PYTHON"] = solver_python
    argv = [
        solver_python,
        "-m",
        "automatch.pipeline",
        "--project",
        project,
        "--c-root",
        str(c_root),
        "--rust-root",
        str(rust_root),
        "--out",
        str(out_dir),
        "--k",
        "3",
        "--rounds",
        "1",
        "--permutations",
        "2",
        "--max-functions",
        "100",
        "--max-checks",
        "120",
        "--timeout",
        str(timeout),
        "--loop-bound",
        "16",
        "--memory-max-elements",
        str(memory_max_elements),
        "--buffer-max-length",
        "3",
        *cfg["flags"],
    ]
    for fl in (c_flags or []):
        argv.append(f"--c-flag={fl}")

    print(f"  [run]   {config_name:18s} / {project:14s} ...", flush=True)
    rc, log, wall = _run_cmd(argv, cfg["codebase"], env)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "eval-harness.log").write_text(log)
    if rc != 0:
        raise RuntimeError(f"Pipeline failed ({rc}) for {config_name}/{project}: {log[-500:]}")
    metrics = _parse_run_metrics(out_dir, expected=expected)
    metrics["wall_seconds"] = wall
    print(
        f"          -> proved={metrics['functions_proved']}/{metrics['functions_total']}, "
        f"diff={metrics['functions_different']}, unk={metrics['functions_unknown']}, "
        f"false_proofs={metrics['false_proof_count']}, sec={metrics['total_seconds']:.1f}s "
        f"(solver={metrics['solver_seconds']:.3f}s)",
        flush=True,
    )
    return metrics


def aggregate_repos(repo_metrics: dict[str, dict]) -> dict:
    total_fn = sum(m["functions_total"] for m in repo_metrics.values())
    total_att = sum(m["functions_attempted"] for m in repo_metrics.values())
    total_proved = sum(m["functions_proved"] for m in repo_metrics.values())
    total_diff = sum(m["functions_different"] for m in repo_metrics.values())
    total_unk = sum(m["functions_unknown"] for m in repo_metrics.values())
    total_chk_att = sum(m["checks_attempted"] for m in repo_metrics.values())
    total_chk_pr = sum(m["checks_proved"] for m in repo_metrics.values())
    total_chk_df = sum(m["checks_different"] for m in repo_metrics.values())
    total_chk_un = sum(m["checks_unknown"] for m in repo_metrics.values())
    total_sec = round(sum(m["total_seconds"] for m in repo_metrics.values()), 2)
    total_solver = round(sum(m["solver_seconds"] for m in repo_metrics.values()), 4)
    total_false = sum(m["false_proof_count"] for m in repo_metrics.values())
    indep = sum(m["compositional"].get("functions_proved_independently", 0) for m in repo_metrics.values())
    comp = sum(m["compositional"].get("functions_proved_compositionally", 0) for m in repo_metrics.values())
    s_gen = sum(m["compositional"].get("summaries_generated", 0) for m in repo_metrics.values())
    s_reused = sum(m["compositional"].get("unique_summaries_reused", 0) for m in repo_metrics.values())
    ir_sites = sum(m["compositional"].get("ir_call_sites_summarized", 0) for m in repo_metrics.values())
    alias_defects = sum(m["pointer_memory"].get("aliasing_defects_detected", 0) for m in repo_metrics.values())
    heap_proofs = sum(m["pointer_memory"].get("heap_or_vec_proofs", 0) for m in repo_metrics.values())
    unk_causes = Counter()
    for m in repo_metrics.values():
        unk_causes.update(m.get("unknown_causes", {}))
    return {
        "functions_total": total_fn,
        "functions_attempted": total_att,
        "functions_proved": total_proved,
        "functions_different": total_diff,
        "functions_unknown": total_unk,
        "function_proof_coverage": round(total_proved / total_fn, 4) if total_fn else 0.0,
        "eligible_success_rate": round(total_proved / total_att, 4) if total_att else 0.0,
        "checks_attempted": total_chk_att,
        "checks_proved": total_chk_pr,
        "checks_different": total_chk_df,
        "checks_unknown": total_chk_un,
        "check_proof_rate": round(total_chk_pr / total_chk_att, 4) if total_chk_att else 0.0,
        "total_seconds": total_sec,
        "solver_seconds": total_solver,
        "false_proof_count": total_false,
        "compositional": {
            "functions_proved_independently": indep,
            "functions_proved_compositionally": comp,
            "summaries_generated": s_gen,
            "unique_summaries_reused": s_reused,
            "ir_call_sites_summarized": ir_sites,
        },
        "pointer_memory": {
            "aliasing_defects_detected": alias_defects,
            "heap_or_vec_proofs": heap_proofs,
        },
        "unknown_causes": dict(unk_causes),
        "all_source_integrity": all(m.get("source_integrity", False) for m in repo_metrics.values()),
    }


def write_comparison_csv(path: Path, rows: list[dict]) -> None:
    if not rows:
        return
    fieldnames = list(rows[0].keys())
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames)
        w.writeheader()
        w.writerows(rows)


def main() -> int:
    parser = argparse.ArgumentParser(description="Run v1.2 controlled 5-way quantitative evaluation.")
    parser.add_argument("--suite", choices=["set_c", "set_a", "set_b", "all"], default="all")
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    parser.add_argument("--solver-python", default=sys.executable)
    parser.add_argument("--force", action="store_true", help="Re-run even if output directory already exists.")
    parser.add_argument("--comp-repeats", type=int, default=2, help="Timing repeats for comp_suite.")
    args = parser.parse_args()

    args.out.mkdir(parents=True, exist_ok=True)
    reuse = not args.force

    manifest = json.loads((V12_SUITE / "manifest.json").read_text())
    summary_path = args.out / "evaluation_summary.json"
    summary = json.loads(summary_path.read_text()) if summary_path.exists() else {}
    summary["environment"] = _environment_info(args.solver_python)
    summary["configurations"] = {k: v["flags"] for k, v in CONFIGS.items()}

    # 1. Benchmark Set C: v12-suite (comp_suite + mem_suite) across all 5 configs
    if args.suite in {"set_c", "all"}:
        print("\n=== Benchmark Set C: v1.2 Dedicated Compositional & Pointer/Memory Suite ===", flush=True)
        set_c_results = {}
        set_c_csv_rows = []
        timing_repeats = {}

        for cfg_name in CONFIGS:
            per_proj = {}
            for proj, info in manifest["projects"].items():
                out_dir = args.out / "runs" / "set_c" / cfg_name / proj
                per_proj[proj] = run_single(
                    cfg_name,
                    proj,
                    V12_SUITE / info["c_root"],
                    V12_SUITE / info["rust_root"],
                    out_dir,
                    args.solver_python,
                    memory_max_elements=3,
                    expected=info["expected"],
                    reuse_existing=reuse,
                )
            agg = aggregate_repos(per_proj)
            set_c_results[cfg_name] = {"projects": per_proj, "aggregate": agg}
            set_c_csv_rows.append({
                "config": cfg_name,
                "comp_proved": per_proj["comp_suite"]["functions_proved"],
                "comp_total": per_proj["comp_suite"]["functions_total"],
                "mem_proved": per_proj["mem_suite"]["functions_proved"],
                "mem_total": per_proj["mem_suite"]["functions_total"],
                "total_proved": agg["functions_proved"],
                "total_functions": agg["functions_total"],
                "coverage_pct": round(agg["function_proof_coverage"] * 100, 1),
                "functions_different": agg["functions_different"],
                "functions_unknown": agg["functions_unknown"],
                "independent_proofs": agg["compositional"]["functions_proved_independently"],
                "compositional_proofs": agg["compositional"]["functions_proved_compositionally"],
                "summaries_reused": agg["compositional"]["unique_summaries_reused"],
                "ir_call_sites_summarized": agg["compositional"]["ir_call_sites_summarized"],
                "aliasing_defects_detected": agg["pointer_memory"]["aliasing_defects_detected"],
                "false_proof_count": agg["false_proof_count"],
                "solver_seconds": agg["solver_seconds"],
                "total_seconds": agg["total_seconds"],
            })

        # Repeated timing trials on comp_suite for v1.2-base vs v1.2-compositional
        for cfg_name in ("v1.2-base", "v1.2-compositional", "v1.2-full"):
            trials = [set_c_results[cfg_name]["projects"]["comp_suite"]["solver_seconds"]]
            walls = [set_c_results[cfg_name]["projects"]["comp_suite"]["total_seconds"]]
            for rep in range(2, args.comp_repeats + 1):
                out_rep = args.out / "runs" / "set_c_repeats" / f"{cfg_name}_rep{rep}" / "comp_suite"
                m = run_single(
                    cfg_name,
                    "comp_suite",
                    V12_SUITE / manifest["projects"]["comp_suite"]["c_root"],
                    V12_SUITE / manifest["projects"]["comp_suite"]["rust_root"],
                    out_rep,
                    args.solver_python,
                    memory_max_elements=3,
                    expected=manifest["projects"]["comp_suite"]["expected"],
                    reuse_existing=reuse,
                )
                trials.append(m["solver_seconds"])
                walls.append(m["total_seconds"])
            timing_repeats[cfg_name] = {
                "solver_seconds_trials": trials,
                "solver_seconds_mean": round(sum(trials) / len(trials), 4),
                "total_seconds_trials": walls,
                "total_seconds_mean": round(sum(walls) / len(walls), 2),
            }

        summary["set_c"] = {"configs": set_c_results, "comp_suite_timing_repeats": timing_repeats}
        write_comparison_csv(args.out / "set_c_comparison.csv", set_c_csv_rows)
        summary_path.write_text(json.dumps(summary, indent=2) + "\n")

    # 2. Benchmark Set A: Frozen 3-Repo Baseline (chtrie, kd3, lib2bit; 52 C functions)
    if args.suite in {"set_a", "all"}:
        print("\n=== Benchmark Set A: Frozen 3-Repository Baseline (52 C Functions) ===", flush=True)
        set_a_results = {}
        set_a_csv_rows = []
        for cfg_name in CONFIGS:
            per_repo = {}
            for repo in SET_A_REPOS:
                if cfg_name == "v1.1" and (V11_FROZEN_RESULTS / repo / "verification-coverage.json").exists():
                    print(f"  [v1.1]  v1.1               / {repo:14s} (frozen candidate-11)", flush=True)
                    per_repo[repo] = _parse_run_metrics(V11_FROZEN_RESULTS / repo)
                else:
                    out_dir = args.out / "runs" / "set_ab" / cfg_name / repo
                    per_repo[repo] = run_single(
                        cfg_name,
                        repo,
                        FROZEN_DEV / repo / "c",
                        FROZEN_DEV / repo / "rust",
                        out_dir,
                        args.solver_python,
                        c_flags=REPO_FLAGS.get(repo, []),
                        memory_max_elements=1,
                        reuse_existing=reuse,
                    )
            agg = aggregate_repos(per_repo)
            set_a_results[cfg_name] = {"repositories": per_repo, "aggregate": agg}
            set_a_csv_rows.append({
                "config": cfg_name,
                "chtrie_proved": per_repo["chtrie"]["functions_proved"],
                "kd3_proved": per_repo["kd3"]["functions_proved"],
                "lib2bit_proved": per_repo["lib2bit"]["functions_proved"],
                "total_proved": agg["functions_proved"],
                "total_functions": agg["functions_total"],
                "coverage_pct": round(agg["function_proof_coverage"] * 100, 1),
                "checks_proved": agg["checks_proved"],
                "checks_attempted": agg["checks_attempted"],
                "check_proof_rate_pct": round(agg["check_proof_rate"] * 100, 1),
                "functions_different": agg["functions_different"],
                "functions_unknown": agg["functions_unknown"],
                "heap_or_vec_proofs": agg["pointer_memory"]["heap_or_vec_proofs"],
                "solver_seconds": agg["solver_seconds"],
                "total_seconds": agg["total_seconds"],
            })
        summary["set_a"] = {"denominator": 52, "repos": SET_A_REPOS, "configs": set_a_results}
        write_comparison_csv(args.out / "set_a_comparison.csv", set_a_csv_rows)
        summary_path.write_text(json.dumps(summary, indent=2) + "\n")

    # 3. Benchmark Set B: Frozen 9-Repository Corpus (188 C functions)
    if args.suite in {"set_b", "all"}:
        print("\n=== Benchmark Set B: Frozen 9-Repository Corpus (188 C Functions) ===", flush=True)
        set_b_results = {}
        set_b_csv_rows = []
        # Run v1.2-full live on ALL 9 repos first so every repo is freshly verified on v1.2,
        # and run all 4 v1.2 ablation configs live on the 5 repos affected by v1.2 features.
        ablation_repos = set(SET_A_REPOS) | {"quadtree", "rect_pack_h"}
        for repo in SET_B_REPOS:
            run_single(
                "v1.2-full",
                repo,
                FROZEN_DEV / repo / "c",
                FROZEN_DEV / repo / "rust",
                args.out / "runs" / "set_ab" / "v1.2-full" / repo,
                args.solver_python,
                c_flags=REPO_FLAGS.get(repo, []),
                memory_max_elements=1,
                reuse_existing=reuse,
            )
        for cfg_name in CONFIGS:
            per_repo = {}
            for repo in SET_B_REPOS:
                if cfg_name == "v1.1":
                    per_repo[repo] = _parse_run_metrics(V11_FROZEN_RESULTS / repo)
                elif cfg_name == "v1.2-full" or repo in ablation_repos:
                    out_dir = args.out / "runs" / "set_ab" / cfg_name / repo
                    per_repo[repo] = run_single(
                        cfg_name,
                        repo,
                        FROZEN_DEV / repo / "c",
                        FROZEN_DEV / repo / "rust",
                        out_dir,
                        args.solver_python,
                        c_flags=REPO_FLAGS.get(repo, []),
                        memory_max_elements=1,
                        reuse_existing=reuse,
                    )
                else:
                    out_dir = args.out / "runs" / "set_ab" / "v1.2-full" / repo
                    per_repo[repo] = _parse_run_metrics(out_dir)
            agg = aggregate_repos(per_repo)
            set_b_results[cfg_name] = {"repositories": per_repo, "aggregate": agg}
            row = {"config": cfg_name}
            for repo in SET_B_REPOS:
                row[f"{repo}_proved"] = per_repo[repo]["functions_proved"]
            row.update({
                "total_proved": agg["functions_proved"],
                "total_functions": agg["functions_total"],
                "coverage_pct": round(agg["function_proof_coverage"] * 100, 1),
                "checks_proved": agg["checks_proved"],
                "checks_attempted": agg["checks_attempted"],
                "check_proof_rate_pct": round(agg["check_proof_rate"] * 100, 1),
                "compositional_proofs": agg["compositional"]["functions_proved_compositionally"],
                "heap_or_vec_proofs": agg["pointer_memory"]["heap_or_vec_proofs"],
                "solver_seconds": agg["solver_seconds"],
                "total_seconds": agg["total_seconds"],
            })
            set_b_csv_rows.append(row)
        summary["set_b"] = {"denominator": 188, "repos": SET_B_REPOS, "configs": set_b_results}
        write_comparison_csv(args.out / "set_b_comparison.csv", set_b_csv_rows)
        summary_path.write_text(json.dumps(summary, indent=2) + "\n")

    # Write combined UNKNOWN breakdown artifact
    unk_breakdown = {}
    for s_key in ("set_c", "set_a", "set_b"):
        if s_key in summary:
            unk_breakdown[s_key] = {
                cfg: data["aggregate"]["unknown_causes"]
                for cfg, data in summary[s_key]["configs"].items()
            }
    (args.out / "unknown_breakdown.json").write_text(json.dumps(unk_breakdown, indent=2) + "\n")
    print(f"\nSaved evaluation summary to {summary_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
