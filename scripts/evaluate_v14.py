#!/usr/bin/env python3
"""Controlled quantitative evaluation harness for C-to-Rust Verifier v1.4.

Compares four frozen/release codebases under identical frozen benchmarks:
  1. v1.0  (outputs/C2Rust-Verifier-v1-Submission/source)
  2. v1.2  (work/v12-development, --compositional --advanced-memory)
  3. v1.3  (work/v13-development, --compositional --advanced-memory)
  4. v1.4  (work/v14-development, --compositional --advanced-memory --pbt-prefilter --unbounded-induction --export-verus)

Strictly separates real-repository benchmarks from synthetic benchmarks:
  - Set A (Real 3-Repo):   Frozen chtrie, kd3, lib2bit (52 C functions)
  - Set B (Real 9-Repo):   Frozen 9-repository corpus (188 C functions)
  - Set C (Synth v1.2):    Frozen benchmarks/v12-suite (23 C functions)
  - Set D (Synth v1.3):    Frozen benchmarks/v13-suite (27 C functions)
  - Set E (Cross-Paper):   New benchmarks/v14-suite (26 C functions: RustAssure + VERT)

Also runs an explicit Tier-1 PBT ablation (v1.4 with --no-pbt-prefilter vs --pbt-prefilter)
on Set E to quantify solver speedup without changing a single proof verdict.
"""
from __future__ import annotations

import argparse
from collections import Counter
import csv
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time


V14_ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = V14_ROOT.parents[1]
V10_ROOT = PROJECT_ROOT / "outputs" / "C2Rust-Verifier-v1-Submission" / "source"
V12_ROOT = PROJECT_ROOT / "work" / "v12-development"
V13_ROOT = PROJECT_ROOT / "work" / "v13-development"
V13_RUNS = PROJECT_ROOT / "outputs" / "v13" / "runs"
FROZEN_DEV = PROJECT_ROOT / "outputs" / "v11" / "frozen-development"
V12_SUITE = V14_ROOT / "benchmarks" / "v12-suite"
V13_SUITE = V14_ROOT / "benchmarks" / "v13-suite"
V14_SUITE = V14_ROOT / "benchmarks" / "v14-suite"
DEFAULT_OUT = PROJECT_ROOT / "outputs" / "v14"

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
    "v1.0": {"codebase": V10_ROOT, "flags": []},
    "v1.2": {"codebase": V12_ROOT, "flags": ["--compositional", "--advanced-memory"]},
    "v1.3": {"codebase": V13_ROOT, "flags": ["--compositional", "--advanced-memory"]},
    "v1.4": {
        "codebase": V14_ROOT,
        "flags": ["--compositional", "--advanced-memory", "--pbt-prefilter", "--unbounded-induction", "--export-verus"],
    },
    "v1.4_nopbt": {
        "codebase": V14_ROOT,
        "flags": ["--compositional", "--advanced-memory", "--no-pbt-prefilter", "--unbounded-induction", "--export-verus"],
    },
}


def _tool_version(cmd: list[str]) -> str:
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=15)
        out = (p.stdout or p.stderr).strip()
        return out.splitlines()[0] if out else "unknown"
    except Exception:
        return "unavailable"


def _environment_info(solver_python: str) -> dict:
    return {
        "platform": platform.platform(),
        "machine": platform.machine(),
        "python": platform.python_version(),
        "solver_python": solver_python,
        "cvc5": _tool_version([solver_python, "-c", "import cvc5; print(cvc5.__version__)"]),
        "clang": _tool_version(["clang", "--version"]),
        "rustc": _tool_version(["rustc", "--version"]),
        "cargo": _tool_version(["cargo", "--version"]),
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
    }


def _run_pipeline(
    codebase: Path,
    extra_flags: list[str],
    project: str,
    c_root: Path,
    rust_root: Path,
    out_dir: Path,
    solver_python: str,
    c_flags: list[str] | None = None,
    memory_max_elements: int = 1,
    buffer_max_length: int | None = None,
    resume: bool = False,
) -> tuple[int, float]:
    if resume and (out_dir / "summary.json").is_file() and (out_dir / "results.json").is_file():
        summ = json.loads((out_dir / "summary.json").read_text())
        return 0, float(summ.get("seconds") or 0.0)
    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.parent.mkdir(parents=True, exist_ok=True)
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
        "--timeout",
        "60",
        "--loop-bound",
        "16",
        "--memory-max-elements",
        str(memory_max_elements),
        "--max-functions",
        "80",
        "--max-checks",
        "400",
        *extra_flags,
    ]
    if buffer_max_length is not None:
        argv.extend(["--buffer-max-length", str(buffer_max_length)])
    for cf in c_flags or []:
        argv.append(f"--c-flag={cf}")
    env = dict(os.environ)
    env["AUTOMATCH_SOLVER_PYTHON"] = solver_python
    t0 = time.monotonic()
    proc = subprocess.run(
        argv,
        cwd=str(codebase),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        timeout=1800,
    )
    elapsed = round(time.monotonic() - t0, 3)
    log_path = out_dir.parent / f"{project}.run.log"
    log_path.write_text(proc.stdout)
    return proc.returncode, elapsed


def _parse_run(out_dir: Path, expected: dict[str, str] | None = None) -> dict:
    summ = json.loads((out_dir / "summary.json").read_text())
    results = json.loads((out_dir / "results.json").read_text())

    fn_total = len(results)
    fn_proved = sum(1 for r in results if r.get("status") == "PROVED_SCOPED_CANDIDATE")
    fn_diff = sum(1 for r in results if r.get("status") == "CANDIDATE_DIFFERENCES")
    fn_unk = sum(1 for r in results if r.get("status") == "UNKNOWN")
    fn_statuses = {r["c_name"]: r.get("status", "UNKNOWN") for r in results}

    checks_attempted = int(summ.get("checks_attempted", 0))
    checks_proved = int(summ.get("verified_candidate_attempts", 0))
    solver_seconds = 0.0
    compositional_proofs = 0
    memory_related_proofs = 0
    heap_graph_proofs = 0
    string_slice_proofs = 0
    unbounded_induction_proofs = 0
    pbt_prefilter_hits = 0
    verus_obligations_exported = 0
    smt_template_reuses = 0
    safety_violations_caught = Counter()
    unknown_causes = Counter()
    integrity_ok = bool(summ.get("source_integrity", False))
    unvalidated_proofs = 0

    for row in results:
        row_proved = row.get("status") == "PROVED_SCOPED_CANDIDATE"
        row_is_comp = False
        row_is_mem = False
        row_is_hg = False
        row_is_str = False
        row_is_unb = False
        for att in row.get("attempts", []):
            v = att.get("verification") or {}
            st = v.get("status", "UNKNOWN")
            s_sec = float((v.get("solver") or {}).get("seconds") or 0.0)
            att_dir = out_dir / att["artifact_directory"] if att.get("artifact_directory") else None
            if s_sec == 0.0 and att_dir and att_dir.is_dir():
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
            solver_seconds += s_sec

            for ru in (v.get("solver") or {}).get("summary_reuses") or []:
                if ru.get("reuse_mode") == "smt_memory_template":
                    smt_template_reuses += 1
            for er in v.get("extent_results") or []:
                for ru in er.get("summary_reuses") or []:
                    if ru.get("reuse_mode") == "smt_memory_template":
                        smt_template_reuses += 1

            if st == "DIFFERENT" and (v.get("counterexample") or {}).get("discovery_tier") == "native_pbt_prefilter":
                pbt_prefilter_hits += 1
            if v.get("verus_obligation"):
                verus_obligations_exported += 1

            if st == "PROVED_SCOPED":
                if not (v.get("native_validation", {}).get("all_agree") and v.get("query_replay", {}).get("matches")):
                    unvalidated_proofs += 1
                comp = att.get("compositional") or {}
                if int(comp.get("composition_depth", 0)) > 0:
                    row_is_comp = True
                if (v.get("unbounded_induction") or {}).get("verified"):
                    row_is_unb = True
                am = att.get("argument_mapping")
                if isinstance(am, dict):
                    kind = am.get("kind", "")
                    if kind == "bounded_heap_graph":
                        row_is_hg = True
                        row_is_mem = True
                    elif kind == "bounded_c_string_slice":
                        row_is_str = True
                        row_is_mem = True
                    elif kind in {"bounded_memory", "logical_state", "record_return", "flat_record", "bounded_buffer"}:
                        row_is_mem = True
            elif st == "UNKNOWN":
                diag = v.get("diagnosis") or {}
                if diag.get("category") in {"memory_safety_violation", "callee_precondition_violation"}:
                    safety_violations_caught[diag.get("detail") or diag["category"]] += 1

        if row_proved:
            if row_is_comp:
                compositional_proofs += 1
            if row_is_mem:
                memory_related_proofs += 1
            if row_is_hg:
                heap_graph_proofs += 1
            if row_is_str:
                string_slice_proofs += 1
            if row_is_unb:
                unbounded_induction_proofs += 1
        elif row.get("status") == "UNKNOWN":
            cats = []
            for att in row.get("attempts", []):
                d = (att.get("verification") or {}).get("diagnosis") or {}
                if d.get("category"):
                    cats.append(d["category"])
            if cats:
                unknown_causes[cats[0]] += 1
            elif row.get("rejected_relations"):
                unknown_causes["incompatible_candidate_relation"] += 1
            elif row.get("relation_generation_diagnostics"):
                unknown_causes["relation_generation_unresolved"] += 1
            else:
                unknown_causes["no_supported_relation"] += 1

    false_proofs = unvalidated_proofs
    gt_matches = None
    gt_details = None
    if expected:
        gt_matches = 0
        gt_details = {}
        for fn_name, exp_st in expected.items():
            actual = fn_statuses.get(fn_name, "MISSING")
            ok = actual == exp_st
            if ok:
                gt_matches += 1
            if exp_st != "PROVED_SCOPED_CANDIDATE" and actual == "PROVED_SCOPED_CANDIDATE":
                false_proofs += 1
            gt_details[fn_name] = {"expected": exp_st, "actual": actual, "match": ok}

    return {
        "functions_total": fn_total,
        "functions_proved": fn_proved,
        "functions_different": fn_diff,
        "functions_unknown": fn_unk,
        "coverage_pct": round(100.0 * fn_proved / fn_total, 2) if fn_total else 0.0,
        "unknown_rate_pct": round(100.0 * fn_unk / fn_total, 2) if fn_total else 0.0,
        "checks_attempted": checks_attempted,
        "checks_proved": checks_proved,
        "check_proof_rate_pct": round(100.0 * checks_proved / checks_attempted, 2) if checks_attempted else 0.0,
        "compositional_proofs": compositional_proofs,
        "memory_related_proofs": memory_related_proofs,
        "heap_graph_proofs": heap_graph_proofs,
        "string_slice_proofs": string_slice_proofs,
        "unbounded_induction_proofs": unbounded_induction_proofs,
        "pbt_prefilter_hits": pbt_prefilter_hits,
        "verus_obligations_exported": verus_obligations_exported,
        "smt_template_reuses": smt_template_reuses,
        "false_proofs": false_proofs,
        "source_integrity": integrity_ok,
        "solver_seconds": round(solver_seconds, 4),
        "total_seconds": round(float(summ.get("seconds") or 0.0), 3),
        "safety_violations_caught": dict(safety_violations_caught),
        "unknown_causes": dict(unknown_causes),
        "ground_truth_matches": gt_matches,
        "ground_truth_total": len(expected) if expected else None,
        "ground_truth_details": gt_details,
        "proved_functions": sorted([k for k, v in fn_statuses.items() if v == "PROVED_SCOPED_CANDIDATE"]),
        "function_statuses": fn_statuses,
    }


def _aggregate(per_project: dict[str, dict]) -> dict:
    tot_fn = sum(m["functions_total"] for m in per_project.values())
    tot_pr = sum(m["functions_proved"] for m in per_project.values())
    tot_df = sum(m["functions_different"] for m in per_project.values())
    tot_uk = sum(m["functions_unknown"] for m in per_project.values())
    tot_ca = sum(m["checks_attempted"] for m in per_project.values())
    tot_cp = sum(m["checks_proved"] for m in per_project.values())
    tot_comp = sum(m["compositional_proofs"] for m in per_project.values())
    tot_mem = sum(m["memory_related_proofs"] for m in per_project.values())
    tot_hg = sum(m["heap_graph_proofs"] for m in per_project.values())
    tot_str = sum(m["string_slice_proofs"] for m in per_project.values())
    tot_unb = sum(m["unbounded_induction_proofs"] for m in per_project.values())
    tot_pbt = sum(m["pbt_prefilter_hits"] for m in per_project.values())
    tot_ver = sum(m["verus_obligations_exported"] for m in per_project.values())
    tot_tmpl = sum(m["smt_template_reuses"] for m in per_project.values())
    tot_fp = sum(m["false_proofs"] for m in per_project.values())
    tot_sol = round(sum(m["solver_seconds"] for m in per_project.values()), 4)
    tot_sec = round(sum(m["total_seconds"] for m in per_project.values()), 3)
    unk = Counter()
    sv = Counter()
    for m in per_project.values():
        unk.update(m["unknown_causes"])
        sv.update(m["safety_violations_caught"])
    gt_tot = sum(m["ground_truth_total"] or 0 for m in per_project.values())
    gt_ok = sum(m["ground_truth_matches"] or 0 for m in per_project.values())
    return {
        "functions_total": tot_fn,
        "functions_proved": tot_pr,
        "functions_different": tot_df,
        "functions_unknown": tot_uk,
        "coverage_pct": round(100.0 * tot_pr / tot_fn, 2) if tot_fn else 0.0,
        "unknown_rate_pct": round(100.0 * tot_uk / tot_fn, 2) if tot_fn else 0.0,
        "checks_attempted": tot_ca,
        "checks_proved": tot_cp,
        "check_proof_rate_pct": round(100.0 * tot_cp / tot_ca, 2) if tot_ca else 0.0,
        "compositional_proofs": tot_comp,
        "memory_related_proofs": tot_mem,
        "heap_graph_proofs": tot_hg,
        "string_slice_proofs": tot_str,
        "unbounded_induction_proofs": tot_unb,
        "pbt_prefilter_hits": tot_pbt,
        "verus_obligations_exported": tot_ver,
        "smt_template_reuses": tot_tmpl,
        "false_proofs": tot_fp,
        "solver_seconds": tot_sol,
        "total_seconds": tot_sec,
        "safety_violations_caught": dict(sv),
        "unknown_causes": dict(unk),
        "ground_truth_matches": gt_ok if gt_tot else None,
        "ground_truth_total": gt_tot if gt_tot else None,
    }


def _write_csv(path: Path, projects: list[str], rows: dict[str, dict]):
    fields = (
        ["config"]
        + [f"{p}_proved" for p in projects]
        + [
            "total_proved",
            "total_functions",
            "coverage_pct",
            "different",
            "unknown",
            "unknown_rate_pct",
            "false_proofs",
            "checks_proved",
            "checks_attempted",
            "check_proof_rate_pct",
            "compositional_proofs",
            "memory_related_proofs",
            "heap_graph_proofs",
            "string_slice_proofs",
            "unbounded_induction_proofs",
            "pbt_prefilter_hits",
            "verus_obligations_exported",
            "smt_template_reuses",
            "solver_seconds",
            "total_seconds",
        ]
    )
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        for cfg, data in rows.items():
            agg = data["aggregate"]
            rec = {
                "config": cfg,
                "total_proved": agg["functions_proved"],
                "total_functions": agg["functions_total"],
                "coverage_pct": agg["coverage_pct"],
                "different": agg["functions_different"],
                "unknown": agg["functions_unknown"],
                "unknown_rate_pct": agg["unknown_rate_pct"],
                "false_proofs": agg["false_proofs"],
                "checks_proved": agg["checks_proved"],
                "checks_attempted": agg["checks_attempted"],
                "check_proof_rate_pct": agg["check_proof_rate_pct"],
                "compositional_proofs": agg["compositional_proofs"],
                "memory_related_proofs": agg["memory_related_proofs"],
                "heap_graph_proofs": agg["heap_graph_proofs"],
                "string_slice_proofs": agg["string_slice_proofs"],
                "unbounded_induction_proofs": agg["unbounded_induction_proofs"],
                "pbt_prefilter_hits": agg["pbt_prefilter_hits"],
                "verus_obligations_exported": agg["verus_obligations_exported"],
                "smt_template_reuses": agg["smt_template_reuses"],
                "solver_seconds": agg["solver_seconds"],
                "total_seconds": agg["total_seconds"],
            }
            for p in projects:
                rec[f"{p}_proved"] = data["per_project"][p]["functions_proved"]
            w.writerow(rec)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--solver-python", default=sys.executable)
    ap.add_argument("--configs", nargs="+", default=["v1.0", "v1.2", "v1.3", "v1.4"], choices=list(CONFIGS.keys()))
    ap.add_argument("--sets", nargs="+", default=["set_e", "set_d", "set_c", "set_b"], choices=["set_a", "set_b", "set_c", "set_d", "set_e"])
    ap.add_argument("--reuse-frozen-v13-baselines", action="store_true", help="Reuse frozen outputs/v13/runs for v1.0/v1.2/v1.3 on identical Sets B/C/D while running v1.4 fresh everywhere and all configs fresh on Set E")
    ap.add_argument("--pbt-ablation", action="store_true", help="Also run v1.4_nopbt on Set E to quantify Tier-1 PBT solver speedup")
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args(argv)

    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    runs_dir = out / "runs"
    runs_dir.mkdir(parents=True, exist_ok=True)

    summary = {
        "schema_version": 1,
        "version": "1.4.0",
        "environment": _environment_info(args.solver_python),
        "sets": {},
    }
    unknown_breakdown = {}

    def run_set(
        set_name: str,
        projects: dict[str, dict],
        csv_name: str,
        cfg_list: list[str],
        memory_max_elements: int = 1,
        buffer_max_length: int | None = None,
    ):
        set_data = {}
        unknown_breakdown[set_name] = {}
        for cfg_name in cfg_list:
            cfg = CONFIGS[cfg_name]
            per_proj = {}
            for pname, pspec in projects.items():
                run_out = runs_dir / set_name / cfg_name / pname
                frozen_src = V13_RUNS / set_name / cfg_name / pname
                if (
                    args.reuse_frozen_v13_baselines
                    and set_name in {"set_b_real9", "set_c_synth_v12", "set_d_synth_v13"}
                    and cfg_name in {"v1.0", "v1.2", "v1.3"}
                    and (frozen_src / "summary.json").is_file()
                    and (frozen_src / "results.json").is_file()
                ):
                    print(f"[{set_name}] {cfg_name} -> {pname} (reusing frozen v1.3 baseline artifact)", flush=True)
                    metrics = _parse_run(frozen_src, expected=pspec.get("expected"))
                    metrics["returncode"] = 0
                    metrics["wall_seconds"] = metrics["total_seconds"]
                    metrics["artifact_source"] = str(frozen_src)
                else:
                    print(f"[{set_name}] {cfg_name} -> {pname} ...", flush=True)
                    rc, wall = _run_pipeline(
                        cfg["codebase"],
                        cfg["flags"],
                        pname,
                        pspec["c_root"],
                        pspec["rust_root"],
                        run_out,
                        args.solver_python,
                        c_flags=pspec.get("c_flags"),
                        memory_max_elements=memory_max_elements,
                        buffer_max_length=buffer_max_length,
                        resume=args.resume,
                    )
                    metrics = _parse_run(run_out, expected=pspec.get("expected"))
                    metrics["returncode"] = rc
                    metrics["wall_seconds"] = wall
                    metrics["artifact_source"] = str(run_out)
                per_proj[pname] = metrics
                print(
                    f"  done proved={metrics['functions_proved']}/{metrics['functions_total']} "
                    f"diff={metrics['functions_different']} unk={metrics['functions_unknown']} "
                    f"str={metrics['string_slice_proofs']} unb={metrics['unbounded_induction_proofs']} "
                    f"pbt={metrics['pbt_prefilter_hits']} fp={metrics['false_proofs']} solver={metrics['solver_seconds']}s",
                    flush=True,
                )
            agg = _aggregate(per_proj)
            set_data[cfg_name] = {"per_project": per_proj, "aggregate": agg}
            unknown_breakdown[set_name][cfg_name] = agg["unknown_causes"]
        summary["sets"][set_name] = set_data
        _write_csv(out / csv_name, list(projects.keys()), set_data)

    # Set E: Cross-paper RustAssure + VERT benchmark suite (26 functions)
    if "set_e" in args.sets:
        m_e = json.loads((V14_SUITE / "manifest.json").read_text())
        projs_e = {}
        for spec in m_e["projects"]:
            projs_e[spec["name"]] = {
                "c_root": V14_SUITE / spec["c_root"],
                "rust_root": V14_SUITE / spec["rust_root"],
                "expected": {fn: meta["expected"] for fn, meta in spec["ground_truth"].items()},
            }
        e_cfgs = list(args.configs) + (["v1.4_nopbt"] if args.pbt_ablation and "v1.4_nopbt" not in args.configs else [])
        run_set("set_e_crosspaper_v14", projs_e, "set_e_crosspaper_v14_comparison.csv", e_cfgs, memory_max_elements=3, buffer_max_length=3)

    # Set D: Frozen synthetic v1.3 suite (27 functions)
    if "set_d" in args.sets:
        m_d = json.loads((V13_SUITE / "manifest.json").read_text())
        projs_d = {
            name: {
                "c_root": V13_SUITE / spec["c_root"],
                "rust_root": V13_SUITE / spec["rust_root"],
                "expected": spec["expected"],
            }
            for name, spec in m_d["projects"].items()
        }
        run_set("set_d_synth_v13", projs_d, "set_d_synth_v13_comparison.csv", args.configs, memory_max_elements=1)

    # Set C: Frozen synthetic v1.2 suite (23 functions)
    if "set_c" in args.sets:
        m_c = json.loads((V12_SUITE / "manifest.json").read_text())
        projs_c = {
            name: {
                "c_root": V12_SUITE / spec["c_root"],
                "rust_root": V12_SUITE / spec["rust_root"],
                "expected": spec["expected"],
            }
            for name, spec in m_c["projects"].items()
        }
        run_set("set_c_synth_v12", projs_c, "set_c_synth_v12_comparison.csv", args.configs, memory_max_elements=1)

    # Set B (and derived Set A): Frozen real repositories (9 repos, 188 C functions; Set A = 3 repos, 52 C functions)
    if "set_b" in args.sets or "set_a" in args.sets:
        repos_to_run = SET_B_REPOS if "set_b" in args.sets else SET_A_REPOS
        projs_real = {
            name: {
                "c_root": FROZEN_DEV / name / "c",
                "rust_root": FROZEN_DEV / name / "rust",
                "c_flags": REPO_FLAGS.get(name, []),
            }
            for name in repos_to_run
        }
        run_set(
            "set_b_real9" if "set_b" in args.sets else "set_a_real3",
            projs_real,
            "set_b_real9_comparison.csv" if "set_b" in args.sets else "set_a_real3_comparison.csv",
            args.configs,
            memory_max_elements=1,
        )
        if "set_b" in args.sets:
            set_a_data = {}
            unknown_breakdown["set_a_real3"] = {}
            for cfg_name in args.configs:
                per_a = {r: summary["sets"]["set_b_real9"][cfg_name]["per_project"][r] for r in SET_A_REPOS}
                agg_a = _aggregate(per_a)
                set_a_data[cfg_name] = {"per_project": per_a, "aggregate": agg_a}
                unknown_breakdown["set_a_real3"][cfg_name] = agg_a["unknown_causes"]
            summary["sets"]["set_a_real3"] = set_a_data
            _write_csv(out / "set_a_real3_comparison.csv", SET_A_REPOS, set_a_data)

    (out / "unknown_breakdown_v14.json").write_text(json.dumps(unknown_breakdown, indent=2) + "\n")
    (out / "evaluation_summary_v14.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Saved v1.4 evaluation results to {out}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
