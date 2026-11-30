#!/usr/bin/env python3
"""Controlled Set F Real-World Differential Fuzzing & Fuzz-Guided Repair Benchmark (v1.5).

Evaluates 7 frozen real-world C-to-Rust repositories (including OSS-Fuzz & FuzzBench
flagships `bzip2` and `xxhash`, plus real heap/spatial/I/O crates `quadtree`, `kd3`,
`rect_pack_h`, `chtrie`, `lib2bit`) using:
  1. Original C implementation (ASan/UBSan + SanitizerCoverage) as behavioral oracle.
  2. Exact `llvm-cov` C line & branch coverage filtered strictly to target repo C sources
     (requiring >= 80% line coverage across all Set F repositories).
  3. Fixed, SHA-256 deduplicated, immutable held-out fuzz corpora.
  4. Autonomous fuzz-guided repair on failing translations (isolated sandbox copies;
     original frozen sources remain byte-for-byte unchanged).
  5. Controlled injected-defect detection & repair validation on the 3 passing repos
     (reported strictly separately from unmodified real-repo metrics).
"""
from __future__ import annotations

import argparse
import csv
import json
import shutil
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from automatch.diff_fuzz import evaluate_differential_fuzz, generate_heldout_corpus
from automatch.fuzz_repair import fuzz_guided_repair


def _run_injected_defect_trials(
    manifest: dict,
    frozen_root: Path,
    harness_root: Path,
    corpora_dir: Path,
    out_dir: Path,
    shared_targets: Path,
    cov_by_repo: dict[str, dict],
) -> list[dict]:
    """Inject 1 realistic localized semantic defect into isolated copies of passing repos.

    Measures real-repo differential fuzz defect detection rate, time-to-detect, and
    autonomous repair recovery (strictly separate from unmodified Set F metrics).
    """
    injections = [
        {
            "repo": "xxhash",
            "defect_id": "inj_xxhash_seed_mix",
            "file": "src/xxh32.rs",
            "before": "acc = acc.wrapping_add(input.wrapping_mul(XXH_PRIME32_2));",
            "after": "acc = acc.wrapping_sub(input.wrapping_mul(XXH_PRIME32_2));",
            "description": "Injected sign flip (+ -> -) in XXH32_round accumulator update.",
        },
        {
            "repo": "quadtree",
            "defect_id": "inj_quadtree_length_inc",
            "file": "src/quadtree.rs",
            "before": "                self.length += 1;",
            "after": "                self.length += 2;",
            "description": "Injected off-by-one (+1 -> +2) in Quadtree::insert length counter.",
        },
        {
            "repo": "bzip2",
            "defect_id": "inj_bzip2_crc_xor",
            "file": "src/bzlib_private.rs",
            "before": "    *crc = crc.wrapping_shl(8) ^ crate::tables::BZ2_crc32Table[idx];",
            "after": "    *crc = crc.wrapping_shl(8) ^ crate::tables::BZ2_crc32Table[idx ^ 1];",
            "description": "Injected CRC32 table lookup index perturbation in bzip2 block checksum.",
        },
    ]

    results = []
    inj_root = out_dir / "injected_defect_trials"
    inj_root.mkdir(parents=True, exist_ok=True)
    repo_map = {r["name"]: r for r in manifest["repos"]}

    for inj in injections:
        name = inj["repo"]
        if name not in repo_map:
            continue
        rmeta = repo_map[name]
        hdir = harness_root / rmeta["harness_dir"]
        hspec = json.loads((hdir / "harness.json").read_text(encoding="utf-8"))
        c_root = frozen_root / rmeta["c_rel"]
        orig_rust = frozen_root / rmeta["rust_rel"]
        corpus = corpora_dir / name / "heldout_corpus"

        trial_dir = inj_root / inj["defect_id"]
        if trial_dir.exists():
            shutil.rmtree(trial_dir)
        mut_rust = trial_dir / "mutated_rust"
        shutil.copytree(orig_rust, mut_rust, ignore=shutil.ignore_patterns("target", ".git", "__pycache__"))

        target_file = mut_rust / inj["file"]
        src = target_file.read_text(encoding="utf-8")
        if src.count(inj["before"]) != 1:
            results.append({
                "defect_id": inj["defect_id"],
                "repo": name,
                "injected": False,
                "reason": f"injection anchor count={src.count(inj['before'])}",
            })
            continue
        target_file.write_text(src.replace(inj["before"], inj["after"], 1), encoding="utf-8")

        ev = evaluate_differential_fuzz(
            hspec, c_root, mut_rust, hdir, corpus,
            trial_dir / "detect_eval",
            shared_target_dir=shared_targets / f"inj_{name}",
            coverage_info=cov_by_repo.get(name),
        )
        detected = ev.get("status") in {"DIFFERENTIAL_FUZZ_MISMATCH", "DIFFERENTIAL_FUZZ_MEMORY_VIOLATION"}
        results.append({
            "defect_id": inj["defect_id"],
            "repo": name,
            "file": inj["file"],
            "description": inj["description"],
            "injected": True,
            "detected": detected,
            "status": ev.get("status"),
            "passed_tests": ev.get("passed_tests", 0),
            "valid_tests": ev.get("valid_tests", 0),
            "semantic_mismatches": ev.get("semantic_mismatches", 0),
            "rust_memory_or_panic_violations": ev.get("rust_memory_or_panic_violations", 0),
            "detect_eval_seconds": ev.get("eval_seconds", 0.0),
        })
    return results


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--frozen-root",
        type=Path,
        default=ROOT.parents[1] / "outputs" / "v11" / "frozen-development",
    )
    ap.add_argument(
        "--harness-root",
        type=Path,
        default=ROOT / "benchmarks" / "v15-fuzz-repos",
    )
    ap.add_argument(
        "--out",
        type=Path,
        default=ROOT.parents[1] / "outputs" / "v15",
    )
    ap.add_argument("--skip-repair", action="store_true")
    args = ap.parse_args()

    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    corpora_dir = out / "set_f_corpora"
    eval_root = out / "set_f_eval"
    repair_root = out / "set_f_repair"
    shared_targets = out / "_shared_fuzz_targets"

    manifest = json.loads((args.harness_root / "manifest.json").read_text(encoding="utf-8"))
    t_all0 = time.monotonic()

    repo_rows: list[dict] = []
    cov_by_repo: dict[str, dict] = {}
    repair_rows: list[dict] = []

    for rmeta in manifest["repos"]:
        name = rmeta["name"]
        hdir = args.harness_root / rmeta["harness_dir"]
        hspec = json.loads((hdir / "harness.json").read_text(encoding="utf-8"))
        c_root = args.frozen_root / rmeta["c_rel"]
        rust_root = args.frozen_root / rmeta["rust_rel"]

        print(f"[Set F] {name}: generating frozen held-out corpus + llvm-cov...", flush=True)
        gen = generate_heldout_corpus(
            hspec,
            c_root,
            hdir,
            corpora_dir / name,
            iters=int(hspec.get("fuzz_iters", 4000)),
            max_len=int(hspec.get("max_len", 512)),
            max_corpus=int(hspec.get("max_corpus", 400)),
        )
        cov = gen["coverage"]
        cov_by_repo[name] = cov

        print(
            f"[Set F] {name}: corpus={gen['deduplicated_tests']} tests, "
            f"line_cov={cov['line_coverage_pct']}%, branch_cov={cov['branch_coverage_pct']}% -> evaluating C vs Rust...",
            flush=True,
        )
        ev = evaluate_differential_fuzz(
            hspec,
            c_root,
            rust_root,
            hdir,
            Path(gen["frozen_corpus_dir"]),
            eval_root / name,
            shared_target_dir=shared_targets / name,
            coverage_info=cov,
        )

        row = {
            "repo": name,
            "source_benchmark": rmeta["source_benchmark"],
            "category": hspec.get("category", ""),
            "corpus_sha256": gen["corpus_sha256"],
            "deduplicated_tests": gen["deduplicated_tests"],
            "duplicates_removed": gen["duplicates_removed"],
            "c_lines_covered": cov["lines_covered"],
            "c_lines_total": cov["lines_total"],
            "c_line_coverage_pct": cov["line_coverage_pct"],
            "c_branches_covered": cov["branches_covered"],
            "c_branches_total": cov["branches_total"],
            "c_branch_coverage_pct": cov["branch_coverage_pct"],
            "meets_80pct_line_coverage": cov["meets_80pct_line_coverage"],
            "status": ev["status"],
            "formally_proved": ev["formally_proved"],
            "valid_tests": ev["valid_tests"],
            "passed_tests": ev["passed_tests"],
            "pass_rate_pct": ev["pass_rate_pct"],
            "semantic_mismatches": ev["semantic_mismatches"],
            "rust_memory_or_panic_violations": ev["rust_memory_or_panic_violations"],
            "c_oracle_ub_skips": ev["c_oracle_ub_skips"],
            "gen_seconds": gen["seconds"],
            "build_seconds": ev["build_seconds"],
            "eval_seconds": ev["eval_seconds"],
            "tests_per_sec": ev["tests_per_sec"],
            "total_eval_seconds": ev["total_seconds"],
            "per_file_coverage": cov.get("per_file", []),
            "sample_failures": ev.get("failures", [])[:3],
        }
        repo_rows.append(row)
        print(
            f"[Set F] {name}: status={ev['status']} passed={ev['passed_tests']}/{ev['valid_tests']} "
            f"({ev['pass_rate_pct']}%) mismatches={ev['semantic_mismatches']} mem={ev['rust_memory_or_panic_violations']} "
            f"eval={ev['eval_seconds']}s",
            flush=True,
        )

        if not args.skip_repair and ev["status"] != "DIFFERENTIAL_FUZZ_PASS_UNPROVED":
            print(f"[Set F] {name}: running offline fuzz-guided repair on isolated copy...", flush=True)
            rep = fuzz_guided_repair(
                harness_spec=hspec,
                c_root=c_root,
                rust_root=rust_root,
                harness_dir=hdir,
                frozen_corpus_dir=Path(gen["frozen_corpus_dir"]),
                out_dir=repair_root / name,
                coverage_info=cov,
                shared_target_dir=shared_targets / name,
                max_patches=6,
            )
            repair_rows.append({
                "repo": name,
                "status": rep["status"],
                "formally_proved": rep["formally_proved"],
                "baseline_passed": rep["baseline_fuzz"]["passed_tests"],
                "valid_tests": rep["baseline_fuzz"]["valid_tests"],
                "baseline_pass_rate_pct": rep["baseline_fuzz"]["pass_rate_pct"],
                "repaired_passed": rep.get("repaired_fuzz", rep["baseline_fuzz"])["passed_tests"],
                "repaired_pass_rate_pct": rep.get("repaired_fuzz", rep["baseline_fuzz"])["pass_rate_pct"],
                "delta_passed_tests": rep.get("delta_passed_tests", 0),
                "delta_pass_rate_pct": rep.get("delta_pass_rate_pct", 0.0),
                "cargo_tests_baseline": rep["baseline_cargo_test"]["passed"],
                "cargo_tests_repaired": (rep["accepted_patch"]["cargo_test"]["passed"] if rep.get("accepted_patch") and rep["accepted_patch"].get("cargo_test") else rep["baseline_cargo_test"]["passed"]),
                "accepted_patch_kind": rep["accepted_patch"]["kind"] if rep.get("accepted_patch") else None,
                "accepted_patch_file": rep["accepted_patch"]["file"] if rep.get("accepted_patch") else None,
                "attempts": len(rep.get("attempts", [])),
                "original_sources_unchanged": rep["original_sources_unchanged"],
                "seconds": rep["seconds"],
            })
            print(
                f"[Set F Repair] {name}: {rep['status']} "
                f"{rep['baseline_fuzz']['passed_tests']} -> {rep.get('repaired_fuzz', rep['baseline_fuzz'])['passed_tests']}/{rep['baseline_fuzz']['valid_tests']} "
                f"(+{rep.get('delta_passed_tests', 0)} tests, orig_unchanged={rep['original_sources_unchanged']})",
                flush=True,
            )

    print("[Set F] Running controlled injected-defect validation trials on passing repos...", flush=True)
    inj_rows = _run_injected_defect_trials(
        manifest, args.frozen_root, args.harness_root, corpora_dir, out, shared_targets, cov_by_repo
    )

    # Aggregate totals
    tot_valid = sum(r["valid_tests"] for r in repo_rows)
    tot_passed = sum(r["passed_tests"] for r in repo_rows)
    tot_mismatches = sum(r["semantic_mismatches"] for r in repo_rows)
    tot_mem = sum(r["rust_memory_or_panic_violations"] for r in repo_rows)
    tot_lines_cov = sum(r["c_lines_covered"] for r in repo_rows)
    tot_lines_all = sum(r["c_lines_total"] for r in repo_rows)
    tot_br_cov = sum(r["c_branches_covered"] for r in repo_rows)
    tot_br_all = sum(r["c_branches_total"] for r in repo_rows)
    all_meet_80 = all(r["meets_80pct_line_coverage"] for r in repo_rows)

    summary = {
        "schema_version": 1,
        "benchmark_set": "Set F (v1.5 Real-World Differential Fuzzing Benchmark)",
        "repos_evaluated": len(repo_rows),
        "repos_meeting_80pct_line_coverage": sum(1 for r in repo_rows if r["meets_80pct_line_coverage"]),
        "all_repos_meet_80pct_line_coverage": all_meet_80,
        "aggregate_c_line_coverage_pct": round(100.0 * tot_lines_cov / tot_lines_all, 2) if tot_lines_all else 0.0,
        "aggregate_c_branch_coverage_pct": round(100.0 * tot_br_cov / tot_br_all, 2) if tot_br_all else 0.0,
        "mean_c_line_coverage_pct": round(sum(r["c_line_coverage_pct"] for r in repo_rows) / len(repo_rows), 2) if repo_rows else 0.0,
        "mean_c_branch_coverage_pct": round(sum(r["c_branch_coverage_pct"] for r in repo_rows) / len(repo_rows), 2) if repo_rows else 0.0,
        "total_c_lines_covered": tot_lines_cov,
        "total_c_lines": tot_lines_all,
        "total_c_branches_covered": tot_br_cov,
        "total_c_branches": tot_br_all,
        "total_heldout_tests": tot_valid,
        "total_passed_tests_baseline": tot_passed,
        "baseline_aggregate_pass_rate_pct": round(100.0 * tot_passed / tot_valid, 2) if tot_valid else 0.0,
        "total_semantic_mismatches_baseline": tot_mismatches,
        "total_rust_memory_or_panic_violations": tot_mem,
        "repos_100pct_pass_unproved": sum(1 for r in repo_rows if r["status"] == "DIFFERENTIAL_FUZZ_PASS_UNPROVED"),
        "repos_with_real_mismatches_detected": sum(1 for r in repo_rows if r["semantic_mismatches"] > 0),
        "repos_formally_proved_by_fuzzing_alone": 0,
        "soundness_invariant_enforced": all(r["formally_proved"] is False for r in repo_rows),
        "repair_summary": {
            "repos_attempted": len(repair_rows),
            "repos_improved": sum(1 for r in repair_rows if r["delta_passed_tests"] > 0),
            "total_tests_recovered": sum(r["delta_passed_tests"] for r in repair_rows),
            "post_repair_total_passed": tot_passed + sum(r["delta_passed_tests"] for r in repair_rows),
            "post_repair_aggregate_pass_rate_pct": round(
                100.0 * (tot_passed + sum(r["delta_passed_tests"] for r in repair_rows)) / tot_valid, 2
            ) if tot_valid else 0.0,
            "all_original_sources_unchanged": all(r["original_sources_unchanged"] for r in repair_rows),
        },
        "injected_defect_trials_summary": {
            "injected_count": sum(1 for x in inj_rows if x.get("injected")),
            "detected_count": sum(1 for x in inj_rows if x.get("detected")),
            "detection_rate_pct": round(
                100.0 * sum(1 for x in inj_rows if x.get("detected")) / max(1, sum(1 for x in inj_rows if x.get("injected"))),
                2,
            ),
        },
        "total_wall_seconds": round(time.monotonic() - t_all0, 2),
        "repos": repo_rows,
        "repairs": repair_rows,
        "injected_defect_trials": inj_rows,
    }

    (out / "diff_fuzz_benchmark_v15.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    csv_fields = [
        "repo", "category", "deduplicated_tests", "c_lines_covered", "c_lines_total",
        "c_line_coverage_pct", "c_branches_covered", "c_branches_total", "c_branch_coverage_pct",
        "meets_80pct_line_coverage", "status", "formally_proved", "valid_tests", "passed_tests",
        "pass_rate_pct", "semantic_mismatches", "rust_memory_or_panic_violations",
        "c_oracle_ub_skips", "gen_seconds", "eval_seconds", "tests_per_sec",
    ]
    with (out / "set_f_real_diff_fuzz_v15.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=csv_fields)
        w.writeheader()
        for r in repo_rows:
            w.writerow({k: r[k] for k in csv_fields})

    print(f"\n[Set F COMPLETE] Saved {out / 'diff_fuzz_benchmark_v15.json'} in {summary['total_wall_seconds']}s")
    print(json.dumps({k: v for k, v in summary.items() if k not in {"repos", "repairs", "injected_defect_trials"}}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
