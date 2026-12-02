#!/usr/bin/env python3
"""Real-world fuzzing-driven C-to-Rust verification & decomposed repair benchmark.

Evaluates 5 real-world, high-coverage (>= 87% exact llvm-cov C line coverage),
unsolved C-to-Rust repositories (`csyncmers`, `libvcd`, `kd3`, `rect_pack_h`,
`lib2bit`) across four strictly controlled conditions on an INDEPENDENT,
SHA-256-disjoint held-out fuzz evaluation corpus (`overlap_count == 0` with the
repair-validation corpus):

  1. Unmodified Baseline (original transpiled Rust crate)
  2. Offline Verifier (deterministic fuzz-guided repair, no LLM)
  3. Direct LLM Repair (DeepSeek-Flash without differential fuzzing / SBFL / verifier)
  4. Verifier-Assisted Localized & Decomposed Repair (Rust Ochiai SBFL +
     differential trace clustering + multi-round function-level DeepSeek-Flash repair)

CREDENTIALS POLICY:
  API credentials are read exclusively from environment variables
  (`DEEPSEEK_API_KEY`, `DEEPSEEK_BASE_URL`, `DEEPSEEK_MODEL`) and are never
  hardcoded or written to output artifacts.

SOUNDNESS POLICY:
  Fuzz-validated repairs never claim formal proof (`formally_proved: false`).
  Original frozen C and Rust sources are verified byte-identical after every run.
"""
from __future__ import annotations

import argparse
import csv
import json
import os
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from automatch.diff_fuzz import evaluate_differential_fuzz, generate_disjoint_fuzz_splits
from automatch.fuzz_repair import (
    _copy_rust_sandbox,
    _run_cargo_tests,
    decomposed_fuzz_repair,
    direct_llm_repair_baseline,
    fuzz_guided_repair,
)
from automatch.llm import LLMConfig, config_from_env

DEFAULT_REPOS = ["csyncmers", "libvcd", "kd3", "rect_pack_h", "lib2bit"]


def _make_llm_config(
    *,
    base_url: str,
    model: str,
    api_key_env: str,
    max_tokens: int,
    max_requests: int,
    budget_usd: float,
    cache_dir: Path,
    usage_path: Path,
) -> LLMConfig:
    cfg = config_from_env(
        api_key_env=api_key_env,
        base_url=base_url,
        model=model,
        source_authorized=True,
        budget_usd=budget_usd,
        max_requests=max_requests,
        max_tokens=max_tokens,
        timeout=180,
        usage_path=str(usage_path),
        cache_dir=str(cache_dir),
    )
    cfg.retries = 3
    cfg.enable_cache = True
    return cfg


def _eval_on_independent_holdout(
    hspec: dict,
    c_root: Path,
    rust_dir: Path,
    hdir: Path,
    eval_corpus_dir: Path,
    out_dir: Path,
    shared_tgt: Path,
    cov: dict,
) -> dict:
    ev = evaluate_differential_fuzz(
        hspec, c_root, rust_dir, hdir, eval_corpus_dir, out_dir,
        shared_target_dir=shared_tgt, coverage_info=cov,
    )
    cargo_copy = out_dir / "cargo_eval_copy"
    _copy_rust_sandbox(rust_dir, cargo_copy)
    cargo = _run_cargo_tests(cargo_copy, shared_target_dir=shared_tgt)
    return {
        "status": ev.get("status"),
        "formally_proved": bool(ev.get("formally_proved", False)),
        "passed_tests": int(ev.get("passed_tests", 0)),
        "valid_tests": int(ev.get("valid_tests", 0)),
        "pass_rate_pct": float(ev.get("pass_rate_pct", 0.0)),
        "semantic_mismatches": int(ev.get("semantic_mismatches", 0)),
        "rust_memory_or_panic_violations": int(ev.get("rust_memory_or_panic_violations", 0)),
        "eval_seconds": float(ev.get("eval_seconds", 0.0)),
        "cargo_ok": bool(cargo.get("ok", False)),
        "cargo_passed": int(cargo.get("passed", 0)),
        "cargo_failed": int(cargo.get("failed", 0)),
    }


def _usage_delta(usage: dict) -> dict:
    return {
        "requests": int(usage.get("requests", 0)),
        "cache_hits": int(usage.get("cache_hits", 0)),
        "prompt_tokens": int(usage.get("prompt_tokens", 0)),
        "completion_tokens": int(usage.get("completion_tokens", 0)),
        "reasoning_tokens": int(usage.get("reasoning_tokens", 0)),
        "cached_prompt_tokens": int(usage.get("cached_prompt_tokens", 0)),
        "total_tokens": int(usage.get("total_tokens", 0)),
        "est_peak_usd": round(float(usage.get("budget_committed_usd", 0.0)), 6),
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--datasets-root",
        type=Path,
        default=ROOT.parents[1] / "outputs" / "v16-fuzz-repair" / "datasets" / "development",
    )
    ap.add_argument(
        "--harness-root",
        type=Path,
        default=ROOT / "benchmarks" / "v15-fuzz-repos",
    )
    ap.add_argument(
        "--out",
        type=Path,
        default=ROOT.parents[1] / "outputs" / "v16-fuzz-repair" / "eval_run",
    )
    ap.add_argument("--repos", default=",".join(DEFAULT_REPOS))
    ap.add_argument("--max-rounds", type=int, default=5)
    ap.add_argument("--val-iters", type=int, default=3000)
    ap.add_argument("--eval-iters", type=int, default=5000)
    ap.add_argument("--skip-direct-llm", action="store_true")
    args = ap.parse_args()

    api_key_env = "DEEPSEEK_API_KEY"
    if not os.environ.get(api_key_env):
        print(f"ERROR: {api_key_env} environment variable is required.", file=sys.stderr)
        return 2
    base_url = os.environ.get("DEEPSEEK_BASE_URL", "https://desktop4025.host:3443/v1")
    model = os.environ.get("DEEPSEEK_MODEL", "DeepSeek-Flash")

    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    shared_tgt = out / "_shared_cargo_targets"
    cache_dir = out / "_api_cache"
    cache_dir.mkdir(exist_ok=True)

    repos = [r.strip() for r in args.repos.split(",") if r.strip()]
    t_all = time.monotonic()
    rows: list[dict] = []

    for repo in repos:
        t_repo = time.monotonic()
        hdir = args.harness_root / repo
        hspec = json.loads((hdir / "harness.json").read_text(encoding="utf-8"))
        c_root = args.datasets_root / repo / "c"
        r_root = args.datasets_root / repo / "rust"
        repo_out = out / repo
        repo_tgt = shared_tgt / repo

        print(f"\n================ [{repo}] Generating strictly disjoint val/eval fuzz splits ================", flush=True)
        splits = generate_disjoint_fuzz_splits(
            hspec, c_root, hdir, repo_out / "splits",
            val_iters=args.val_iters,
            eval_iters=args.eval_iters,
            max_len=int(hspec.get("max_len", 256)),
            val_max_corpus=180,
            eval_max_corpus=260,
            val_rng_seed=0x51A1D001,
            eval_rng_seed=0xE7A10002,
        )
        assert splits["overlap_count"] == 0, f"Disjointness failed for {repo}!"
        val_dir = Path(splits["repair_val"]["frozen_corpus_dir"])
        eval_dir = Path(splits["eval_holdout"]["frozen_corpus_dir"])
        eval_cov = splits["eval_holdout"]["coverage"]
        print(
            f"[{repo}] splits: val={splits['repair_val']['deduplicated_tests']} tests, "
            f"eval_holdout={splits['eval_holdout']['deduplicated_tests']} tests (overlap=0), "
            f"C line_cov={eval_cov['line_coverage_pct']}% branch_cov={eval_cov['branch_coverage_pct']}%",
            flush=True,
        )

        # 1. Baseline unmodified Rust evaluated on independent holdout corpus
        base_holdout = _eval_on_independent_holdout(
            hspec, c_root, r_root, hdir, eval_dir, repo_out / "holdout_baseline", repo_tgt, eval_cov
        )
        print(
            f"[{repo}] 1. Baseline (Holdout): {base_holdout['passed_tests']}/{base_holdout['valid_tests']} "
            f"({base_holdout['pass_rate_pct']}%) | cargo={base_holdout['cargo_passed']} ok={base_holdout['cargo_ok']}",
            flush=True,
        )

        # 2. Offline verifier deterministic repair (gated strictly on repair_val, evaluated on eval_holdout)
        off_rep = fuzz_guided_repair(
            harness_spec=hspec,
            c_root=c_root,
            rust_root=r_root,
            harness_dir=hdir,
            frozen_corpus_dir=val_dir,
            out_dir=repo_out / "offline_repair",
            coverage_info=splits["repair_val"]["coverage"],
            shared_target_dir=repo_tgt,
            max_patches=6,
        )
        off_rust = Path(off_rep["accepted_patch"]["repaired_rust_dir"]) if off_rep.get("accepted_patch") else r_root
        off_holdout = _eval_on_independent_holdout(
            hspec, c_root, off_rust, hdir, eval_dir, repo_out / "holdout_offline", repo_tgt, eval_cov
        )
        print(
            f"[{repo}] 2. Offline Verifier (Holdout): {off_holdout['passed_tests']}/{off_holdout['valid_tests']} "
            f"({off_holdout['pass_rate_pct']}%) [delta={off_holdout['passed_tests'] - base_holdout['passed_tests']:+d}] "
            f"({off_rep['seconds']}s)",
            flush=True,
        )

        # 3. Direct LLM baseline WITHOUT verifier (same DeepSeek-Flash, max_tokens=16384, Cargo retry only)
        direct_holdout = None
        direct_rep = None
        direct_usage = {}
        if not args.skip_direct_llm:
            direct_cfg = _make_llm_config(
                base_url=base_url,
                model=model,
                api_key_env=api_key_env,
                max_tokens=16384,
                max_requests=4,
                budget_usd=2.0,
                cache_dir=cache_dir / "direct",
                usage_path=repo_out / "direct_llm_usage.json",
            )
            direct_rep = direct_llm_repair_baseline(
                harness_spec=hspec,
                c_root=c_root,
                rust_root=r_root,
                out_dir=repo_out / "direct_llm_repair",
                llm_config=direct_cfg,
                shared_target_dir=repo_tgt,
                max_attempts=2,
                max_patches=4,
            )
            direct_rust = Path(direct_rep["final_rust_dir"])
            direct_holdout = _eval_on_independent_holdout(
                hspec, c_root, direct_rust, hdir, eval_dir, repo_out / "holdout_direct_llm", repo_tgt, eval_cov
            )
            direct_usage = _usage_delta(direct_rep.get("llm_usage", {}))
            print(
                f"[{repo}] 3. Direct LLM No-Verifier (Holdout): {direct_holdout['passed_tests']}/{direct_holdout['valid_tests']} "
                f"({direct_holdout['pass_rate_pct']}%) [delta={direct_holdout['passed_tests'] - base_holdout['passed_tests']:+d}] "
                f"compiled={direct_rep['patch_compiled_and_passed_cargo']} tok={direct_usage['total_tokens']} ({direct_rep['seconds']}s)",
                flush=True,
            )

        # 4. Verifier-Assisted Localized & Decomposed DeepSeek-Flash Repair (Ours)
        decomp_cfg = _make_llm_config(
            base_url=base_url,
            model=model,
            api_key_env=api_key_env,
            max_tokens=16384,
            max_requests=args.max_rounds + 3,
            budget_usd=3.0,
            cache_dir=cache_dir / "decomposed",
            usage_path=repo_out / "decomposed_llm_usage.json",
        )
        decomp_rep = decomposed_fuzz_repair(
            harness_spec=hspec,
            c_root=c_root,
            rust_root=r_root,
            harness_dir=hdir,
            val_corpus_dir=val_dir,
            out_dir=repo_out / "decomposed_repair",
            llm_config=decomp_cfg,
            shared_target_dir=repo_tgt,
            max_rounds=args.max_rounds,
            max_patches_per_round=4,
        )
        decomp_rust = Path(decomp_rep["repaired_rust_dir"])
        decomp_holdout = _eval_on_independent_holdout(
            hspec, c_root, decomp_rust, hdir, eval_dir, repo_out / "holdout_decomposed", repo_tgt, eval_cov
        )
        decomp_usage = _usage_delta(decomp_rep.get("llm_usage", {}))
        print(
            f"[{repo}] 4. Verifier-Assisted Decomposed (Holdout): {decomp_holdout['passed_tests']}/{decomp_holdout['valid_tests']} "
            f"({decomp_holdout['pass_rate_pct']}%) [delta={decomp_holdout['passed_tests'] - base_holdout['passed_tests']:+d}] "
            f"rounds={decomp_rep['accepted_rounds']}/{decomp_rep['rounds_executed']} "
            f"tok={decomp_usage['total_tokens']} cost=${decomp_usage['est_peak_usd']:.4f} ({decomp_rep['seconds']}s)",
            flush=True,
        )

        row = {
            "repo": repo,
            "category": hspec.get("category", ""),
            "origin": hspec.get("origin", ""),
            "val_corpus_tests": splits["repair_val"]["deduplicated_tests"],
            "val_corpus_sha256": splits["repair_val"]["corpus_sha256"],
            "eval_holdout_tests": splits["eval_holdout"]["deduplicated_tests"],
            "eval_holdout_sha256": splits["eval_holdout"]["corpus_sha256"],
            "split_overlap_count": splits["overlap_count"],
            "c_line_coverage_pct": eval_cov["line_coverage_pct"],
            "c_branch_coverage_pct": eval_cov["branch_coverage_pct"],
            "meets_80pct_line_coverage": eval_cov["meets_80pct_line_coverage"],
            "baseline_holdout": base_holdout,
            "offline_holdout": off_holdout,
            "offline_delta": off_holdout["passed_tests"] - base_holdout["passed_tests"],
            "offline_seconds": off_rep["seconds"],
            "direct_llm_holdout": direct_holdout,
            "direct_llm_delta": (direct_holdout["passed_tests"] - base_holdout["passed_tests"]) if direct_holdout else 0,
            "direct_llm_compiled": direct_rep["patch_compiled_and_passed_cargo"] if direct_rep else False,
            "direct_llm_usage": direct_usage,
            "direct_llm_seconds": direct_rep["seconds"] if direct_rep else 0.0,
            "decomposed_holdout": decomp_holdout,
            "decomposed_delta": decomp_holdout["passed_tests"] - base_holdout["passed_tests"],
            "decomposed_vs_offline_delta": decomp_holdout["passed_tests"] - off_holdout["passed_tests"],
            "decomposed_vs_direct_delta": (decomp_holdout["passed_tests"] - direct_holdout["passed_tests"]) if direct_holdout else 0,
            "decomposed_val_before": decomp_rep["baseline_val_fuzz"]["passed_tests"],
            "decomposed_val_after": decomp_rep["final_val_fuzz"]["passed_tests"],
            "decomposed_val_valid": decomp_rep["final_val_fuzz"]["valid_tests"],
            "decomposed_rounds_executed": decomp_rep["rounds_executed"],
            "decomposed_rounds_accepted": decomp_rep["accepted_rounds"],
            "decomposed_accepted_fixes": decomp_rep["accepted_fixes"],
            "decomposed_usage": decomp_usage,
            "decomposed_seconds": decomp_rep["seconds"],
            "all_formally_proved_false": (
                not base_holdout["formally_proved"]
                and not off_holdout["formally_proved"]
                and (not direct_holdout["formally_proved"] if direct_holdout else True)
                and not decomp_holdout["formally_proved"]
            ),
            "all_original_sources_unchanged": (
                bool(off_rep["original_sources_unchanged"])
                and (bool(direct_rep["original_sources_unchanged"]) if direct_rep else True)
                and bool(decomp_rep["original_sources_unchanged"])
            ),
            "repo_total_seconds": round(time.monotonic() - t_repo, 2),
        }
        rows.append(row)

        # Save incremental checkpoint after every repository
        (out / "realworld_fuzz_repair_benchmark.json").write_text(
            json.dumps({"repos_completed": len(rows), "rows": rows}, indent=2) + "\n", encoding="utf-8"
        )

    # Aggregate totals across all evaluated real-world repos on independent holdout corpora
    tot_valid = sum(r["baseline_holdout"]["valid_tests"] for r in rows)
    tot_base = sum(r["baseline_holdout"]["passed_tests"] for r in rows)
    tot_off = sum(r["offline_holdout"]["passed_tests"] for r in rows)
    tot_direct = sum(r["direct_llm_holdout"]["passed_tests"] for r in rows if r["direct_llm_holdout"])
    tot_decomp = sum(r["decomposed_holdout"]["passed_tests"] for r in rows)

    summary = {
        "schema_version": 1,
        "endpoint": {"base_url": base_url, "model": model},
        "repos_evaluated": len(rows),
        "all_splits_strictly_disjoint": all(r["split_overlap_count"] == 0 for r in rows),
        "all_repos_meet_80pct_line_cov": all(r["meets_80pct_line_coverage"] for r in rows),
        "all_formally_proved_false": all(r["all_formally_proved_false"] for r in rows),
        "all_original_sources_unchanged": all(r["all_original_sources_unchanged"] for r in rows),
        "aggregate_independent_holdout": {
            "total_valid_tests": tot_valid,
            "baseline_passed": tot_base,
            "baseline_pct": round(100.0 * tot_base / max(1, tot_valid), 2),
            "offline_passed": tot_off,
            "offline_pct": round(100.0 * tot_off / max(1, tot_valid), 2),
            "offline_delta": tot_off - tot_base,
            "direct_llm_passed": tot_direct,
            "direct_llm_pct": round(100.0 * tot_direct / max(1, tot_valid), 2),
            "direct_llm_delta": tot_direct - tot_base,
            "decomposed_passed": tot_decomp,
            "decomposed_pct": round(100.0 * tot_decomp / max(1, tot_valid), 2),
            "decomposed_delta": tot_decomp - tot_base,
            "decomposed_vs_offline_delta": tot_decomp - tot_off,
            "decomposed_vs_direct_delta": tot_decomp - tot_direct,
        },
        "aggregate_api_usage": {
            "direct_llm_total_tokens": sum(r["direct_llm_usage"].get("total_tokens", 0) for r in rows),
            "direct_llm_est_usd": round(sum(r["direct_llm_usage"].get("est_peak_usd", 0.0) for r in rows), 6),
            "decomposed_total_tokens": sum(r["decomposed_usage"].get("total_tokens", 0) for r in rows),
            "decomposed_reasoning_tokens": sum(r["decomposed_usage"].get("reasoning_tokens", 0) for r in rows),
            "decomposed_est_usd": round(sum(r["decomposed_usage"].get("est_peak_usd", 0.0) for r in rows), 6),
        },
        "total_wall_seconds": round(time.monotonic() - t_all, 2),
        "rows": rows,
    }
    (out / "realworld_fuzz_repair_benchmark.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    csv_fields = [
        "repo", "c_line_cov_pct", "c_branch_cov_pct", "val_tests", "eval_holdout_valid", "overlap",
        "baseline_passed", "baseline_pct", "offline_passed", "offline_pct",
        "direct_llm_passed", "direct_llm_pct", "decomposed_passed", "decomposed_pct",
        "gain_vs_baseline", "gain_vs_offline", "gain_vs_direct",
        "cargo_ok", "cargo_passed", "decomposed_rounds_accepted",
        "decomposed_tokens", "decomposed_est_usd", "direct_tokens", "direct_est_usd",
    ]
    with (out / "realworld_fuzz_repair_summary.csv").open("w", newline="", encoding="utf-8") as fh:
        w = csv.DictWriter(fh, fieldnames=csv_fields)
        w.writeheader()
        for r in rows:
            dh = r["direct_llm_holdout"] or {"passed_tests": 0, "pass_rate_pct": 0.0}
            w.writerow({
                "repo": r["repo"],
                "c_line_cov_pct": r["c_line_coverage_pct"],
                "c_branch_cov_pct": r["c_branch_coverage_pct"],
                "val_tests": r["val_corpus_tests"],
                "eval_holdout_valid": r["baseline_holdout"]["valid_tests"],
                "overlap": r["split_overlap_count"],
                "baseline_passed": r["baseline_holdout"]["passed_tests"],
                "baseline_pct": r["baseline_holdout"]["pass_rate_pct"],
                "offline_passed": r["offline_holdout"]["passed_tests"],
                "offline_pct": r["offline_holdout"]["pass_rate_pct"],
                "direct_llm_passed": dh["passed_tests"],
                "direct_llm_pct": dh["pass_rate_pct"],
                "decomposed_passed": r["decomposed_holdout"]["passed_tests"],
                "decomposed_pct": r["decomposed_holdout"]["pass_rate_pct"],
                "gain_vs_baseline": r["decomposed_delta"],
                "gain_vs_offline": r["decomposed_vs_offline_delta"],
                "gain_vs_direct": r["decomposed_vs_direct_delta"],
                "cargo_ok": r["decomposed_holdout"]["cargo_ok"],
                "cargo_passed": r["decomposed_holdout"]["cargo_passed"],
                "decomposed_rounds_accepted": r["decomposed_rounds_accepted"],
                "decomposed_tokens": r["decomposed_usage"].get("total_tokens", 0),
                "decomposed_est_usd": r["decomposed_usage"].get("est_peak_usd", 0.0),
                "direct_tokens": r["direct_llm_usage"].get("total_tokens", 0),
                "direct_est_usd": r["direct_llm_usage"].get("est_peak_usd", 0.0),
            })

    print("\n================ AGGREGATE INDEPENDENT HOLDOUT SUMMARY ================")
    print(json.dumps(summary["aggregate_independent_holdout"], indent=2))
    print(json.dumps(summary["aggregate_api_usage"], indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
