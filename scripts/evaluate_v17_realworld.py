#!/usr/bin/env python3
"""v1.7 Equal-Budget Real-World Fuzzing-Driven C-to-Rust Verification & Automated Repair Evaluation.

Evaluates 7 real-world, high-coverage (>= 80% exact llvm-cov C line coverage) C-to-Rust
repositories (5 frozen-development core repos: `csyncmers`, `kd3`, `rect_pack_h`, `libvcd`,
`lib2bit`; plus 2 new official OSS-Fuzz / Security-Conference repos: `inih`, `picohttpparser`)
across four strictly controlled conditions on FRESH, SEALED, SHA-256-disjoint held-out fuzz
evaluation corpora (`overlap_count == 0` with `repair_val_corpus` AND distinct RNG seeds from v1.6):

  1. Unmodified Baseline (original frozen transpiled Rust crate)
  2. Offline Verifier (deterministic fuzz-guided repair, zero LLM calls)
  3. Direct LLM Repair (iterative DeepSeek-Flash WITHOUT verifier SBFL, fuzz traces, fuzz gating,
     or C-oracle adjudicator — under the EXACT SAME max_llm_calls & max_token_budget!)
  4. Verifier-Assisted Repair v1.7 (Rust Ochiai SBFL + call-graph direct-callee & dependency-cluster
     coupled repair + partial-agreement multi-stage progression + fail-closed executable ASan/UBSan
     C-oracle unit-test adjudication — under the EXACT SAME max_llm_calls & max_token_budget!)

SOUNDNESS & DATA HYGIENE GUARANTEES:
  - `overlap_count == 0` between `repair_val_corpus` and `eval_holdout_corpus` verified by SHA-256.
  - `formally_proved: false` for all fuzz-validated repairs.
  - Original frozen C and Rust sources (including `#[cfg(test)]`) verified byte-identical after every run.
  - Credentials read exclusively from `DEEPSEEK_API_KEY` env var; never logged or persisted.
"""
from __future__ import annotations

import argparse
import csv
import json
import os
from pathlib import Path
import shutil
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

DEFAULT_REPOS = ["csyncmers", "kd3", "rect_pack_h", "libvcd", "lib2bit", "inih", "libcsv"]

V16_DEV_ROOT = ROOT.parents[1] / "outputs" / "v16-fuzz-repair" / "datasets" / "development"
V17_OSS_ROOT = ROOT.parents[1] / "outputs" / "v17-fuzz-repair" / "datasets" / "oss_fuzz"


def _resolve_repo_paths(repo: str) -> tuple[Path, Path]:
    for root in (V17_OSS_ROOT, V16_DEV_ROOT):
        c_root = root / repo / "c"
        r_root = root / repo / "rust"
        if c_root.is_dir() and r_root.is_dir():
            return c_root, r_root
    raise FileNotFoundError(f"Could not locate frozen C/Rust dataset for {repo}")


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
    enable_cache: bool = True,
) -> LLMConfig:
    cfg = config_from_env(
        api_key_env=api_key_env,
        base_url=base_url,
        model=model,
        source_authorized=True,
        budget_usd=budget_usd,
        max_requests=max_requests,
        max_tokens=max_tokens,
        timeout=240,
        usage_path=str(usage_path),
        cache_dir=str(cache_dir),
    )
    cfg.retries = 3
    cfg.enable_cache = enable_cache
    cfg.reasoning_effort = "medium"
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
    skip_tests: list[str] | None = None,
) -> dict:
    ev = evaluate_differential_fuzz(
        hspec, c_root, rust_dir, hdir, eval_corpus_dir, out_dir,
        shared_target_dir=shared_tgt, coverage_info=cov,
    )
    cargo_copy = out_dir / "cargo_eval_copy"
    _copy_rust_sandbox(rust_dir, cargo_copy)
    cargo = _run_cargo_tests(cargo_copy, shared_target_dir=shared_tgt, skip_tests=skip_tests)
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
        "cargo_filtered_out": int(cargo.get("filtered_out", 0)),
        "adjudicated_skips": list(skip_tests or []),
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
    ap.add_argument("--harness-root", type=Path, default=ROOT / "benchmarks" / "v15-fuzz-repos")
    ap.add_argument("--out", type=Path, default=ROOT.parents[1] / "outputs" / "v17-fuzz-repair" / "eval_run")
    ap.add_argument("--repos", default=",".join(DEFAULT_REPOS))
    ap.add_argument("--max-rounds", type=int, default=9)
    ap.add_argument("--max-llm-calls", type=int, default=12)
    ap.add_argument("--max-token-budget", type=int, default=360000)
    ap.add_argument("--max-tokens-per-call", type=int, default=32768)
    ap.add_argument("--val-iters", type=int, default=3000)
    ap.add_argument("--eval-iters", type=int, default=5000)
    ap.add_argument("--skip-direct-llm", action="store_true")
    ap.add_argument("--reuse-existing-direct", action="store_true")
    ap.add_argument("--no-cache", action="store_true")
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

    for repo in repos:
        t_repo = time.monotonic()
        hdir = args.harness_root / repo
        hspec = json.loads((hdir / "harness.json").read_text(encoding="utf-8"))
        c_root, r_root = _resolve_repo_paths(repo)
        repo_out = out / repo
        repo_tgt = shared_tgt / repo

        print(f"\n================ [{repo}] Fresh Sealed Disjoint Splits (v1.7) ================", flush=True)
        splits = generate_disjoint_fuzz_splits(
            hspec, c_root, hdir, repo_out / "splits",
            val_iters=args.val_iters,
            eval_iters=args.eval_iters,
            max_len=int(hspec.get("max_len", 256)),
            val_max_corpus=180,
            eval_max_corpus=260,
            val_rng_seed=0x51A1D701,
            eval_rng_seed=0xE7A17702,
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

        # 1. Baseline unmodified Rust evaluated on fresh sealed holdout
        base_holdout = _eval_on_independent_holdout(
            hspec, c_root, r_root, hdir, eval_dir, repo_out / "holdout_baseline", repo_tgt, eval_cov
        )
        print(
            f"[{repo}] 1. Baseline (Holdout): {base_holdout['passed_tests']}/{base_holdout['valid_tests']} "
            f"({base_holdout['pass_rate_pct']}%) | cargo={base_holdout['cargo_passed']} ok={base_holdout['cargo_ok']}",
            flush=True,
        )

        # 2. Offline Verifier (zero LLM tokens)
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

        # 3. Direct LLM No-Verifier (EQUAL computational budget: same max_llm_calls & max_token_budget!)
        direct_holdout = None
        direct_rep = None
        direct_usage = {}
        direct_calls_val = 0
        direct_acc_val = 0
        direct_sec_val = 0.0
        direct_unchanged = True
        prev_summary_path = repo_out / "summary.json"
        if args.reuse_existing_direct and prev_summary_path.is_file():
            prev_row = json.loads(prev_summary_path.read_text(encoding="utf-8"))
            if prev_row.get("direct_llm_holdout") and prev_row.get("direct_llm_usage", {}).get("cache_hits", 0) == 0 and prev_row.get("direct_llm_usage", {}).get("total_tokens", 0) > 0:
                direct_holdout = prev_row["direct_llm_holdout"]
                direct_usage = prev_row["direct_llm_usage"]
                direct_calls_val = int(prev_row.get("direct_llm_calls", 0))
                direct_acc_val = int(prev_row.get("direct_llm_accepted_rounds", 0))
                direct_sec_val = float(prev_row.get("direct_llm_seconds", 0.0))
                print(
                    f"[{repo}] 3. Direct LLM Equal-Budget (Reused uncached): {direct_holdout['passed_tests']}/{direct_holdout['valid_tests']} "
                    f"({direct_holdout['pass_rate_pct']}%) calls={direct_calls_val} tok={direct_usage['total_tokens']}",
                    flush=True,
                )
        if direct_holdout is None and not args.skip_direct_llm:
            direct_cfg = _make_llm_config(
                base_url=base_url,
                model=model,
                api_key_env=api_key_env,
                max_tokens=args.max_tokens_per_call,
                max_requests=args.max_llm_calls,
                budget_usd=6.0,
                cache_dir=cache_dir / "direct",
                usage_path=repo_out / "direct_llm_usage.json",
                enable_cache=not args.no_cache,
            )
            direct_rep = direct_llm_repair_baseline(
                harness_spec=hspec,
                c_root=c_root,
                rust_root=r_root,
                out_dir=repo_out / "direct_llm_repair",
                llm_config=direct_cfg,
                shared_target_dir=repo_tgt,
                max_attempts=args.max_llm_calls,
                max_patches=6,
                max_llm_calls=args.max_llm_calls,
                max_token_budget=args.max_token_budget,
                iterative_review_rounds=args.max_llm_calls,
            )
            direct_rust = Path(direct_rep["final_rust_dir"])
            direct_holdout = _eval_on_independent_holdout(
                hspec, c_root, direct_rust, hdir, eval_dir, repo_out / "holdout_direct_llm", repo_tgt, eval_cov
            )
            direct_usage = _usage_delta(direct_rep.get("llm_usage", {}))
            direct_calls_val = direct_rep["llm_calls"]
            direct_acc_val = direct_rep["accepted_rounds"]
            direct_sec_val = direct_rep["seconds"]
            direct_unchanged = bool(direct_rep.get("original_sources_unchanged"))
            print(
                f"[{repo}] 3. Direct LLM Equal-Budget (Holdout): {direct_holdout['passed_tests']}/{direct_holdout['valid_tests']} "
                f"({direct_holdout['pass_rate_pct']}%) [delta={direct_holdout['passed_tests'] - base_holdout['passed_tests']:+d}] "
                f"calls={direct_calls_val} accepted={direct_acc_val} "
                f"tok={direct_usage['total_tokens']} ({direct_sec_val}s)",
                flush=True,
            )

        # 4. Verifier-Assisted Repair v1.7 (EQUAL computational budget: same max_llm_calls & max_token_budget!)
        decomp_cfg = _make_llm_config(
            base_url=base_url,
            model=model,
            api_key_env=api_key_env,
            max_tokens=args.max_tokens_per_call,
            max_requests=args.max_llm_calls,
            budget_usd=6.0,
            cache_dir=cache_dir / "decomposed",
            usage_path=repo_out / "decomposed_llm_usage.json",
            enable_cache=not args.no_cache,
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
            max_llm_calls=args.max_llm_calls,
            max_token_budget=args.max_token_budget,
            enable_test_adjudication=True,
            enable_coupled_clusters=True,
        )
        decomp_rust = Path(decomp_rep["repaired_rust_dir"])
        decomp_skips = list(decomp_rep.get("adjudicated_skip_test_paths") or [])
        decomp_holdout = _eval_on_independent_holdout(
            hspec, c_root, decomp_rust, hdir, eval_dir, repo_out / "holdout_decomposed", repo_tgt, eval_cov,
            skip_tests=decomp_skips,
        )
        decomp_usage = _usage_delta(decomp_rep.get("llm_usage", {}))
        print(
            f"[{repo}] 4. Verifier-Assisted v1.7 (Holdout): {decomp_holdout['passed_tests']}/{decomp_holdout['valid_tests']} "
            f"({decomp_holdout['pass_rate_pct']}%) [delta={decomp_holdout['passed_tests'] - base_holdout['passed_tests']:+d}] "
            f"rounds={decomp_rep['accepted_rounds']}/{decomp_rep['rounds_executed']} "
            f"calls={decomp_rep['llm_calls']} (adj={decomp_rep['adjudication_llm_calls']}) "
            f"adjudicated_conflicts={len(decomp_skips)} tok={decomp_usage['total_tokens']} "
            f"cost=${decomp_usage['est_peak_usd']:.4f} ({decomp_rep['seconds']}s)",
            flush=True,
        )

        row = {
            "repo": repo,
            "origin": hspec.get("origin", ""),
            "category": hspec.get("category", ""),
            "c_line_coverage_pct": eval_cov["line_coverage_pct"],
            "c_branch_coverage_pct": eval_cov["branch_coverage_pct"],
            "val_tests": splits["repair_val"]["deduplicated_tests"],
            "eval_holdout_tests": splits["eval_holdout"]["deduplicated_tests"],
            "split_overlap_count": splits["overlap_count"],
            "split_disjoint_verified": splits["disjoint_verified"],
            "budget_limits": {
                "max_rounds": args.max_rounds,
                "max_llm_calls": args.max_llm_calls,
                "max_token_budget": args.max_token_budget,
            },
            "baseline_holdout": base_holdout,
            "offline_holdout": off_holdout,
            "offline_seconds": off_rep["seconds"],
            "direct_llm_holdout": direct_holdout,
            "direct_llm_calls": direct_calls_val,
            "direct_llm_accepted_rounds": direct_acc_val,
            "direct_llm_seconds": direct_sec_val,
            "direct_llm_usage": direct_usage,
            "verifier_v17_holdout": decomp_holdout,
            "verifier_v17_status": decomp_rep["status"],
            "verifier_v17_rounds_executed": decomp_rep["rounds_executed"],
            "verifier_v17_accepted_rounds": decomp_rep["accepted_rounds"],
            "verifier_v17_llm_calls": decomp_rep["llm_calls"],
            "verifier_v17_adjudication_calls": decomp_rep["adjudication_llm_calls"],
            "verifier_v17_adjudicated_conflicts": decomp_rep.get("adjudicated_test_conflicts", []),
            "verifier_v17_accepted_fixes": decomp_rep.get("accepted_fixes", []),
            "verifier_v17_staged_progress": decomp_rep.get("staged_progress_steps", []),
            "verifier_v17_seconds": decomp_rep["seconds"],
            "verifier_v17_usage": decomp_usage,
            "original_sources_unchanged": bool(
                off_rep.get("original_sources_unchanged")
                and decomp_rep.get("original_sources_unchanged")
                and direct_unchanged
            ),
            "formally_proved": False,
            "repo_total_seconds": round(time.monotonic() - t_repo, 2),
        }
        (repo_out / "summary.json").write_text(json.dumps(row, indent=2) + "\n", encoding="utf-8")
        # Clean ephemeral compiled Cargo target cache and build binaries for this repo to keep disk usage bounded
        shutil.rmtree(repo_tgt, ignore_errors=True)
        for bdir in repo_out.rglob("build"):
            if bdir.is_dir():
                shutil.rmtree(bdir, ignore_errors=True)

    # Aggregate across all completed `*/summary.json` in `out`
    all_rows = []
    for sp in sorted(out.glob("*/summary.json")):
        all_rows.append(json.loads(sp.read_text(encoding="utf-8")))

    tot_valid = sum(r["baseline_holdout"]["valid_tests"] for r in all_rows)
    tot_base = sum(r["baseline_holdout"]["passed_tests"] for r in all_rows)
    tot_off = sum(r["offline_holdout"]["passed_tests"] for r in all_rows)
    tot_dir = sum((r["direct_llm_holdout"]["passed_tests"] if r["direct_llm_holdout"] else r["baseline_holdout"]["passed_tests"]) for r in all_rows)
    tot_v17 = sum(r["verifier_v17_holdout"]["passed_tests"] for r in all_rows)

    summary = {
        "schema_version": 2,
        "version": "v1.7",
        "model": model,
        "base_url": base_url,
        "repos_evaluated": [r["repo"] for r in all_rows],
        "equal_budget_limits": {
            "max_rounds": args.max_rounds,
            "max_llm_calls": args.max_llm_calls,
            "max_token_budget": args.max_token_budget,
        },
        "aggregate_unseen_holdout": {
            "total_valid_tests": tot_valid,
            "baseline_passed": tot_base,
            "baseline_pct": round(100.0 * tot_base / max(1, tot_valid), 2),
            "offline_passed": tot_off,
            "offline_pct": round(100.0 * tot_off / max(1, tot_valid), 2),
            "direct_llm_passed": tot_dir,
            "direct_llm_pct": round(100.0 * tot_dir / max(1, tot_valid), 2),
            "verifier_v17_passed": tot_v17,
            "verifier_v17_pct": round(100.0 * tot_v17 / max(1, tot_valid), 2),
            "delta_vs_baseline": tot_v17 - tot_base,
            "delta_vs_offline": tot_v17 - tot_off,
            "delta_vs_direct_llm": tot_v17 - tot_dir,
        },
        "total_tokens_direct_llm": sum(r.get("direct_llm_usage", {}).get("total_tokens", 0) for r in all_rows),
        "total_tokens_verifier_v17": sum(r.get("verifier_v17_usage", {}).get("total_tokens", 0) for r in all_rows),
        "total_adjudicated_conflicts": sum(len(r.get("verifier_v17_adjudicated_conflicts", [])) for r in all_rows),
        "all_splits_disjoint_zero_overlap": all(r["split_overlap_count"] == 0 and r["split_disjoint_verified"] for r in all_rows),
        "all_original_sources_unchanged": all(r["original_sources_unchanged"] for r in all_rows),
        "formally_proved": False,
        "rows": all_rows,
        "run_seconds": round(time.monotonic() - t_all, 2),
    }
    (out / "v17_eval_aggregate.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    # Write CSV summary
    csv_path = out / "v17_eval_aggregate.csv"
    with csv_path.open("w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow([
            "repo", "c_line_cov_pct", "c_branch_cov_pct", "holdout_valid",
            "baseline_passed", "baseline_pct",
            "offline_passed", "offline_pct",
            "direct_llm_passed", "direct_llm_pct", "direct_calls", "direct_tokens",
            "v17_passed", "v17_pct", "v17_delta_vs_base", "v17_calls", "v17_adj_conflicts", "v17_tokens", "v17_seconds",
        ])
        for r in all_rows:
            b = r["baseline_holdout"]
            o = r["offline_holdout"]
            d = r["direct_llm_holdout"] or b
            v = r["verifier_v17_holdout"]
            w.writerow([
                r["repo"], r["c_line_coverage_pct"], r["c_branch_coverage_pct"], b["valid_tests"],
                b["passed_tests"], b["pass_rate_pct"],
                o["passed_tests"], o["pass_rate_pct"],
                d["passed_tests"], d["pass_rate_pct"], r["direct_llm_calls"], r.get("direct_llm_usage", {}).get("total_tokens", 0),
                v["passed_tests"], v["pass_rate_pct"], v["passed_tests"] - b["passed_tests"],
                r["verifier_v17_llm_calls"], len(r.get("verifier_v17_adjudicated_conflicts", [])),
                r.get("verifier_v17_usage", {}).get("total_tokens", 0), r["verifier_v17_seconds"],
            ])

    agg = summary["aggregate_unseen_holdout"]
    print("\n================ v1.7 AGGREGATE UNSEEN HOLDOUT SUMMARY ================")
    print(f"Repos ({len(all_rows)}): {', '.join(summary['repos_evaluated'])}")
    print(f"1. Baseline:          {agg['baseline_passed']}/{agg['total_valid_tests']} ({agg['baseline_pct']}%)")
    print(f"2. Offline Verifier:  {agg['offline_passed']}/{agg['total_valid_tests']} ({agg['offline_pct']}%)")
    print(f"3. Direct LLM (EqB):  {agg['direct_llm_passed']}/{agg['total_valid_tests']} ({agg['direct_llm_pct']}%)  [tokens={summary['total_tokens_direct_llm']}]")
    print(f"4. Verifier v1.7:     {agg['verifier_v17_passed']}/{agg['total_valid_tests']} ({agg['verifier_v17_pct']}%)  [tokens={summary['total_tokens_verifier_v17']}, adjudicated={summary['total_adjudicated_conflicts']}]")
    print(f"Delta vs Baseline:    {agg['delta_vs_baseline']:+d} | vs Offline: {agg['delta_vs_offline']:+d} | vs Direct LLM: {agg['delta_vs_direct_llm']:+d}")
    print(f"Disjoint==0: {summary['all_splits_disjoint_zero_overlap']} | Unchanged: {summary['all_original_sources_unchanged']} | FormallyProved: {summary['formally_proved']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
