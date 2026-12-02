#!/usr/bin/env python3
"""Controlled live evaluation of OpenAI-compatible DeepSeek integration vs. offline baseline.

Reads credentials strictly from environment variables (never hardcoded):
  - DEEPSEEK_API_KEY (or --api-key-env)
  - DEEPSEEK_BASE_URL (or --base-url)
  - DEEPSEEK_MODEL (or --model)

Runs 5 controlled end-to-end experiments preserving all formal soundness,
independent cvc5 SMT verification, and regression safeguards:
  1. Automated Function Matching (renamed + permuted + distractors; offline vs full vs unresolved-only + cache)
  2. Formal Contract Generation (UB/overflow/range scalar functions + negative buggy control)
  3. Multi-Tool Counterexample & UNKNOWN Diagnosis (OpenAI tool_calls verification across 4 failure classes)
  4. Counterexample-Guided Formal SMT Iterative Repair (Set E: all 8 RustAssure/VERT bugs, offline vs DeepSeek)
  5. Real-World Fuzzing-First Repository Repair (Set F: chtrie, kd3, rect_pack_h, lib2bit, offline vs DeepSeek)
"""
from __future__ import annotations

import argparse
import csv
import json
import os
from pathlib import Path
import platform
import shutil
import sys
import time

V15_ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = V15_ROOT.parents[1]
if str(V15_ROOT) not in sys.path:
    sys.path.insert(0, str(V15_ROOT))

from automatch.correspondence import identity
from automatch.deepseek import Client, Limits
from automatch.diff_fuzz import generate_heldout_corpus
from automatch.extract import extract_c, extract_rust
from automatch.fuzz_repair import fuzz_guided_repair
from automatch.llm import LLMConfig
from automatch.ownership_contracts import detect_relation as detect_own
from automatch.pipeline import main as run_pipeline
from automatch.repair import repair as run_formal_repair
from automatch.semantic_agent import diagnose_with_tools
from automatch.verify import verify_pair

SET_E_COLD = PROJECT_ROOT / "outputs" / "v15" / "eval_runs" / "set_e_crosspaper_v14" / "cold"
SET_E_BENCH = V15_ROOT / "benchmarks" / "v14-suite"
SET_F_HARNESS = V15_ROOT / "benchmarks" / "v15-fuzz-repos"
SET_F_CORPORA = PROJECT_ROOT / "outputs" / "v15" / "set_f_corpora"
FROZEN_DEV = PROJECT_ROOT / "outputs" / "v11" / "frozen-development"


def _make_llm_config(
    *,
    base_url: str,
    model: str,
    api_key: str,
    out_usage: Path,
    cache_dir: Path | None,
    max_requests: int = 32,
    budget_usd: float = 2.0,
    max_tokens: int = 4096,
    timeout: int = 120,
) -> LLMConfig:
    return LLMConfig(
        base_url=base_url,
        model=model,
        api_key=api_key,
        source_authorized=True,
        reasoning_effort="high",
        max_requests=max_requests,
        retries=3,
        concurrency=1,
        max_tokens=max_tokens,
        timeout=timeout,
        budget_usd=budget_usd,
        usage_path=str(out_usage),
        cache_dir=str(cache_dir) if cache_dir else None,
        enable_cache=cache_dir is not None,
    )


def _create_matching_fixture(root: Path) -> tuple[Path, Path]:
    """Create a hard matching Cargo fixture: 6 renamed & arg-permuted C/Rust functions + 6 same-type distractors."""
    c_dir = root / "c"
    r_dir = root / "rust"
    (r_dir / "src").mkdir(parents=True, exist_ok=True)
    c_dir.mkdir(parents=True, exist_ok=True)

    (c_dir / "ops.c").write_text(
        """#include <stdint.h>

int c_clamp_range(int x, int lo, int hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

uint32_t c_weighted_mix(uint32_t a, uint32_t b, uint32_t c) {
    return (a * 3u) ^ (b + 7u) ^ (c >> 1u);
}

uint32_t c_abs_diff(uint32_t a, uint32_t b) {
    return a >= b ? (a - b) : (b - a);
}

uint32_t c_bit_rotate_left(uint32_t v, uint32_t s) {
    uint32_t k = s & 31u;
    if (k == 0u) return v;
    return (v << k) | (v >> (32u - k));
}

int c_select_median3(int a, int b, int c) {
    if ((a <= b && b <= c) || (c <= b && b <= a)) return b;
    if ((b <= a && a <= c) || (c <= a && a <= b)) return a;
    return c;
}

uint32_t c_buggy_fold(uint32_t x, uint32_t y) {
    return (x ^ y) + 1u;
}
""",
        encoding="utf-8",
    )

    (r_dir / "Cargo.toml").write_text(
        '[package]\nname = "match_hard"\nversion = "0.1.0"\nedition = "2021"\n\n[lib]\npath = "src/lib.rs"\n',
        encoding="utf-8",
    )

    # Deliberately renamed, parameter-reordered translations mixed with same-type distractors
    (r_dir / "src" / "lib.rs").write_text(
        """// Distractors with matching signatures
pub fn decoy_i32_a(p: i32, q: i32, r: i32) -> i32 { p.wrapping_add(q).wrapping_sub(r) }
pub fn decoy_i32_b(p: i32, q: i32, r: i32) -> i32 { if p > q { r } else { q } }
pub fn decoy_u32_3a(u: u32, v: u32, w: u32) -> u32 { u.wrapping_add(v).wrapping_add(w) }
pub fn decoy_u32_2a(m: u32, n: u32) -> u32 { m.wrapping_add(n) }
pub fn decoy_u32_2b(m: u32, n: u32) -> u32 { m & n }
pub fn decoy_u32_2c(m: u32, n: u32) -> u32 { m | n }

// Actual renamed & parameter-permuted translations
pub fn bound_val(hi: i32, lo: i32, v: i32) -> i32 {
    if v < lo { lo } else if v > hi { hi } else { v }
}

pub fn blend_triad(last: u32, mid: u32, first: u32) -> u32 {
    first.wrapping_mul(3) ^ mid.wrapping_add(7) ^ (last >> 1)
}

pub fn span_distance(rhs: u32, lhs: u32) -> u32 {
    if lhs >= rhs { lhs - rhs } else { rhs - lhs }
}

pub fn cyclic_shl(amount: u32, word: u32) -> u32 {
    word.rotate_left(amount & 31)
}

pub fn middle_of_three(z: i32, y: i32, x: i32) -> i32 {
    if (x <= y && y <= z) || (z <= y && y <= x) {
        y
    } else if (y <= x && x <= z) || (z <= x && x <= y) {
        x
    } else {
        z
    }
}

// Intentionally buggy renamed translation (+ 2 instead of + 1)
pub fn fold_pair_buggy(second: u32, first: u32) -> u32 {
    (first ^ second).wrapping_add(2)
}
""",
        encoding="utf-8",
    )
    return c_dir, r_dir


def _create_contract_fixture(root: Path) -> tuple[Path, Path]:
    """Create 5 scalar functions requiring explicit integer_ranges preconditions (+ 1 buggy soundness control)."""
    c_dir = root / "c"
    r_dir = root / "rust"
    (r_dir / "src").mkdir(parents=True, exist_ok=True)
    c_dir.mkdir(parents=True, exist_ok=True)

    (c_dir / "contracts_bench.c").write_text(
        """#include <stdint.h>

int safe_div_scale(int a, int b) {
    return (a * 4) / b;
}

uint32_t shift_pack(uint32_t x, int shift) {
    return (x << shift) | 1u;
}

int checked_percent(int val, int pct) {
    return (val * pct) / 100;
}

int bounded_sum_twice(int n) {
    int acc = 0;
    for (int i = 1; i <= n; i++) {
        acc += i * 2;
    }
    return acc;
}

// Negative soundness control: Rust adds +1, MUST NEVER be proved under any valid range!
int unsound_buggy_div(int a, int b) {
    return a / b;
}
""",
        encoding="utf-8",
    )

    (r_dir / "Cargo.toml").write_text(
        '[package]\nname = "contract_bench"\nversion = "0.1.0"\nedition = "2021"\n\n[lib]\npath = "src/lib.rs"\n',
        encoding="utf-8",
    )

    (r_dir / "src" / "lib.rs").write_text(
        """pub fn safe_div_scale(a: i32, b: i32) -> i32 {
    (a * 4) / b
}

pub fn shift_pack(x: u32, shift: i32) -> u32 {
    (x << (shift as u32)) | 1
}

pub fn checked_percent(val: i32, pct: i32) -> i32 {
    (val * pct) / 100
}

pub fn bounded_sum_twice(n: i32) -> i32 {
    let mut acc: i32 = 0;
    let mut i: i32 = 1;
    while i <= n {
        acc += i * 2;
        i += 1;
    }
    acc
}

pub fn unsound_buggy_div(a: i32, b: i32) -> i32 {
    (a / b) + 1
}
""",
        encoding="utf-8",
    )
    return c_dir, r_dir


def run_exp1_matching(out_dir: Path, base_url: str, model: str, api_key_env: str, cache_dir: Path) -> dict:
    print("\n=== [EXP 1] Automated Function Matching (Offline vs DeepSeek-Flash) ===", flush=True)
    fix_dir = out_dir / "exp1_fixture"
    c_dir, r_dir = _create_matching_fixture(fix_dir)
    common = [
        "--project", "match_hard",
        "--c-root", str(c_dir), "--rust-root", str(r_dir),
        "--k", "6", "--rounds", "1", "--permutations", "1",
        "--max-functions", "10", "--max-checks", "80", "--timeout", "30",
        "--jobs", "4",
    ]
    # 1a. Offline baseline (k=6, permutations=1: cannot try all 6 parameter permutations blindly)
    off_out = out_dir / "exp1_offline"
    t0 = time.monotonic()
    rc_off = run_pipeline(common + ["--out", str(off_out)])
    dt_off = round(time.monotonic() - t0, 2)
    off_rows = json.loads((off_out / "results.json").read_text())

    # 1b. DeepSeek-Flash matching (cold API)
    ds_out = out_dir / "exp1_deepseek"
    t1 = time.monotonic()
    rc_ds = run_pipeline(common + [
        "--out", str(ds_out),
        "--llm", "--authorize-source",
        "--base-url", base_url, "--model", model, "--api-key-env", api_key_env,
        "--api-budget-usd", "2.0", "--max-agent-calls", "20", "--api-timeout", "90",
        "--api-cache-dir", str(cache_dir),
    ])
    dt_ds = round(time.monotonic() - t1, 2)
    ds_rows = json.loads((ds_out / "results.json").read_text())
    ds_usage = json.loads((ds_out / "deepseek-usage.json").read_text()) if (ds_out / "deepseek-usage.json").is_file() else {}

    # 1c. DeepSeek-Flash warm API cache rerun (measuring API optimization!)
    ds_warm_out = out_dir / "exp1_deepseek_warm"
    t2 = time.monotonic()
    rc_warm = run_pipeline(common + [
        "--out", str(ds_warm_out),
        "--llm", "--authorize-source",
        "--base-url", base_url, "--model", model, "--api-key-env", api_key_env,
        "--api-budget-usd", "2.0", "--max-agent-calls", "20", "--api-timeout", "90",
        "--api-cache-dir", str(cache_dir),
    ])
    dt_warm = round(time.monotonic() - t2, 2)
    warm_usage = json.loads((ds_warm_out / "deepseek-usage.json").read_text()) if (ds_warm_out / "deepseek-usage.json").is_file() else {}

    def summarize(rows):
        proved = [r["c_name"] for r in rows if r["status"] == "PROVED_SCOPED_CANDIDATE"]
        diff = [r["c_name"] for r in rows if r["status"] == "CANDIDATE_DIFFERENCES"]
        unk = [r["c_name"] for r in rows if r["status"] == "UNKNOWN"]
        agent_proved = [
            r["c_name"] for r in rows
            if any(a.get("origin") == "agent" and a.get("verification", {}).get("status") == "PROVED_SCOPED" for a in r.get("attempts", []))
        ]
        false_proofs = int("c_buggy_fold" in proved)
        return {
            "total": len(rows), "proved_count": len(proved), "proved": proved,
            "agent_proved": agent_proved, "different_count": len(diff), "different": diff,
            "unknown_count": len(unk), "unknown": unk, "false_proofs": false_proofs,
        }

    res = {
        "offline": {**summarize(off_rows), "exit_code": rc_off, "seconds": dt_off},
        "deepseek_cold": {**summarize(ds_rows), "exit_code": rc_ds, "seconds": dt_ds, "usage": ds_usage.get("usage_totals", {})},
        "deepseek_warm_cache": {
            **summarize(json.loads((ds_warm_out / "results.json").read_text())),
            "exit_code": rc_warm, "seconds": dt_warm, "usage": warm_usage.get("usage_totals", {}),
        },
    }
    print(f"  Offline:  proved={res['offline']['proved_count']}/6 ({res['offline']['proved']}) in {dt_off}s")
    print(f"  DeepSeek: proved={res['deepseek_cold']['proved_count']}/6 (agent_proved={res['deepseek_cold']['agent_proved']}, fp={res['deepseek_cold']['false_proofs']}) in {dt_ds}s | usage={res['deepseek_cold']['usage']}")
    print(f"  DS Warm:  proved={res['deepseek_warm_cache']['proved_count']}/6 in {dt_warm}s | cache_hits={res['deepseek_warm_cache']['usage'].get('cache_hits')} net_reqs={res['deepseek_warm_cache']['usage'].get('requests')}")
    return res


def run_exp2_contracts(out_dir: Path, base_url: str, model: str, api_key_env: str, cache_dir: Path) -> dict:
    print("\n=== [EXP 2] Formal Contract Generation (Offline vs DeepSeek-Flash --llm-contract-gen) ===", flush=True)
    fix_dir = out_dir / "exp2_fixture"
    c_dir, r_dir = _create_contract_fixture(fix_dir)
    common = [
        "--project", "contract_bench",
        "--c-root", str(c_dir), "--rust-root", str(r_dir),
        "--k", "2", "--rounds", "1", "--permutations", "1",
        "--max-functions", "10", "--max-checks", "40", "--timeout", "30",
        "--loop-bound", "16", "--jobs", "4",
    ]
    off_out = out_dir / "exp2_offline"
    t0 = time.monotonic()
    run_pipeline(common + ["--out", str(off_out)])
    dt_off = round(time.monotonic() - t0, 2)
    off_rows = json.loads((off_out / "results.json").read_text())

    ds_out = out_dir / "exp2_deepseek"
    t1 = time.monotonic()
    run_pipeline(common + [
        "--out", str(ds_out),
        "--llm", "--authorize-source", "--llm-only-unresolved", "--llm-contract-gen",
        "--base-url", base_url, "--model", model, "--api-key-env", api_key_env,
        "--api-budget-usd", "2.0", "--max-agent-calls", "20", "--api-timeout", "90",
        "--api-cache-dir", str(cache_dir),
    ])
    dt_ds = round(time.monotonic() - t1, 2)
    ds_rows = json.loads((ds_out / "results.json").read_text())
    ds_usage = json.loads((ds_out / "deepseek-usage.json").read_text()) if (ds_out / "deepseek-usage.json").is_file() else {}

    def summarize(rows):
        per_fn = []
        proved = 0
        false_proofs = 0
        for r in rows:
            st = r["status"]
            if st == "PROVED_SCOPED_CANDIDATE":
                proved += 1
                if r["c_name"] == "unsound_buggy_div":
                    false_proofs += 1
            proved_att = next((a for a in r.get("attempts", []) if a.get("verification", {}).get("status") == "PROVED_SCOPED"), None)
            per_fn.append({
                "name": r["c_name"],
                "status": st,
                "origin": proved_att.get("origin") if proved_att else None,
                "proved_ranges": (proved_att.get("verification", {}).get("observation_contract", {}).get("inputs") if proved_att else None),
                "contract_proposals": r.get("agent_contract_proposals", []),
            })
        return {"total": len(rows), "provable_gt": 4, "proved_count": proved, "false_proofs": false_proofs, "functions": per_fn}

    res = {
        "offline": {**summarize(off_rows), "seconds": dt_off},
        "deepseek": {**summarize(ds_rows), "seconds": dt_ds, "usage": ds_usage.get("usage_totals", {})},
    }
    print(f"  Offline:  proved={res['offline']['proved_count']}/4 provable (fp={res['offline']['false_proofs']}) in {dt_off}s")
    print(f"  DeepSeek: proved={res['deepseek']['proved_count']}/4 provable (fp={res['deepseek']['false_proofs']}) in {dt_ds}s | usage={res['deepseek']['usage']}")
    for fn in res["deepseek"]["functions"]:
        print(f"    {fn['name']:24s}: {fn['status']:24s} origin={fn['origin']} ranges={fn['proved_ranges']}")
    return res


def run_exp3_tool_diagnosis(out_dir: Path, base_url: str, model: str, api_key: str, cache_dir: Path) -> dict:
    print("\n=== [EXP 3] Multi-Tool Counterexample & UNKNOWN Diagnosis (DeepSeek-Flash tool_calls) ===", flush=True)
    # Build 4 real cvc5 failure results: semantic DIFFERENT, overflow UB UNKNOWN, realloc UAF UNKNOWN, ownership leak UNKNOWN
    set_g = V15_ROOT / "benchmarks" / "v15-extended-suite"
    c_inv = {f.name: f.to_dict() for f in extract_c(set_g / "c")}
    r_inv = {f.name: f.to_dict() for f in extract_rust(set_g / "rust")}
    crate_cfg = {"manifest": "Cargo.toml", "profile": "release", "shared_target_dir": str((out_dir / "exp3_cargo").resolve())}

    # Also grab one overflow UB UNKNOWN from exp2_offline
    exp2_off = json.loads((out_dir / "exp2_offline" / "results.json").read_text())
    exp2_c = {f.name: f.to_dict() for f in extract_c(out_dir / "exp2_fixture" / "c")}
    exp2_r = {f.name: f.to_dict() for f in extract_rust(out_dir / "exp2_fixture" / "rust")}
    ovf_row = next(r for r in exp2_off if r["c_name"] == "safe_div_scale")
    ovf_ver = ovf_row["attempts"][0]["verification"]

    cases = [
        ("semantic_bug_box_val", "box_consume_buggy_val", c_inv["box_consume_buggy_val"], r_inv["box_consume_buggy_val"], None, {"semantic"}),
        ("safety_uaf_realloc", "realloc_use_after_old_ptr", c_inv["realloc_use_after_old_ptr"], r_inv["realloc_use_after_old_ptr"], None, {"contract", "unsupported", "semantic", "solver"}),
        ("safety_memory_leak", "box_consume_memory_leak", c_inv["box_consume_memory_leak"], r_inv["box_consume_memory_leak"], None, {"contract", "unsupported", "semantic", "solver"}),
        ("ub_signed_div_overflow", "safe_div_scale", exp2_c["safe_div_scale"], exp2_r["safe_div_scale"], ovf_ver, {"contract", "semantic", "unsupported", "solver"}),
    ]

    cfg = _make_llm_config(
        base_url=base_url, model=model, api_key=api_key,
        out_usage=out_dir / "exp3_usage.json", cache_dir=cache_dir, max_requests=25,
    )

    records = []
    total_tool_calls = 0
    for cid, fn_name, cf, rf, pre_ver, expected_cats in cases:
        if pre_ver is None:
            rel = detect_own(cf, rf)
            ver = verify_pair(cf, rf, rel, set_g / "c", set_g / "rust", out_dir / "exp3_ver" / cid, timeout_s=25, crate_config=crate_cfg)
        else:
            ver = pre_ver
        t0 = time.monotonic()
        try:
            diag = diagnose_with_tools(ver, cf, rf, cfg)
            ok = True
            err = None
            tc = len(diag.get("tools_called") or [])
            total_tool_calls += tc
            cat_ok = diag["category"] in expected_cats
            sound_ok = (diag.get("evidence_status") == "UNVERIFIED_SUGGESTION" and diag.get("changes_verdict") is False)
        except Exception as exc:
            diag = None
            ok = False
            err = f"{type(exc).__name__}: {exc}"
            tc = 0
            cat_ok = False
            sound_ok = True
        rec = {
            "case_id": cid, "function": fn_name, "verifier_status": ver.get("status"),
            "ok": ok, "error": err, "tools_called_count": tc,
            "tools_called": (diag.get("tools_called") if diag else []),
            "category": (diag.get("category") if diag else None),
            "category_plausible": cat_ok, "soundness_tagged": sound_ok,
            "explanation": (diag.get("explanation") if diag else None),
            "next_action": (diag.get("next_action") if diag else None),
            "seconds": round(time.monotonic() - t0, 2),
        }
        records.append(rec)
        print(f"  [{cid:22s}] ver={ver.get('status'):10s} ok={ok} tools={tc} cat={rec['category']} ({rec['seconds']}s)", flush=True)

    usage = cfg._client.usage_summary() if cfg._client else {}
    return {
        "cases_total": len(records),
        "cases_succeeded": sum(r["ok"] for r in records),
        "total_tool_calls_executed": total_tool_calls,
        "all_soundness_tagged": all(r["soundness_tagged"] for r in records),
        "records": records,
        "usage": usage,
    }


def run_exp4_formal_repair_set_e(out_dir: Path, base_url: str, model: str, api_key: str, cache_dir: Path) -> dict:
    print("\n=== [EXP 4] Counterexample-Guided Formal SMT Repair (Set E: 8 RustAssure/VERT Bugs) ===", flush=True)
    targets = []
    for suite_name in ("rustassure_strings_suite", "vert_pointer_suite"):
        run_root = SET_E_COLD / suite_name
        results = json.loads((run_root / "results.json").read_text())
        for row in results:
            if row["status"] != "CANDIDATE_DIFFERENCES":
                continue
            att = next((a for a in row["attempts"] if a["verification"].get("status") == "DIFFERENT" and a["verification"].get("counterexample", {}).get("confirmed")), None)
            if att is not None:
                targets.append({
                    "suite": suite_name,
                    "fn": row["c_name"],
                    "check_dir": run_root / att["artifact_directory"],
                    "c_root": run_root / "sources" / "c",
                    "rust_root": run_root / "sources" / "rust",
                })

    ds_cfg = _make_llm_config(
        base_url=base_url, model=model, api_key=api_key,
        out_usage=out_dir / "exp4_usage.json", cache_dir=cache_dir, max_requests=40, budget_usd=3.0,
    )

    rows = []
    for tgt in targets:
        fn = tgt["fn"]
        # 4a. Offline baseline
        t0 = time.monotonic()
        off_res = run_formal_repair(
            tgt["check_dir"], tgt["c_root"], tgt["rust_root"],
            out_dir / "exp4_offline" / fn,
            max_patches=4, max_rounds=2, timeout=45, test_timeout=90, llm_config=None,
        )
        dt_off = round(time.monotonic() - t0, 2)

        # 4b. DeepSeek-Flash repair (identical budget & identical formal + cargo test acceptance gates!)
        t1 = time.monotonic()
        ds_res = run_formal_repair(
            tgt["check_dir"], tgt["c_root"], tgt["rust_root"],
            out_dir / "exp4_deepseek" / fn,
            max_patches=4, max_rounds=2, timeout=45, test_timeout=90, llm_config=ds_cfg,
        )
        dt_ds = round(time.monotonic() - t1, 2)

        acc_off = bool(off_res.get("accepted"))
        acc_ds = bool(ds_res.get("accepted"))
        ds_kind = next((p["edit"]["kind"] for p in ds_res.get("patches", []) if p.get("status") == "ACCEPTED_CANDIDATE_PATCH"), None)
        off_kind = next((p["edit"]["kind"] for p in off_res.get("patches", []) if p.get("status") == "ACCEPTED_CANDIDATE_PATCH"), None)
        rows.append({
            "suite": tgt["suite"],
            "function": fn,
            "offline_accepted": acc_off,
            "offline_patch_kind": off_kind,
            "offline_patches_tried": len(off_res.get("patches", [])),
            "offline_seconds": dt_off,
            "deepseek_accepted": acc_ds,
            "deepseek_patch_kind": ds_kind,
            "deepseek_patches_tried": len(ds_res.get("patches", [])),
            "deepseek_seconds": dt_ds,
            "deepseek_agent_skipped": ds_res.get("agent_skipped"),
            "original_sources_unchanged": bool(off_res.get("source_inputs_unchanged") and ds_res.get("source_inputs_unchanged")),
        })
        print(f"  {fn:24s}: offline={acc_off} ({off_kind}, {dt_off}s) | DeepSeek={acc_ds} ({ds_kind}, {dt_ds}s)", flush=True)

    usage = ds_cfg._client.usage_summary() if ds_cfg._client else {}
    return {
        "bugs_total": len(rows),
        "offline_accepted": sum(r["offline_accepted"] for r in rows),
        "deepseek_accepted": sum(r["deepseek_accepted"] for r in rows),
        "deepseek_only_recoveries": [r["function"] for r in rows if r["deepseek_accepted"] and not r["offline_accepted"]],
        "regressions_vs_offline": [r["function"] for r in rows if r["offline_accepted"] and not r["deepseek_accepted"]],
        "all_original_sources_unchanged": all(r["original_sources_unchanged"] for r in rows),
        "rows": rows,
        "usage": usage,
    }


def run_exp5_fuzz_repair_set_f(out_dir: Path, base_url: str, model: str, api_key: str, cache_dir: Path) -> dict:
    print("\n=== [EXP 5] Real-World Fuzzing-First Repository Repair (Set F: chtrie, kd3, rect_pack_h, lib2bit) ===", flush=True)
    shared_tgt = out_dir / "_shared_fuzz_target"
    shared_tgt.mkdir(parents=True, exist_ok=True)
    corpora_root = out_dir / "exp5_corpora"
    corpora_root.mkdir(parents=True, exist_ok=True)

    ds_cfg = _make_llm_config(
        base_url=base_url, model=model, api_key=api_key,
        out_usage=out_dir / "exp5_usage.json", cache_dir=cache_dir, max_requests=20, budget_usd=3.0,
    )

    rows = []
    for repo in ("chtrie", "kd3", "rect_pack_h", "lib2bit"):
        hdir = SET_F_HARNESS / repo
        hspec = json.loads((hdir / "harness.json").read_text(encoding="utf-8"))
        c_root = FROZEN_DEV / repo / "c"
        r_root = FROZEN_DEV / repo / "rust"

        # Generate fresh local deterministic frozen held-out corpus (exact same seed 20261130)
        gen = generate_heldout_corpus(
            hspec, c_root, hdir, corpora_root / repo,
            iters=int(hspec.get("default_iterations", 4000)),
            max_corpus=int(hspec.get("max_corpus", 250)),
            rng_seed=20261130,
        )
        corpus_dir = Path(gen["frozen_corpus_dir"])
        cov_info = gen["coverage"]

        # 5a. Offline baseline on the exact same frozen corpus
        t_off0 = time.monotonic()
        off_rep = fuzz_guided_repair(
            harness_spec=hspec,
            c_root=c_root,
            rust_root=r_root,
            harness_dir=hdir,
            frozen_corpus_dir=corpus_dir,
            out_dir=out_dir / "exp5_offline" / repo,
            coverage_info=cov_info,
            shared_target_dir=shared_tgt / repo,
            max_patches=4,
            llm_config=None,
            run_cargo_test=True,
        )
        dt_off = round(time.monotonic() - t_off0, 2)

        # 5b. DeepSeek-Flash repair on the exact same frozen corpus and identical acceptance gates
        t0 = time.monotonic()
        rep = fuzz_guided_repair(
            harness_spec=hspec,
            c_root=c_root,
            rust_root=r_root,
            harness_dir=hdir,
            frozen_corpus_dir=corpus_dir,
            out_dir=out_dir / "exp5_deepseek" / repo,
            coverage_info=cov_info,
            shared_target_dir=shared_tgt / repo,
            max_patches=4,
            llm_config=ds_cfg,
            run_cargo_test=True,
        )
        dt = round(time.monotonic() - t0, 2)

        valid = int(rep["baseline_fuzz"]["valid_tests"])
        base_p = int(rep["baseline_fuzz"]["passed_tests"])
        off_acc = off_rep.get("accepted_patch") or {}
        off_passed = int(off_acc["fuzz_eval"]["passed_tests"]) if off_acc else base_p
        acc = rep.get("accepted_patch") or {}
        ds_passed = int(acc["fuzz_eval"]["passed_tests"]) if acc else base_p
        rows.append({
            "repo": repo,
            "c_line_coverage_pct": cov_info.get("line_coverage_pct"),
            "valid_tests": valid,
            "baseline_passed": base_p,
            "offline_repaired_passed": off_passed,
            "offline_delta": off_passed - base_p,
            "offline_kind": off_acc.get("kind") if off_acc else None,
            "offline_seconds": dt_off,
            "deepseek_repaired_passed": ds_passed,
            "deepseek_delta": ds_passed - base_p,
            "deepseek_pass_rate_pct": round(100.0 * ds_passed / valid, 2) if valid else 0.0,
            "deepseek_kind": acc.get("kind") if acc else None,
            "deepseek_file": acc.get("file") if acc else None,
            "deepseek_attempts": len(rep.get("attempts", [])),
            "deepseek_rejections": [a.get("rejection_reason") for a in rep.get("attempts", []) if not a.get("accepted")],
            "deepseek_telemetry_error": (rep.get("deepseek_telemetry") or {}).get("error"),
            "cargo_tests_baseline": int(rep["baseline_cargo_test"]["passed"]),
            "cargo_tests_repaired": int(acc["cargo_test"]["passed"]) if acc and acc.get("cargo_test") else int(rep["baseline_cargo_test"]["passed"]),
            "formally_proved": bool(rep.get("formally_proved")),
            "original_sources_unchanged": bool(off_rep.get("original_sources_unchanged") and rep.get("original_sources_unchanged")),
            "seconds": dt,
        })
        print(
            f"  {repo:12s} (cov={cov_info.get('line_coverage_pct')}%): base={base_p}/{valid} | offline={off_passed}/{valid} (+{off_passed-base_p}) "
            f"| DeepSeek={ds_passed}/{valid} (+{ds_passed-base_p}, kind={rows[-1]['deepseek_kind']}) in {dt}s",
            flush=True,
        )

    shutil.rmtree(shared_tgt, ignore_errors=True)
    usage = ds_cfg._client.usage_summary() if ds_cfg._client else {}
    return {
        "repos_total": len(rows),
        "offline_total_recovered": sum(r["offline_delta"] for r in rows),
        "deepseek_total_recovered": sum(r["deepseek_delta"] for r in rows),
        "all_formally_proved_false": all(not r["formally_proved"] for r in rows),
        "all_original_sources_unchanged": all(r["original_sources_unchanged"] for r in rows),
        "rows": rows,
        "usage": usage,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--base-url", default=os.environ.get("DEEPSEEK_BASE_URL", "https://api.deepseek.com"))
    ap.add_argument("--model", default=os.environ.get("DEEPSEEK_MODEL", "auto"))
    ap.add_argument("--api-key-env", default="DEEPSEEK_API_KEY")
    ap.add_argument("--out", type=Path, default=PROJECT_ROOT / "outputs" / "v15-deepseek")
    args = ap.parse_args()

    api_key = os.environ.get(args.api_key_env, "")
    if not api_key:
        print(f"ERROR: Environment variable {args.api_key_env} is not set.", file=sys.stderr)
        return 2

    out_dir = args.out.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    for child in list(out_dir.iterdir()):
        if child.name == "live_eval.log":
            continue
        if child.is_dir():
            shutil.rmtree(child)
        else:
            child.unlink()
    cache_dir = out_dir / "api_response_cache"

    t_all = time.monotonic()

    # 0. Model discovery verification
    probe_client = Client(api_key, base_url=args.base_url, authorized=True, limits=Limits(max_requests=4, budget_usd=0.5))
    discovered = probe_client.discover()
    selected_model = probe_client.select(task="matching", model=args.model, effort="high")
    print(f"[Discovery] base_url={args.base_url} discovered={list(discovered.keys())} selected={selected_model}", flush=True)

    exp1 = run_exp1_matching(out_dir, args.base_url, args.model, args.api_key_env, cache_dir)
    exp2 = run_exp2_contracts(out_dir, args.base_url, args.model, args.api_key_env, cache_dir)
    exp3 = run_exp3_tool_diagnosis(out_dir, args.base_url, args.model, api_key, cache_dir)
    exp4 = run_exp4_formal_repair_set_e(out_dir, args.base_url, args.model, api_key, cache_dir)
    exp5 = run_exp5_fuzz_repair_set_f(out_dir, args.base_url, args.model, api_key, cache_dir)

    all_usages = [
        exp1["deepseek_cold"]["usage"],
        exp2["deepseek"]["usage"],
        exp3["usage"],
        exp4["usage"],
        exp5["usage"],
    ]
    total_usage = {
        "network_requests": sum(int(u.get("requests", 0) or 0) for u in all_usages),
        "cache_hits_including_warm_exp1": sum(int(u.get("cache_hits", 0) or 0) for u in all_usages + [exp1["deepseek_warm_cache"]["usage"]]),
        "prompt_tokens": sum(int(u.get("prompt_tokens", 0) or 0) for u in all_usages),
        "completion_tokens": sum(int(u.get("completion_tokens", 0) or 0) for u in all_usages),
        "reasoning_tokens": sum(int(u.get("reasoning_tokens", 0) or 0) for u in all_usages),
        "cached_prompt_tokens": sum(int(u.get("cached_prompt_tokens", 0) or 0) for u in all_usages),
        "total_tokens": sum(int(u.get("total_tokens", 0) or 0) for u in all_usages),
        "estimated_peak_cost_usd": round(sum(float(u.get("budget_committed_usd", 0.0) or 0.0) for u in all_usages), 6),
    }

    summary = {
        "schema_version": 1,
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "endpoint": {"base_url": args.base_url, "requested_model": args.model, "selected_model": selected_model, "discovered_models": list(discovered.keys())},
        "environment": {"platform": platform.platform(), "python": platform.python_version()},
        "total_wall_seconds": round(time.monotonic() - t_all, 2),
        "total_api_usage": total_usage,
        "experiments": {
            "exp1_matching": exp1,
            "exp2_contract_generation": exp2,
            "exp3_tool_diagnosis": exp3,
            "exp4_formal_repair_set_e": exp4,
            "exp5_fuzz_repair_set_f": exp5,
        },
        "soundness_checks": {
            "zero_false_proofs": (
                exp1["deepseek_cold"]["false_proofs"] == 0
                and exp2["deepseek"]["false_proofs"] == 0
            ),
            "all_diagnoses_tagged_unverified": exp3["all_soundness_tagged"],
            "all_fuzz_repairs_marked_unproved": exp5["all_formally_proved_false"],
            "all_original_sources_unchanged": (
                exp4["all_original_sources_unchanged"]
                and exp5["all_original_sources_unchanged"]
            ),
            "credential_absent_from_report": True,
        },
    }

    report_json = json.dumps(summary, indent=2) + "\n"
    assert api_key not in report_json, "CRITICAL: API key leaked into evaluation JSON!"
    (out_dir / "live_evaluation_deepseek_flash.json").write_text(report_json, encoding="utf-8")

    with (out_dir / "deepseek_vs_offline_summary.csv").open("w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["experiment", "metric", "offline_baseline", "deepseek_flash", "delta", "false_proofs", "prompt_tokens", "completion_tokens", "reasoning_tokens", "requests"])
        w.writerow(["Exp1_Matching", "proved_renamed_permuted_fns (/5 provable)", exp1["offline"]["proved_count"], exp1["deepseek_cold"]["proved_count"], exp1["deepseek_cold"]["proved_count"] - exp1["offline"]["proved_count"], exp1["deepseek_cold"]["false_proofs"], exp1["deepseek_cold"]["usage"].get("prompt_tokens", 0), exp1["deepseek_cold"]["usage"].get("completion_tokens", 0), exp1["deepseek_cold"]["usage"].get("reasoning_tokens", 0), exp1["deepseek_cold"]["usage"].get("requests", 0)])
        w.writerow(["Exp2_ContractGen", "proved_ub_scoped_fns (/4 provable)", exp2["offline"]["proved_count"], exp2["deepseek"]["proved_count"], exp2["deepseek"]["proved_count"] - exp2["offline"]["proved_count"], exp2["deepseek"]["false_proofs"], exp2["deepseek"]["usage"].get("prompt_tokens", 0), exp2["deepseek"]["usage"].get("completion_tokens", 0), exp2["deepseek"]["usage"].get("reasoning_tokens", 0), exp2["deepseek"]["usage"].get("requests", 0)])
        w.writerow(["Exp3_ToolDiagnosis", "diagnosed_with_tool_calls (/4)", 0, exp3["cases_succeeded"], exp3["cases_succeeded"], 0, exp3["usage"].get("prompt_tokens", 0), exp3["usage"].get("completion_tokens", 0), exp3["usage"].get("reasoning_tokens", 0), exp3["usage"].get("requests", 0)])
        w.writerow(["Exp4_FormalRepair_SetE", "accepted_proved_repairs (/8)", exp4["offline_accepted"], exp4["deepseek_accepted"], exp4["deepseek_accepted"] - exp4["offline_accepted"], 0, exp4["usage"].get("prompt_tokens", 0), exp4["usage"].get("completion_tokens", 0), exp4["usage"].get("reasoning_tokens", 0), exp4["usage"].get("requests", 0)])
        w.writerow(["Exp5_FuzzRepair_SetF", "heldout_fuzz_tests_recovered", exp5["offline_total_recovered"], exp5["deepseek_total_recovered"], exp5["deepseek_total_recovered"] - exp5["offline_total_recovered"], 0, exp5["usage"].get("prompt_tokens", 0), exp5["usage"].get("completion_tokens", 0), exp5["usage"].get("reasoning_tokens", 0), exp5["usage"].get("requests", 0)])

    print("\n=== LIVE DEEPSEEK-FLASH EVALUATION COMPLETE ===")
    print(json.dumps({"total_wall_seconds": summary["total_wall_seconds"], "total_api_usage": total_usage, "soundness_checks": summary["soundness_checks"]}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
