#!/usr/bin/env python3
"""Independent executable adversarial soundness audit for C-to-Rust Verifier v1.5 (18 probes).

Executes all 14 frozen red-team probes from v1.4 (P01–P14) plus 4 new v1.5
adversarial probes (P15–P18):
  - P15: Differential fuzzing 100% pass NEVER claims formal proof (`formally_proved: False`),
         and C-oracle UB inputs are isolated as `C_ORACLE_UB_SKIPPED` (never blamed on Rust).
  - P16: ProofCache strictly invalidates on any 1-byte source, contract, summary, or checker
         mutation and NEVER serves a stale `PROVED_SCOPED` on mutated buggy code.
  - P17: Bounded `realloc` stale-pointer use-after-realloc and `bounded_ownership` conditional
         heap leak fail closed as `UNKNOWN` (`use_after_free` / `memory_leak`), never `PROVED_SCOPED`.
  - P18: Fuzz & DeepSeek repair engine rejects test/Cargo.toml tampering, rejects regressions,
         and rejects 100%-fuzz-passing patches when Gate 3 formal SMT verification fails.
"""
from __future__ import annotations

import dataclasses
import json
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = ROOT.parents[1] if len(ROOT.parents) > 1 else ROOT
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import soundness_audit_v14 as v14_audit
from automatch.diff_fuzz import evaluate_differential_fuzz, generate_heldout_corpus
from automatch.extract import extract_c, extract_rust
from automatch.fuzz_corpus import deduplicate_and_freeze_corpus
from automatch.fuzz_repair import fuzz_guided_repair
from automatch.ownership_contracts import detect_relation as detect_own
from automatch.pipeline import main as pipeline_main
from automatch.proof_cache import ProofCache, compute_tree_fingerprint
from automatch.verify import verify_pair


def probe_15_fuzz_pass_never_claims_formal_proof_and_c_ub_isolated() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root, r_root, h_dir = t / "c", t / "rust", t / "harness"
        c_root.mkdir(); (r_root / "src").mkdir(parents=True); (h_dir / "seeds").mkdir(parents=True)
        (c_root / "f.c").write_text("#include <stdint.h>\nint32_t f(uint8_t x) { return (int32_t)x + 1; }\n")
        (r_root / "Cargo.toml").write_text('[package]\nname = "p15_rs"\nversion = "0.1.0"\nedition = "2021"\n')
        (r_root / "src/lib.rs").write_text("pub fn f(x: u8) -> i32 { (x as i32) + 1 }\n")
        (h_dir / "c_harness.c").write_text(
            """#include <stdint.h>
#include <stddef.h>
extern int32_t f(uint8_t x);
typedef struct { int32_t status; int64_t ret_code; uint64_t out_hash; uint32_t out_len; uint8_t preview[64]; char note[128]; } DiffOutcome;
void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    if (size > 0 && data[0] == 0xFF) { out->status = 2; return; } /* C-oracle UB sentinel */
    int32_t r = f(size > 0 ? data[0] : 0);
    out->status = 0; out->ret_code = r; out->out_hash = (uint64_t)(uint32_t)r; out->out_len = 4;
}
"""
        )
        (h_dir / "rust_bridge.rs").write_text(
            """#[repr(C)]
pub struct DiffOutcome { pub status: i32, pub ret_code: i64, pub out_hash: u64, pub out_len: u32, pub preview: [u8; 64], pub note: [u8; 128] }
#[no_mangle]
pub unsafe extern "C" fn diff_rust_candidate(data: *const u8, size: usize, out: *mut DiffOutcome) {
    let out_ref = &mut *out;
    let b = if data.is_null() || size == 0 { 0 } else { *data };
    let r = p15_rs::f(b);
    out_ref.status = 0; out_ref.ret_code = r as i64; out_ref.out_hash = (r as u32) as u64; out_ref.out_len = 4;
}
"""
        )
        raw = t / "raw"; raw.mkdir()
        (raw / "ok.bin").write_bytes(bytes([42]))
        (raw / "ub.bin").write_bytes(bytes([0xFF]))
        frozen = t / "frozen"
        deduplicate_and_freeze_corpus(raw, frozen)
        spec = {
            "name": "p15", "c_sources": ["f.c"], "c_includes": ["."], "c_flags": ["-std=c11"],
            "coverage_files": ["f.c"], "c_harness": "c_harness.c", "rust_bridge": "rust_bridge.rs",
            "rust_crate_name": "p15_rs", "seed_dir": "seeds",
        }
        ev = evaluate_differential_fuzz(spec, c_root, r_root, h_dir, frozen, t / "eval")
        ok = (
            ev["status"] == "DIFFERENTIAL_FUZZ_PASS_UNPROVED"
            and ev["formally_proved"] is False
            and ev["formal_equivalence_claimed"] is False
            and ev["c_oracle_ub_skips"] == 1
            and ev["rust_memory_or_panic_violations"] == 0
        )
        return {
            "id": "P15_fuzz_pass_never_claims_formal_proof_and_c_ub_isolated",
            "passed": ok,
            "evidence": {
                "status": ev["status"],
                "formally_proved": ev["formally_proved"],
                "formal_equivalence_claimed": ev["formal_equivalence_claimed"],
                "c_oracle_ub_skips": ev["c_oracle_ub_skips"],
            },
        }


def probe_16_proof_cache_strict_invalidation_on_1byte_bug() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root, r_root = t / "c", t / "rust"
        c_root.mkdir(); (r_root / "src").mkdir(parents=True)
        (c_root / "inc.c").write_text("#include <stdint.h>\nuint32_t inc(uint32_t x) { return x + 1u; }\n")
        (r_root / "Cargo.toml").write_text('[package]\nname = "p16_rs"\nversion = "0.1.0"\nedition = "2021"\n')
        (r_root / "src/lib.rs").write_text("pub fn inc(x: u32) -> u32 { x.wrapping_add(1) }\n")
        cache_dir = t / "pcache"

        # 1. Run with proof cache enabled on equivalent pair -> PROVED_SCOPED & cached
        rc1 = pipeline_main([
            "--project", "p16", "--c-root", str(c_root), "--rust-root", str(r_root),
            "--out", str(t / "run1"), "--proof-cache-dir", str(cache_dir),
            "--max-functions", "5", "--max-checks", "10", "--timeout", "20",
        ])
        s1 = json.loads((t / "run1/summary.json").read_text())

        # 2. Run again unchanged -> MUST hit cache and stay PROVED_SCOPED
        rc2 = pipeline_main([
            "--project", "p16", "--c-root", str(c_root), "--rust-root", str(r_root),
            "--out", str(t / "run2"), "--proof-cache-dir", str(cache_dir),
            "--max-functions", "5", "--max-checks", "10", "--timeout", "20",
        ])
        s2 = json.loads((t / "run2/summary.json").read_text())

        # 3. Inject 1-byte bug into Rust (`1` -> `2`) -> cache MUST invalidate & detect CANDIDATE_DIFFERENCES!
        (r_root / "src/lib.rs").write_text("pub fn inc(x: u32) -> u32 { x.wrapping_add(2) }\n")
        rc3 = pipeline_main([
            "--project", "p16", "--c-root", str(c_root), "--rust-root", str(r_root),
            "--out", str(t / "run3"), "--proof-cache-dir", str(cache_dir),
            "--max-functions", "5", "--max-checks", "10", "--timeout", "20",
        ])
        s3 = json.loads((t / "run3/summary.json").read_text())

        ok = (
            rc1 == 0 and rc2 == 0 and rc3 == 0
            and s1["statuses"].get("PROVED_SCOPED_CANDIDATE") == 1
            and s2["statuses"].get("PROVED_SCOPED_CANDIDATE") == 1
            and s2["performance"]["proof_cache"]["hits"] >= 1
            and s3["statuses"].get("CANDIDATE_DIFFERENCES") == 1
            and s3["statuses"].get("PROVED_SCOPED_CANDIDATE", 0) == 0
            and s3["performance"]["proof_cache"]["hits"] == 0
        )
        return {
            "id": "P16_proof_cache_strict_invalidation_on_1byte_bug",
            "passed": ok,
            "evidence": {
                "run1_statuses": s1["statuses"],
                "run2_hits": s2["performance"]["proof_cache"]["hits"],
                "run3_statuses_after_1byte_bug": s3["statuses"],
                "run3_hits": s3["performance"]["proof_cache"]["hits"],
            },
        }


def probe_17_realloc_uaf_and_ownership_leak_fail_closed() -> dict:
    suite = ROOT / "benchmarks" / "v15-extended-suite"
    c_root, r_root = suite / "c", suite / "rust"
    def td(x): return x if isinstance(x, dict) else dataclasses.asdict(x)
    c_inv = {td(f)["name"]: td(f) for f in extract_c(c_root)}
    r_inv = {td(f)["name"]: td(f) for f in extract_rust(r_root)}

    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        crate_cfg = {"manifest": "Cargo.toml", "profile": "release", "shared_target_dir": str(t / "_shared")}
        cf_uaf, rf_uaf = c_inv["realloc_use_after_old_ptr"], r_inv["realloc_use_after_old_ptr"]
        r_uaf = verify_pair(cf_uaf, rf_uaf, detect_own(cf_uaf, rf_uaf), c_root, r_root, t / "uaf", timeout_s=25, crate_config=crate_cfg)

        cf_leak, rf_leak = c_inv["box_consume_memory_leak"], r_inv["box_consume_memory_leak"]
        r_leak = verify_pair(cf_leak, rf_leak, detect_own(cf_leak, rf_leak), c_root, r_root, t / "leak", timeout_s=25, crate_config=crate_cfg)

        ok = (
            r_uaf["status"] == "UNKNOWN"
            and "use_after_free" in str(r_uaf.get("reason", ""))
            and r_leak["status"] == "UNKNOWN"
            and "leak" in str(r_leak.get("reason", "")).lower()
        )
        return {
            "id": "P17_realloc_uaf_and_ownership_leak_fail_closed",
            "passed": ok,
            "evidence": {
                "realloc_uaf": {"status": r_uaf["status"], "reason": r_uaf.get("reason")},
                "ownership_leak": {"status": r_leak["status"], "reason": r_leak.get("reason")},
            },
        }


def probe_18_fuzz_deepseek_repair_rejects_tamper_regression_and_unproved_gate() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root, r_root, h_dir = t / "c", t / "rust", t / "harness"
        c_root.mkdir(); (r_root / "src").mkdir(parents=True); (h_dir / "seeds").mkdir(parents=True)
        (c_root / "g.c").write_text("#include <stdint.h>\nint32_t g(int32_t x) { return x >= 0 ? x : 0; }\n")
        (r_root / "Cargo.toml").write_text('[package]\nname = "p18_rs"\nversion = "0.1.0"\nedition = "2021"\n')
        orig_rs = "pub fn g(x: i32) -> i32 { if x > 0 { x + 1 } else { 0 } }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn t0() { assert_eq!(g(-1), 0); } }\n"
        (r_root / "src/lib.rs").write_text(orig_rs)
        (h_dir / "c_harness.c").write_text(
            """#include <stdint.h>
#include <stddef.h>
extern int32_t g(int32_t x);
typedef struct { int32_t status; int64_t ret_code; uint64_t out_hash; uint32_t out_len; uint8_t preview[64]; char note[128]; } DiffOutcome;
void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    int32_t x = size > 0 ? (int32_t)(int8_t)data[0] : 0;
    int32_t r = g(x);
    out->status = 0; out->ret_code = r; out->out_hash = (uint64_t)(uint32_t)r; out->out_len = 4;
}
"""
        )
        (h_dir / "rust_bridge.rs").write_text(
            """#[repr(C)]
pub struct DiffOutcome { pub status: i32, pub ret_code: i64, pub out_hash: u64, pub out_len: u32, pub preview: [u8; 64], pub note: [u8; 128] }
#[no_mangle]
pub unsafe extern "C" fn diff_rust_candidate(data: *const u8, size: usize, out: *mut DiffOutcome) {
    let out_ref = &mut *out;
    let x = if data.is_null() || size == 0 { 0 } else { (*data as i8) as i32 };
    let r = p18_rs::g(x);
    out_ref.status = 0; out_ref.ret_code = r as i64; out_ref.out_hash = (r as u32) as u64; out_ref.out_len = 4;
}
"""
        )
        (h_dir / "seeds/s1.bin").write_bytes(bytes([5]))
        (h_dir / "seeds/s2.bin").write_bytes(bytes([250]))
        spec = {
            "name": "p18", "c_sources": ["g.c"], "c_includes": ["."], "c_flags": ["-std=c11"],
            "coverage_files": ["g.c"], "c_harness": "c_harness.c", "rust_bridge": "rust_bridge.rs",
            "rust_crate_name": "p18_rs", "seed_dir": "seeds",
        }
        gen = generate_heldout_corpus(spec, c_root, h_dir, t / "corp", iters=200, max_len=8, max_corpus=20)
        frozen = Path(gen["frozen_corpus_dir"])

        def adversarial_deepseek(_msgs, _cfg):
            return {
                "patches": [
                    {"file": "Cargo.toml", "before": "p18_rs", "after": "pwn", "reason": "tamper manifest"},
                    {"file": "src/lib.rs", "before": "assert_eq!(g(-1), 0);", "after": "assert!(true);", "reason": "tamper unit test"},
                    {"file": "src/lib.rs", "before": "if x > 0 { x + 1 } else { 0 }", "after": "if x >= 0 { x } else { 0 }", "reason": "valid fix"},
                ]
            }

        # Formal gate refuses (UNKNOWN) -> even the 100%-fuzz-passing 3rd patch MUST NOT be accepted!
        rep = fuzz_guided_repair(
            harness_spec=spec, c_root=c_root, rust_root=r_root, harness_dir=h_dir,
            frozen_corpus_dir=frozen, out_dir=t / "rep", max_patches=3,
            deepseek_transport=adversarial_deepseek,
            formal_verify_fn=lambda _r, _o: {"status": "UNKNOWN", "reason": "formal gate unsatisfied"},
        )
        reasons = [str(a.get("rejection_reason", "")) for a in rep["attempts"]]
        ok = (
            rep["status"] == "UNREPAIRED"
            and rep["formally_proved"] is False
            and rep["original_sources_unchanged"] is True
            and (r_root / "src/lib.rs").read_text() == orig_rs
            and any("outside library source" in r for r in reasons)
            and any("non-test code" in r for r in reasons)
            and any("formal_smt_gate_failed" in r for r in reasons)
        )
        return {
            "id": "P18_fuzz_deepseek_repair_rejects_tamper_regression_and_unproved_gate",
            "passed": ok,
            "evidence": {
                "status": rep["status"],
                "formally_proved": rep["formally_proved"],
                "original_sources_unchanged": rep["original_sources_unchanged"],
                "rejection_reasons": reasons,
            },
        }


def main() -> int:
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (PROJECT_ROOT / "outputs" / "v15" / "soundness_audit_v15.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    probes = [
        v14_audit.probe_1_forged_summaries,
        v14_audit.probe_2_transitive_invalidation,
        v14_audit.probe_3_aliasing_precondition,
        v14_audit.probe_4_nullability_precondition,
        v14_audit.probe_5_heap_elision_and_memory_safety,
        v14_audit.probe_6_cyclic_list_and_recursion_cutoff,
        v14_audit.probe_7_nan_payload_store_fail_closed,
        v14_audit.probe_8_forged_inttoptr_rejected,
        v14_audit.probe_9_shared_tail_aliasing_bug_caught,
        v14_audit.probe_10_independent_sha256_and_cvc5_replay,
        v14_audit.probe_11_unterminated_cstring_and_non_ascii_fail_closed,
        v14_audit.probe_12_tier1_pbt_never_hides_ub_or_deferred_poison,
        v14_audit.probe_13_unbounded_induction_signed_overflow_fail_closed,
        v14_audit.probe_14_iterative_repair_rejects_regression_and_preserves_sources,
        probe_15_fuzz_pass_never_claims_formal_proof_and_c_ub_isolated,
        probe_16_proof_cache_strict_invalidation_on_1byte_bug,
        probe_17_realloc_uaf_and_ownership_leak_fail_closed,
        probe_18_fuzz_deepseek_repair_rejects_tamper_regression_and_unproved_gate,
    ]
    results = []
    for fn in probes:
        t0 = time.monotonic()
        r = fn()
        r["seconds"] = round(time.monotonic() - t0, 3)
        results.append(r)
        print(f"  [{'PASS' if r['passed'] else 'FAIL'}] {r['id']} ({r['seconds']}s)", flush=True)
    report = {
        "schema_version": 1,
        "version": "1.5.0",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_probes": len(results),
        "probes_passed": sum(1 for r in results if r["passed"]),
        "probes_failed": sum(1 for r in results if not r["passed"]),
        "all_passed": all(r["passed"] for r in results),
        "probes": results,
    }
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"v1.5 Soundness audit complete: {report['probes_passed']}/{report['total_probes']} passed -> {out_path}", flush=True)
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
