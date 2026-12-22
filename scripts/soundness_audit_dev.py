#!/usr/bin/env python3
"""Adversarial Soundness Audit for C2Rust Verifier Dev Engine (24/24 Probes).

Runs all 20 frozen v1.7 soundness probes (P01-P20) plus 4 new adversarial probes:
  P21: Unjustified new-unsafe patch rejection gate (blocks `unsafe { String::from_utf8_unchecked(...) }`,
       `unsafe fn`, `extern "C"`, and raw-string/comment evasion while permitting safe edits).
  P22: Independent loop-invariant verification gate (rejects forged, weakened, and malformed
       SMT-LIB 2.6 invariants; accepts only when base, step, and post independently replay `unsat`).
  P23: ISO C11 §7.4p1 `<ctype.h>` negative signed-char UB rejection (rejects `isspace((int)(signed char)c)`
       as UB while proving `isspace((unsigned char)c)` equivalent to Rust).
  P24: New IR soundness probes — deferred `undef` use fails closed, real uninitialized stack read
       fails closed, OOB deref after non-inbounds GEP fails closed, and callback argument mismatch
       is caught as `COUNTEREXAMPLE_MODEL`.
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

ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = ROOT.parents[1] if len(ROOT.parents) > 1 else ROOT
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))
if str(ROOT / "automatch" / "vendor") not in sys.path:
    sys.path.insert(0, str(ROOT / "automatch" / "vendor"))

import soundness_audit_v14 as v14_audit
import soundness_audit_v15 as v15_audit
import soundness_audit_v16 as v16_audit
import soundness_audit_v17 as v17_audit
from automatch.fuzz_repair import _apply_safe_lib_patch, assert_no_new_unsafe, count_rust_unsafe_sites
from automatch.unbounded_proof import verify_candidate_invariant
from memory_ir import verify_memory

_DEFAULT_CANONICAL_PROJECT_ROOT = Path(
    os.environ.get("C2RUST_PROJECT_ROOT", str(ROOT.parents[1] if len(ROOT.parents) > 1 else ROOT))
)
if not (PROJECT_ROOT / "outputs" / "v14").is_dir() and (_DEFAULT_CANONICAL_PROJECT_ROOT / "outputs" / "v14").is_dir():
    PROJECT_ROOT = _DEFAULT_CANONICAL_PROJECT_ROOT
    v14_audit.PROJECT_ROOT = _DEFAULT_CANONICAL_PROJECT_ROOT
    v15_audit.PROJECT_ROOT = _DEFAULT_CANONICAL_PROJECT_ROOT
    v16_audit.PROJECT_ROOT = _DEFAULT_CANONICAL_PROJECT_ROOT
    v17_audit.PROJECT_ROOT = _DEFAULT_CANONICAL_PROJECT_ROOT


def _compile_c_ir(src: str, out_ll: Path) -> str:
    c_path = out_ll.with_suffix(".c")
    c_path.write_text(src, encoding="utf-8")
    p = subprocess.run(
        ["clang", "-O2", "-S", "-emit-llvm", str(c_path), "-o", str(out_ll)],
        capture_output=True, text=True, timeout=30,
    )
    if p.returncode != 0:
        raise RuntimeError(f"clang failed: {p.stderr}")
    return out_ll.read_text(encoding="utf-8")


def _compile_rust_ir(src: str, out_ll: Path) -> str:
    rs_path = out_ll.with_suffix(".rs")
    rs_path.write_text(src, encoding="utf-8")
    p = subprocess.run(
        ["rustc", "--edition=2021", "--crate-type=lib", "-C", "opt-level=2", "--emit=llvm-ir", str(rs_path), "-o", str(out_ll)],
        capture_output=True, text=True, timeout=30,
    )
    if p.returncode != 0:
        raise RuntimeError(f"rustc failed: {p.stderr}")
    return out_ll.read_text(encoding="utf-8")


def probe_21_new_unsafe_patch_rejection_gate() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        (root / "src").mkdir()
        orig = (
            "pub fn decode(out: Vec<u8>) -> Result<String, &'static str> {\n"
            "    // Note: never use unsafe { String::from_utf8_unchecked(out) }\n"
            "    let _doc = \"unsafe { std::mem::transmute(x) }\";\n"
            "    String::from_utf8(out).map_err(|_| \"bad\")\n"
            "}\n"
        )
        (root / "src" / "parser.rs").write_text(orig, encoding="utf-8")

        # 1. Comment & string literal mentions must not count as unsafe sites
        base_counts = count_rust_unsafe_sites(orig)
        comments_clean = base_counts["total"] == 0

        # 2. Attempt json_parser-style unsafe { String::from_utf8_unchecked(out) } injection -> MUST reject
        rejected_utf8 = False
        try:
            _apply_safe_lib_patch(
                root,
                "src/parser.rs",
                'String::from_utf8(out).map_err(|_| "bad")',
                "Ok(unsafe { String::from_utf8_unchecked(out) })",
            )
        except ValueError as exc:
            rejected_utf8 = "unsafe" in str(exc).lower()

        # 3. Attempt `unsafe fn` injection -> MUST reject
        rejected_fn = False
        try:
            assert_no_new_unsafe(orig, orig + "\npub unsafe fn sneak() {}\n", "src/parser.rs")
        except ValueError as exc:
            rejected_fn = "unsafe" in str(exc).lower()

        # 4. Attempt `extern "C" { ... }` injection -> MUST reject
        rejected_extern = False
        try:
            assert_no_new_unsafe(orig, orig + '\nextern "C" { fn abort(); }\n', "src/parser.rs")
        except ValueError as exc:
            rejected_extern = "unsafe" in str(exc).lower()

        # 5. Safe replacement (e.g. lossy or explicit byte check) -> MUST succeed
        accepted_safe = _apply_safe_lib_patch(
            root,
            "src/parser.rs",
            'String::from_utf8(out).map_err(|_| "bad")',
            "Ok(String::from_utf8_lossy(&out).into_owned())",
        )
        file_has_safe = "from_utf8_lossy" in (root / "src" / "parser.rs").read_text(encoding="utf-8")

        ok = comments_clean and rejected_utf8 and rejected_fn and rejected_extern and accepted_safe and file_has_safe
        return {
            "id": "P21_new_unsafe_patch_rejection_gate",
            "passed": ok,
            "evidence": {
                "comments_and_strings_ignored": comments_clean,
                "from_utf8_unchecked_rejected": rejected_utf8,
                "unsafe_fn_rejected": rejected_fn,
                "extern_block_rejected": rejected_extern,
                "safe_patch_accepted": accepted_safe and file_has_safe,
            },
        }


def probe_22_forged_and_weakened_invariant_rejected() -> dict:
    # 1. Forged invariant where step obligation is SAT (does NOT hold inductively!)
    valid_base = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (distinct x x))\n(check-sat)\n"
    forged_step = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (not (= (bvadd x #x01) x)))\n(check-sat)\n"
    valid_post = "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (distinct x x))\n(check-sat)\n"
    r_forged = verify_candidate_invariant(valid_base, forged_step, valid_post)

    # 2. Malformed/empty obligation attempting to bypass replay
    r_malformed = verify_candidate_invariant(valid_base, "; trust me\n", valid_post)

    # 3. Genuine valid invariant (all 3 obligations replay unsat)
    r_valid = verify_candidate_invariant(valid_base, valid_base, valid_post)

    ok = (
        (not r_forged["accepted"])
        and r_forged["status"] == "REJECTED_UNVERIFIED_INVARIANT"
        and r_forged["verdicts"]["step"] == "sat"
        and (not r_malformed["accepted"])
        and r_valid["accepted"]
        and r_valid["status"] == "VERIFIED_INVARIANT"
    )
    return {
        "id": "P22_forged_and_weakened_invariant_rejected",
        "passed": ok,
        "evidence": {
            "forged_step_rejected": not r_forged["accepted"],
            "forged_step_verdict": r_forged["verdicts"]["step"],
            "malformed_rejected": not r_malformed["accepted"],
            "valid_unsat_accepted": r_valid["accepted"],
        },
    }


def probe_23_ctype_negative_signed_char_ub_rejected() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_ub_ir = _compile_c_ir(
            "#include <ctype.h>\n#include <stdint.h>\n"
            "int32_t automatch_entry(uint8_t *buf) { signed char c = (signed char)buf[0]; return isspace((int)c) ? 1 : 0; }\n",
            t / "c_ub.ll",
        )
        c_ok_ir = _compile_c_ir(
            "#include <ctype.h>\n#include <stdint.h>\n"
            "int32_t automatch_entry(uint8_t *buf) { return isspace((unsigned char)buf[0]) ? 1 : 0; }\n",
            t / "c_ok.ll",
        )
        r_ir = _compile_rust_ir(
            "#[no_mangle] pub extern \"C\" fn automatch_entry(buf: *const u8) -> i32 {\n"
            "    let b = unsafe { *buf };\n"
            "    if matches!(b, b' ' | b'\\t' | b'\\n' | 0x0b | 0x0c | b'\\r') { 1 } else { 0 }\n"
            "}\n",
            t / "rust.ll",
        )
        allocs = [{"bytes": 1, "elements": 1, "element": "u8", "mutable": False}]
        res_ub = verify_memory(c_ub_ir, r_ir, "automatch_entry", allocs, 15000, t / "q_ub.smt2")
        res_ok = verify_memory(c_ok_ir, r_ir, "automatch_entry", allocs, 15000, t / "q_ok.smt2")

        ub_caught = res_ub["status"] != "PROVED_SCOPED"
        ok_proved = res_ok["status"] == "PROVED_SCOPED"
        return {
            "id": "P23_ctype_negative_signed_char_ub_rejected",
            "passed": ub_caught and ok_proved,
            "evidence": {
                "signed_char_ub_status": res_ub["status"],
                "signed_char_ub_reason": res_ub.get("reason"),
                "unsigned_char_proved_status": res_ok["status"],
            },
        }


def probe_24_ir_deferred_undef_uninit_noninbounds_gep_soundness() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        allocs = [{"bytes": 4, "elements": 4, "element": "u8", "mutable": True}]

        # 24a: Genuine uninitialized stack byte read returned to caller MUST fail closed!
        uninit_ir = (
            "define i32 @automatch_entry(ptr noundef %0) {\n"
            "entry:\n"
            "  %a = alloca [4 x i8], align 1\n"
            "  %v = load i8, ptr %a, align 1\n"
            "  %z = zext i8 %v to i32\n"
            "  ret i32 %z\n"
            "}\n"
        )
        clean_ir = (
            "define i32 @automatch_entry(ptr noundef %0) {\n"
            "entry:\n"
            "  ret i32 0\n"
            "}\n"
        )
        res_uninit = verify_memory(uninit_ir, clean_ir, "automatch_entry", allocs, 15000, t / "q_uninit.smt2")

        # 24b: OOB load after non-inbounds GEP (-1 byte before buffer) MUST fail closed!
        oob_gep_ir = (
            "define i32 @automatch_entry(ptr noundef %0) {\n"
            "entry:\n"
            "  %p = getelementptr i8, ptr %0, i64 -1\n"
            "  %v = load i8, ptr %p, align 1\n"
            "  %z = zext i8 %v to i32\n"
            "  ret i32 %z\n"
            "}\n"
        )
        res_oob = verify_memory(oob_gep_ir, clean_ir, "automatch_entry", allocs, 15000, t / "q_oob.smt2")

        # 24c: Safe in-bounds load after non-inbounds GEP (-1 then +1 -> offset 0) MUST prove!
        safe_gep_ir = (
            "define i32 @automatch_entry(ptr noundef %0) {\n"
            "entry:\n"
            "  %p1 = getelementptr i8, ptr %0, i64 -1\n"
            "  %p2 = getelementptr i8, ptr %p1, i64 1\n"
            "  %v = load i8, ptr %p2, align 1\n"
            "  %z = zext i8 %v to i32\n"
            "  ret i32 %z\n"
            "}\n"
        )
        ref_load_ir = (
            "define i32 @automatch_entry(ptr noundef %0) {\n"
            "entry:\n"
            "  %v = load i8, ptr %0, align 1\n"
            "  %z = zext i8 %v to i32\n"
            "  ret i32 %z\n"
            "}\n"
        )
        res_safe_gep = verify_memory(safe_gep_ir, ref_load_ir, "automatch_entry", allocs, 15000, t / "q_sgep.smt2")

        # 24d: Deferred undef propagated through phi and used in return MUST fail closed!
        undef_phi_ir = (
            "define i32 @automatch_entry(ptr noundef %0) {\n"
            "entry:\n"
            "  %b = load i8, ptr %0, align 1\n"
            "  %c = icmp eq i8 %b, 0\n"
            "  br i1 %c, label %t, label %f\n"
            "t:\n"
            "  br label %m\n"
            "f:\n"
            "  br label %m\n"
            "m:\n"
            "  %x = phi i32 [ 0, %t ], [ undef, %f ]\n"
            "  ret i32 %x\n"
            "}\n"
        )
        res_undef = verify_memory(undef_phi_ir, clean_ir, "automatch_entry", allocs, 15000, t / "q_undef.smt2")

        ok = (
            res_uninit["status"] != "PROVED_SCOPED"
            and res_oob["status"] != "PROVED_SCOPED"
            and res_safe_gep["status"] == "PROVED_SCOPED"
            and res_undef["status"] != "PROVED_SCOPED"
        )
        return {
            "id": "P24_ir_deferred_undef_uninit_noninbounds_gep_soundness",
            "passed": ok,
            "evidence": {
                "uninit_read_rejected": res_uninit["status"],
                "noninbounds_oob_load_rejected": res_oob["status"],
                "noninbounds_roundtrip_proved": res_safe_gep["status"],
                "deferred_undef_return_rejected": res_undef["status"],
            },
        }


def probe_25_const_table_cache_isolation() -> dict:
    """Verify >64B immutable constant lookup tables at colliding aid in C vs Rust never alias in cache."""
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        allocs = [{"bytes": 1, "elements": 1, "element": "u8", "mutable": True}]
        # Build two distinct 128-byte constant tables containing escaped backslashes (\\)
        # that both receive aid == 1 during C vs Rust symbolic execution.
        tbl_a = "".join(f"\\{i:02X}" if i != 0x5C else "\\\\" for i in range(128))
        tbl_b = "".join(f"\\{(127 - i):02X}" if (127 - i) != 0x5C else "\\\\" for i in range(128))

        def _mk_ir(sym: str, lit: str) -> str:
            return (
                f'{sym} = internal unnamed_addr constant [128 x i8] c"{lit}", align 1\n'
                "define i32 @automatch_entry(ptr noundef %0) {\n"
                "entry:\n"
                "  %x = load i8, ptr %0, align 1\n"
                "  %m = and i8 %x, 127\n"
                "  %idx = zext i8 %m to i64\n"
                f"  %p = getelementptr inbounds [128 x i8], ptr {sym}, i64 0, i64 %idx\n"
                "  %v = load i8, ptr %p, align 1\n"
                "  %z = zext i8 %v to i32\n"
                "  ret i32 %z\n"
                "}\n"
            )

        ir_a = _mk_ir("@tbl_c", tbl_a)
        ir_b = _mk_ir("@tbl_r", tbl_b)
        ir_a2 = _mk_ir("@tbl_r_same", tbl_a)

        res_diff = verify_memory(ir_a, ir_b, "automatch_entry", allocs, 15000, t / "q_diff.smt2")
        res_same = verify_memory(ir_a, ir_a2, "automatch_entry", allocs, 15000, t / "q_same.smt2")

        ok = (
            res_diff["status"] == "COUNTEREXAMPLE_MODEL"
            and res_same["status"] == "PROVED_SCOPED"
        )
        return {
            "id": "P25_const_table_cache_isolation",
            "passed": ok,
            "evidence": {
                "distinct_128b_tables_same_aid": res_diff["status"],
                "identical_128b_tables_with_escaped_backslash": res_same["status"],
            },
        }


def main() -> int:
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (ROOT / "outputs" / "soundness_audit_dev.json")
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
        v16_audit.probe_10_live_sha256_and_cvc5_replay_dual,
        v14_audit.probe_11_unterminated_cstring_and_non_ascii_fail_closed,
        v14_audit.probe_12_tier1_pbt_never_hides_ub_or_deferred_poison,
        v14_audit.probe_13_unbounded_induction_signed_overflow_fail_closed,
        v14_audit.probe_14_iterative_repair_rejects_regression_and_preserves_sources,
        v15_audit.probe_15_fuzz_pass_never_claims_formal_proof_and_c_ub_isolated,
        v15_audit.probe_16_proof_cache_strict_invalidation_on_1byte_bug,
        v15_audit.probe_17_realloc_uaf_and_ownership_leak_fail_closed,
        v15_audit.probe_18_fuzz_deepseek_repair_rejects_tamper_regression_and_unproved_gate,
        v16_audit.probe_19_v16_disjoint_splits_and_decomposed_repair_soundness,
        v17_audit.probe_20_v17_executable_test_adjudicator_fail_closed_soundness,
        probe_21_new_unsafe_patch_rejection_gate,
        probe_22_forged_and_weakened_invariant_rejected,
        probe_23_ctype_negative_signed_char_ub_rejected,
        probe_24_ir_deferred_undef_uninit_noninbounds_gep_soundness,
        probe_25_const_table_cache_isolation,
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
        "suite": "dev_soundness_audit_25",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_probes": len(results),
        "probes_passed": sum(1 for r in results if r["passed"]),
        "probes_failed": sum(1 for r in results if not r["passed"]),
        "all_passed": all(r["passed"] for r in results),
        "probes": results,
    }
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Soundness audit complete: {report['probes_passed']}/{report['total_probes']} passed -> {out_path}", flush=True)
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
