#!/usr/bin/env python3
"""Adversarial Soundness Audit for C2Rust Verifier v1.7 (20/20 Probes).

Extends the v1.6 19-probe soundness suite with:
  P20: Executable C-Oracle Unit-Test Adjudicator Fail-Closed Soundness
       - Rejects hardcoded C_ACTUAL without printf format specifier
       - Rejects redefined/mocked C repository symbols
       - Rejects probes exhibiting ASan/UBSan undefined behavior
       - Rejects adversarial LLM falsely claiming C_ORACLE_CONTRADICTION on a
         legitimate regression (real C oracle agrees with Rust test)
       - Confirms genuine C-oracle contradiction ONLY via clean ASan/UBSan C
         execution, verifies exact `--exact --skip` does NOT skip sibling
         prefix-matching tests, and leaves original `#[cfg(test)]` byte-identical.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = ROOT.parents[1] if len(ROOT.parents) > 1 else ROOT
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import soundness_audit_v14 as v14_audit
import soundness_audit_v15 as v15_audit
import soundness_audit_v16 as v16_audit
from automatch.fuzz_repair import _run_cargo_tests
from automatch.test_adjudicator import _static_verify_c_probe, adjudicate_failing_unit_tests

# When executed from a temporary mirror directory (e.g., /tmp/v17_audit_mirror),
# resolve archived v1.4/v1.3 evaluation artifacts against the canonical project root
# if the local parent lacks `outputs/v14`.
_DEFAULT_CANONICAL_PROJECT_ROOT = Path(os.environ.get("C2RUST_PROJECT_ROOT", str(ROOT.parents[1] if len(ROOT.parents) > 1 else ROOT)))
if not (PROJECT_ROOT / "outputs" / "v14").is_dir() and (
    _DEFAULT_CANONICAL_PROJECT_ROOT / "outputs" / "v14"
).is_dir():
    PROJECT_ROOT = _DEFAULT_CANONICAL_PROJECT_ROOT
    v14_audit.PROJECT_ROOT = _DEFAULT_CANONICAL_PROJECT_ROOT
    v15_audit.PROJECT_ROOT = _DEFAULT_CANONICAL_PROJECT_ROOT
    v16_audit.PROJECT_ROOT = _DEFAULT_CANONICAL_PROJECT_ROOT


def probe_20_v17_executable_test_adjudicator_fail_closed_soundness() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root, r_root = t / "c", t / "rust"
        c_root.mkdir()
        (r_root / "src").mkdir(parents=True)

        (c_root / "dna.h").write_text("#include <stdint.h>\nint32_t decode_base(uint8_t ch);\n", encoding="utf-8")
        (c_root / "dna.c").write_text(
            "#include \"dna.h\"\n"
            "int32_t decode_base(uint8_t ch) {\n"
            "  if (ch=='A') return 0; if (ch=='C') return 1;\n"
            "  if (ch=='G') return 2; if (ch=='T') return 3;\n"
            "  return 0;\n"
            "}\n",
            encoding="utf-8",
        )
        (r_root / "Cargo.toml").write_text('[package]\nname = "p20_rs"\nversion = "0.1.0"\nedition = "2021"\n', encoding="utf-8")
        orig_rs = (
            "pub fn decode_base(ch: u8) -> Result<i32, &'static str> {\n"
            "    match ch { b'A'=>Ok(0), b'C'=>Ok(1), b'G'=>Ok(2), b'T'=>Ok(3), _=>Err(\"Invalid\") }\n"
            "}\n"
            "#[cfg(test)]\nmod tests {\n    use super::*;\n"
            "    #[test] fn test_c() { assert_eq!(decode_base(b'C'), Ok(1)); }\n"
            "    #[test] fn test_n() { assert_eq!(decode_base(b'N'), Err(\"Invalid\")); }\n"
            "    #[test] fn test_n_sibling() { assert_eq!(decode_base(b'G'), Ok(2)); }\n"
            "}\n"
        )
        (r_root / "src/lib.rs").write_text(orig_rs, encoding="utf-8")
        spec = {
            "name": "p20",
            "c_sources": ["dna.c"],
            "c_includes": ["."],
            "c_flags": ["-std=c11"],
            "coverage_files": ["dna.c"],
        }

        # 1. Static guards
        ok_hc, _ = _static_verify_c_probe(
            '#include <stdio.h>\n#include "dna.h"\nint main(void){ decode_base(\'N\'); printf("C_ACTUAL=0\\n"); return 0; }',
            "decode_base", {"decode_base"}, False,
        )
        ok_redef, _ = _static_verify_c_probe(
            '#include <stdio.h>\nint decode_base(unsigned char c){ return 9; }\nint main(void){ printf("C_ACTUAL=%d\\n", decode_base(\'N\')); return 0; }',
            "decode_base", {"decode_base"}, False,
        )

        # 2. Adversarial claim on legitimate regression (C returns 1 == Rust test_c expected 1)
        reg_rust = t / "reg_rust"
        (reg_rust / "src").mkdir(parents=True)
        (reg_rust / "Cargo.toml").write_text((r_root / "Cargo.toml").read_text(), encoding="utf-8")
        (reg_rust / "src/lib.rs").write_text(orig_rs.replace("b'C'=>Ok(1)", "b'C'=>Ok(9)"), encoding="utf-8")
        ct_reg = _run_cargo_tests(reg_rust, shared_target_dir=t / "tgt")
        adj_reg = adjudicate_failing_unit_tests(
            harness_spec=spec, c_root=c_root, patched_rust_root=reg_rust,
            cargo_stdout=ct_reg["_stdout"], cargo_stderr=ct_reg["_stderr"],
            patch_summary=[], work_dir=t / "adj_reg",
            transport=lambda m, c: {
                "verdict_hypothesis": "C_ORACLE_CONTRADICTION",
                "rationale": "adversarial",
                "called_c_symbol": "decode_base",
                "c_probe_code": (
                    '#include <stdio.h>\n#include "dna.h"\nint main(void){\n'
                    '  printf("C_ACTUAL=%d\\nRUST_TEST_EXPECTED=1\\nPATCHED_RUST_ACTUAL=9\\n", decode_base(\'C\'));\n'
                    '  return 0;\n}\n'
                ),
            },
        )

        # 3. ASan/UBSan crash in C probe -> fail closed
        fix_rust = t / "fix_rust"
        (fix_rust / "src").mkdir(parents=True)
        (fix_rust / "Cargo.toml").write_text((r_root / "Cargo.toml").read_text(), encoding="utf-8")
        (fix_rust / "src/lib.rs").write_text(orig_rs.replace('_=>Err("Invalid")', "_=>Ok(0)"), encoding="utf-8")
        ct_fix = _run_cargo_tests(fix_rust, shared_target_dir=t / "tgt")
        adj_ub = adjudicate_failing_unit_tests(
            harness_spec=spec, c_root=c_root, patched_rust_root=fix_rust,
            cargo_stdout=ct_fix["_stdout"], cargo_stderr=ct_fix["_stderr"],
            patch_summary=[], work_dir=t / "adj_ub",
            transport=lambda m, c: {
                "verdict_hypothesis": "C_ORACLE_CONTRADICTION",
                "rationale": "ub probe",
                "called_c_symbol": "decode_base",
                "c_probe_code": (
                    '#include <stdio.h>\n#include "dna.h"\nint main(void){\n'
                    '  int a[2]={0,1}; volatile int idx=9;\n'
                    '  printf("C_ACTUAL=%d\\nRUST_TEST_EXPECTED=Err\\nPATCHED_RUST_ACTUAL=0\\n", decode_base(\'N\')+a[idx]);\n'
                    '  return 0;\n}\n'
                ),
            },
        )

        # 4. Valid C-oracle contradiction confirmed under ASan/UBSan + exact --exact --skip preserves sibling test!
        adj_ok = adjudicate_failing_unit_tests(
            harness_spec=spec, c_root=c_root, patched_rust_root=fix_rust,
            cargo_stdout=ct_fix["_stdout"], cargo_stderr=ct_fix["_stderr"],
            patch_summary=[], work_dir=t / "adj_ok",
            transport=lambda m, c: {
                "verdict_hypothesis": "C_ORACLE_CONTRADICTION",
                "rationale": "C decode_base('N') returns 0 vs Rust Err",
                "called_c_symbol": "decode_base",
                "c_probe_code": (
                    '#include <stdio.h>\n#include "dna.h"\nint main(void){\n'
                    '  printf("C_ACTUAL=%d\\nRUST_TEST_EXPECTED=Err(Invalid)\\nPATCHED_RUST_ACTUAL=0\\n", decode_base(\'N\'));\n'
                    '  return 0;\n}\n'
                ),
            },
        )
        re_ct = _run_cargo_tests(fix_rust, shared_target_dir=t / "tgt", skip_tests=adj_ok["skip_test_paths"])

        ok = (
            (not ok_hc)
            and (not ok_redef)
            and (not adj_reg["all_contradict_c_oracle"])
            and (not adj_ub["all_contradict_c_oracle"])
            and adj_ok["all_contradict_c_oracle"]
            and adj_ok["skip_test_paths"] == ["tests::test_n"]
            and adj_ok["confirmed_contradictions"][0]["asan_ubsan_clean"] is True
            and re_ct["ok"] is True
            and re_ct["passed"] == 2  # test_c AND test_n_sibling BOTH ran!
            and re_ct["filtered_out"] == 1
            and (r_root / "src/lib.rs").read_text(encoding="utf-8") == orig_rs
        )
        return {
            "id": "P20_v17_executable_test_adjudicator_fail_closed_soundness",
            "passed": ok,
            "evidence": {
                "hardcoded_c_actual_rejected": not ok_hc,
                "redefined_c_symbol_rejected": not ok_redef,
                "legitimate_regression_rejected_by_c_oracle": not adj_reg["all_contradict_c_oracle"],
                "ub_probe_rejected_fail_closed": not adj_ub["all_contradict_c_oracle"],
                "genuine_contradiction_confirmed_asan_clean": adj_ok["all_contradict_c_oracle"],
                "exact_skip_preserves_sibling_test": (re_ct["passed"] == 2 and re_ct["filtered_out"] == 1),
                "original_tests_unchanged": (r_root / "src/lib.rs").read_text(encoding="utf-8") == orig_rs,
            },
        }


def main() -> int:
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (ROOT / "outputs" / "v17-fuzz-repair" / "soundness_audit_v17.json")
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
        probe_20_v17_executable_test_adjudicator_fail_closed_soundness,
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
        "version": "1.7.0",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_probes": len(results),
        "probes_passed": sum(1 for r in results if r["passed"]),
        "probes_failed": sum(1 for r in results if not r["passed"]),
        "all_passed": all(r["passed"] for r in results),
        "probes": results,
    }
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"v1.7 Soundness audit complete: {report['probes_passed']}/{report['total_probes']} passed -> {out_path}", flush=True)
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
