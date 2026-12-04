"""Unit & adversarial soundness tests for v1.7 Executable C-Oracle Test Adjudicator,
Dependency-Aware Coupled Cluster Repair, and Equal-Budget Iterative Direct LLM Baseline.
"""
from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from automatch.diff_fuzz import evaluate_differential_fuzz, generate_disjoint_fuzz_splits
from automatch.fuzz_localize import (
    build_dependency_cluster_context,
    build_subtask_context,
    localize_faults_from_fuzz,
)
from automatch.fuzz_repair import (
    _run_cargo_tests,
    decomposed_fuzz_repair,
    direct_llm_repair_baseline,
)
from automatch.test_adjudicator import (
    _static_verify_c_probe,
    adjudicate_failing_unit_tests,
    parse_cargo_failing_tests,
)

C_COUPLED_SRC = """
#include <stdint.h>

int32_t decode_base(uint8_t ch) {
    if (ch == 'A' || ch == 'a') return 0;
    if (ch == 'C' || ch == 'c') return 1;
    if (ch == 'G' || ch == 'g') return 2;
    if (ch == 'T' || ch == 't') return 3;
    return 0; /* C maps unknown/N bases to 0 */
}

int32_t box_encloses(int32_t outer_lo, int32_t outer_hi, int32_t inner_lo, int32_t inner_hi) {
    return (outer_lo <= inner_lo && inner_hi <= outer_hi) ? 1 : 0;
}

int32_t eval_query(uint8_t ch, int32_t search_lo, int32_t search_hi, int32_t dom_lo, int32_t dom_hi) {
    int32_t b = decode_base(ch);
    int32_t enc = box_encloses(search_lo, search_hi, dom_lo, dom_hi);
    return b * 10 + enc;
}
"""

C_COUPLED_HDR = """
#ifndef COUPLED_H
#define COUPLED_H
#include <stdint.h>
int32_t decode_base(uint8_t ch);
int32_t box_encloses(int32_t outer_lo, int32_t outer_hi, int32_t inner_lo, int32_t inner_hi);
int32_t eval_query(uint8_t ch, int32_t search_lo, int32_t search_hi, int32_t dom_lo, int32_t dom_hi);
#endif
"""

C_COUPLED_HARNESS = """
#include <stdint.h>
#include <stddef.h>
#include "coupled.h"
typedef struct {
    int32_t status;
    int64_t ret_code;
    uint64_t out_hash;
    uint32_t out_len;
    uint8_t preview[64];
    char note[128];
} DiffOutcome;

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    uint8_t ch = size > 0 ? data[0] : 'A';
    int32_t s_lo = size > 1 ? (int32_t)(int8_t)data[1] : 0;
    int32_t s_hi = size > 2 ? s_lo + (int32_t)(data[2] & 0x1f) : s_lo + 5;
    int32_t d_lo = size > 3 ? (int32_t)(int8_t)data[3] : 0;
    int32_t d_hi = size > 4 ? d_lo + (int32_t)(data[4] & 0x1f) : d_lo + 3;
    int32_t r = eval_query(ch, s_lo, s_hi, d_lo, d_hi);
    out->status = 0;
    out->ret_code = r;
    out->out_hash = (uint64_t)(uint32_t)r;
    out->out_len = 4;
    out->preview[0] = (uint8_t)(r & 0xff);
    out->preview[1] = (uint8_t)((r >> 8) & 0xff);
    out->preview[2] = (uint8_t)((r >> 16) & 0xff);
    out->preview[3] = (uint8_t)((r >> 24) & 0xff);
}
"""

RUST_BRIDGE = """
use std::panic;
use std::slice;
use coupled_v17::eval_query;
#[repr(C)]
pub struct DiffOutcome {
    pub status: i32,
    pub ret_code: i64,
    pub out_hash: u64,
    pub out_len: u32,
    pub preview: [u8; 64],
    pub note: [u8; 128],
}
#[no_mangle]
pub extern "C" fn diff_rust_candidate(data: *const u8, size: usize, out: *mut DiffOutcome) {
    let o = unsafe { &mut *out };
    let inp = if data.is_null() || size == 0 { &[][..] } else { unsafe { slice::from_raw_parts(data, size) } };
    let ch = if !inp.is_empty() { inp[0] } else { b'A' };
    let s_lo = if inp.len() > 1 { (inp[1] as i8) as i32 } else { 0 };
    let s_hi = if inp.len() > 2 { s_lo + (inp[2] & 0x1f) as i32 } else { s_lo + 5 };
    let d_lo = if inp.len() > 3 { (inp[3] as i8) as i32 } else { 0 };
    let d_hi = if inp.len() > 4 { d_lo + (inp[4] & 0x1f) as i32 } else { d_lo + 3 };
    let r = panic::catch_unwind(|| eval_query(ch, s_lo, s_hi, d_lo, d_hi));
    match r {
        Ok(Ok(v)) => {
            o.status = 0;
            o.ret_code = v as i64;
            o.out_hash = (v as u32) as u64;
            o.out_len = 4;
            o.preview[0..4].copy_from_slice(&v.to_le_bytes());
        }
        Ok(Err(_)) => {
            o.status = 0;
            o.ret_code = -1;
            o.out_hash = 0;
            o.out_len = 0;
        }
        Err(_) => {
            o.status = 1;
        }
    }
}
"""

RUST_HELPER = """
pub fn completely_enclosed(inner_lo: i32, inner_hi: i32, outer_lo: i32, outer_hi: i32) -> bool {
    outer_lo <= inner_lo && inner_hi <= outer_hi
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_completely_enclosed_valid() {
        assert!(completely_enclosed(2, 4, 0, 10));
        assert!(!completely_enclosed(0, 10, 2, 4));
    }
}
"""

RUST_LIB = """
pub mod helper;

pub fn decode_base(ch: u8) -> Result<i32, &'static str> {
    match ch {
        b'A' | b'a' => Ok(0),
        b'C' | b'c' => Ok(1),
        b'G' | b'g' => Ok(2),
        b'T' | b't' => Ok(3),
        _ => Err("InvalidDnaChar"),
    }
}

pub fn eval_query(ch: u8, search_lo: i32, search_hi: i32, dom_lo: i32, dom_hi: i32) -> Result<i32, &'static str> {
    let b = decode_base(ch)?;
    // Cross-file argument swap bug (analogous to kd3::explore_branch -> space::completely_enclosed):
    // helper::completely_enclosed takes (inner, outer), but caller passes (search, dom) instead of (dom, search)!
    let enc = if helper::completely_enclosed(search_lo, search_hi, dom_lo, dom_hi) { 1 } else { 0 };
    Ok(b * 10 + enc)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_decode_base_c() {
        assert_eq!(decode_base(b'C'), Ok(1));
    }

    #[test]
    fn test_decode_base_invalid_n() {
        // Translator-generated unit test that CONTRADICTS C oracle (C returns 0 for 'N')!
        assert_eq!(decode_base(b'N'), Err("InvalidDnaChar"));
    }

    #[test]
    fn test_decode_base_invalid_n_extra() {
        // Legitimate test sharing prefix with `test_decode_base_invalid_n` to verify `--exact --skip`!
        assert_eq!(decode_base(b'G'), Ok(2));
    }
}
"""


class TestV17AdjudicationAndCoupledRepair(unittest.TestCase):
    def _make_fixture(self, tmp: Path) -> tuple[dict, Path, Path, Path]:
        c_root = tmp / "c_proj"
        r_root = tmp / "rust_proj"
        h_dir = tmp / "harness"
        c_root.mkdir(parents=True)
        (r_root / "src").mkdir(parents=True)
        (h_dir / "seeds").mkdir(parents=True)

        (c_root / "coupled.c").write_text(C_COUPLED_SRC, encoding="utf-8")
        (c_root / "coupled.h").write_text(C_COUPLED_HDR, encoding="utf-8")
        (r_root / "Cargo.toml").write_text(
            '[package]\nname = "coupled_v17"\nversion = "0.1.0"\nedition = "2021"\n',
            encoding="utf-8",
        )
        (r_root / "src/helper.rs").write_text(RUST_HELPER, encoding="utf-8")
        (r_root / "src/lib.rs").write_text(RUST_LIB, encoding="utf-8")
        (h_dir / "c_harness.c").write_text(C_COUPLED_HARNESS, encoding="utf-8")
        (h_dir / "rust_bridge.rs").write_text(RUST_BRIDGE, encoding="utf-8")
        (h_dir / "seeds/s0.bin").write_bytes(bytes([ord('A'), 0, 10, 2, 3]))
        (h_dir / "seeds/s1.bin").write_bytes(bytes([ord('N'), 0, 10, 2, 3]))
        (h_dir / "seeds/s2.bin").write_bytes(bytes([ord('C'), 5, 2, 0, 15]))
        (h_dir / "seeds/s3.bin").write_bytes(bytes([ord('X'), 1, 8, 2, 4]))

        hspec = {
            "name": "coupled_v17",
            "c_sources": ["coupled.c"],
            "c_includes": ["."],
            "c_flags": ["-std=c11"],
            "coverage_files": ["coupled.c"],
            "c_harness": "c_harness.c",
            "rust_bridge": "rust_bridge.rs",
            "rust_crate_name": "coupled_v17",
            "seed_dir": "seeds",
        }
        return hspec, c_root, r_root, h_dir

    def test_static_probe_guards_reject_cheating(self) -> None:
        real_syms = {"decode_base", "box_encloses"}
        # 1. Hardcoded C_ACTUAL without format specifier -> REJECT
        ok, reason = _static_verify_c_probe(
            '#include <stdio.h>\n#include "coupled.h"\nint main(void){ decode_base(\'N\'); printf("C_ACTUAL=0\\n"); return 0; }',
            "decode_base", real_syms, header_only=False,
        )
        self.assertFalse(ok)
        self.assertIn("hardcoded_C_ACTUAL", reason)

        # 2. Redefined C symbol -> REJECT
        ok, reason = _static_verify_c_probe(
            '#include <stdio.h>\nint decode_base(unsigned char c){ return 999; }\nint main(void){ printf("C_ACTUAL=%d\\n", decode_base(\'N\')); return 0; }',
            "decode_base", real_syms, header_only=False,
        )
        self.assertFalse(ok)
        self.assertIn("probe_redefines_c_symbol", reason)

        # 3. Forbidden syscall -> REJECT
        ok, reason = _static_verify_c_probe(
            '#include <stdio.h>\n#include <stdlib.h>\n#include "coupled.h"\nint main(void){ system("echo hi"); printf("C_ACTUAL=%d\\n", decode_base(\'N\')); return 0; }',
            "decode_base", real_syms, header_only=False,
        )
        self.assertFalse(ok)
        self.assertIn("forbidden_c_call", reason)

        # 4. Valid dynamic call -> PASS
        ok, reason = _static_verify_c_probe(
            '#include <stdio.h>\n#include "coupled.h"\nint main(void){ printf("C_ACTUAL=%d\\n", decode_base(\'N\')); return 0; }',
            "decode_base", real_syms, header_only=False,
        )
        self.assertTrue(ok, reason)

    def test_executable_adjudicator_fail_closed_and_confirmed_paths(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            hspec, c_root, r_root, _ = self._make_fixture(tmp)

            # Case A: Legitimate regression (broken patch changes 'C' -> 9; C oracle returns 1 == Rust test expected!)
            broken_rust = tmp / "broken_rust"
            broken_rust.mkdir()
            (broken_rust / "src").mkdir()
            (broken_rust / "Cargo.toml").write_text((r_root / "Cargo.toml").read_text(), encoding="utf-8")
            (broken_rust / "src/helper.rs").write_text(RUST_HELPER, encoding="utf-8")
            (broken_rust / "src/lib.rs").write_text(RUST_LIB.replace("b'C' | b'c' => Ok(1),", "b'C' | b'c' => Ok(9),"), encoding="utf-8")
            ct = _run_cargo_tests(broken_rust, shared_target_dir=tmp / "tgt")
            self.assertFalse(ct["ok"])
            self.assertEqual(ct["failed"], 1)
            failing = parse_cargo_failing_tests(ct["_stdout"], ct["_stderr"])
            self.assertEqual([f["test_path"] for f in failing], ["tests::test_decode_base_c"])

            # Adversarial LLM falsely claims C_ORACLE_CONTRADICTION, but REAL compiled C probe returns C_ACTUAL=1 == RUST_TEST_EXPECTED=1!
            def adversarial_transport(messages, cfg):
                return {
                    "verdict_hypothesis": "C_ORACLE_CONTRADICTION",
                    "rationale": "adversarial claim",
                    "called_c_symbol": "decode_base",
                    "c_probe_code": (
                        '#include <stdio.h>\n#include "coupled.h"\n'
                        'int main(void) {\n'
                        '  int32_t v = decode_base(\'C\');\n'
                        '  printf("C_ACTUAL=%d\\n", v);\n'
                        '  printf("RUST_TEST_EXPECTED=1\\n");\n'
                        '  printf("PATCHED_RUST_ACTUAL=9\\n");\n'
                        '  return 0;\n'
                        '}\n'
                    ),
                }

            adj_bad = adjudicate_failing_unit_tests(
                harness_spec=hspec,
                c_root=c_root,
                patched_rust_root=broken_rust,
                cargo_stdout=ct["_stdout"],
                cargo_stderr=ct["_stderr"],
                patch_summary=[{"file": "src/lib.rs", "before": "Ok(1)", "after": "Ok(9)", "rationale": "bad"}],
                work_dir=tmp / "adj_bad",
                transport=adversarial_transport,
            )
            self.assertFalse(adj_bad["all_contradict_c_oracle"])
            self.assertEqual(len(adj_bad["confirmed_contradictions"]), 0)
            self.assertEqual(len(adj_bad["legitimate_regressions"]), 1)
            self.assertIn("c_oracle_agrees_with_rust_test", adj_bad["legitimate_regressions"][0]["reason"])

            # Case B: ASan/UBSan crash in C probe -> REJECT fail-closed!
            def ub_transport(messages, cfg):
                return {
                    "verdict_hypothesis": "C_ORACLE_CONTRADICTION",
                    "rationale": "probe with UB",
                    "called_c_symbol": "decode_base",
                    "c_probe_code": (
                        '#include <stdio.h>\n#include "coupled.h"\n'
                        'int main(void) {\n'
                        '  int arr[2] = {0, 1};\n'
                        '  volatile int idx = 10;\n'
                        '  int32_t v = decode_base(\'N\') + arr[idx];\n'
                        '  printf("C_ACTUAL=%d\\n", v);\n'
                        '  printf("RUST_TEST_EXPECTED=Err\\n");\n'
                        '  printf("PATCHED_RUST_ACTUAL=0\\n");\n'
                        '  return 0;\n'
                        '}\n'
                    ),
                }

            fixed_n_rust = tmp / "fixed_n_rust"
            fixed_n_rust.mkdir()
            (fixed_n_rust / "src").mkdir()
            (fixed_n_rust / "Cargo.toml").write_text((r_root / "Cargo.toml").read_text(), encoding="utf-8")
            (fixed_n_rust / "src/helper.rs").write_text(RUST_HELPER, encoding="utf-8")
            (fixed_n_rust / "src/lib.rs").write_text(RUST_LIB.replace('_ => Err("InvalidDnaChar"),', '_ => Ok(0),'), encoding="utf-8")
            ct_n = _run_cargo_tests(fixed_n_rust, shared_target_dir=tmp / "tgt")
            self.assertFalse(ct_n["ok"])
            self.assertEqual(ct_n["failed"], 1)

            adj_ub = adjudicate_failing_unit_tests(
                harness_spec=hspec, c_root=c_root, patched_rust_root=fixed_n_rust,
                cargo_stdout=ct_n["_stdout"], cargo_stderr=ct_n["_stderr"],
                patch_summary=[], work_dir=tmp / "adj_ub", transport=ub_transport,
            )
            self.assertFalse(adj_ub["all_contradict_c_oracle"])
            self.assertIn("c_oracle_failed_or_ub", adj_ub["legitimate_regressions"][0]["reason"])

            # Case C: Genuine C-oracle contradiction confirmed cleanly under ASan/UBSan!
            def valid_c_oracle_transport(messages, cfg):
                return {
                    "verdict_hypothesis": "C_ORACLE_CONTRADICTION",
                    "rationale": "C decode_base('N') returns 0 whereas translator Rust test asserts Err(\"InvalidDnaChar\")",
                    "called_c_symbol": "decode_base",
                    "c_probe_code": (
                        '#include <stdio.h>\n#include "coupled.h"\n'
                        'int main(void) {\n'
                        '  int32_t v = decode_base(\'N\');\n'
                        '  printf("C_ACTUAL=%d\\n", v);\n'
                        '  printf("RUST_TEST_EXPECTED=Err(InvalidDnaChar)\\n");\n'
                        '  printf("PATCHED_RUST_ACTUAL=0\\n");\n'
                        '  return 0;\n'
                        '}\n'
                    ),
                }

            adj_ok = adjudicate_failing_unit_tests(
                harness_spec=hspec, c_root=c_root, patched_rust_root=fixed_n_rust,
                cargo_stdout=ct_n["_stdout"], cargo_stderr=ct_n["_stderr"],
                patch_summary=[{"file": "src/lib.rs", "before": '_ => Err("InvalidDnaChar")', "after": "_ => Ok(0)", "rationale": "match C"}],
                work_dir=tmp / "adj_ok", transport=valid_c_oracle_transport,
            )
            self.assertTrue(adj_ok["all_contradict_c_oracle"])
            self.assertEqual(adj_ok["skip_test_paths"], ["tests::test_decode_base_invalid_n"])
            self.assertTrue(adj_ok["confirmed_contradictions"][0]["asan_ubsan_clean"])

            # Verify `--exact --skip` skips ONLY `test_decode_base_invalid_n` and STILL runs `test_decode_base_invalid_n_extra`!
            re_ct = _run_cargo_tests(fixed_n_rust, shared_target_dir=tmp / "tgt", skip_tests=adj_ok["skip_test_paths"])
            self.assertTrue(re_ct["ok"])
            self.assertEqual(re_ct["filtered_out"], 1)
            self.assertEqual(re_ct["passed"], 3)  # test_completely_enclosed_valid + test_decode_base_c + test_decode_base_invalid_n_extra!

    def test_end_to_end_coupled_callee_context_adjudication_and_equal_budget(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            hspec, c_root, r_root, h_dir = self._make_fixture(tmp)

            splits = generate_disjoint_fuzz_splits(
                hspec, c_root, h_dir, tmp / "splits",
                val_iters=400, eval_iters=400, max_len=8,
                val_max_corpus=40, eval_max_corpus=40,
                val_rng_seed=77001, eval_rng_seed=77002,
            )
            self.assertTrue(splits["disjoint_verified"])
            self.assertEqual(splits["overlap_count"], 0)
            val_dir = Path(splits["repair_val"]["frozen_corpus_dir"])
            eval_dir = Path(splits["eval_holdout"]["frozen_corpus_dir"])

            # Verify call-graph Tier 1 context includes cross-file direct callee `helper.rs::completely_enclosed`
            pt0 = tmp / "pt0.jsonl"
            evaluate_differential_fuzz(hspec, c_root, r_root, h_dir, val_dir, tmp / "e0", shared_target_dir=tmp / "tgt", per_test_out=pt0)
            loc = localize_faults_from_fuzz(
                harness_spec=hspec, c_root=c_root, rust_root=r_root, harness_dir=h_dir,
                val_corpus_dir=val_dir, per_test_path=pt0, work_dir=tmp / "loc0", shared_target_dir=tmp / "tgt",
            )
            eval_fn = next(f for f in loc["_ranked_full"] if f["name"] == "eval_query")
            sub = build_subtask_context(loc, eval_fn)
            included_fns = {(b["file"], b["name"]) for b in sub["localized_rust_functions"]}
            self.assertIn(("src/helper.rs", "completely_enclosed"), included_fns)
            self.assertIn(("src/lib.rs", "decode_base"), included_fns)

            # Verify Tier 2 dependency cluster spans both files
            cluster = build_dependency_cluster_context(loc, eval_fn, max_fns=4)
            cluster_files = {b["file"] for b in cluster["localized_rust_functions"]}
            self.assertEqual(cluster_files, {"src/lib.rs", "src/helper.rs"})

            # End-to-end decomposed repair solving BOTH bugs (1 requires C-oracle test adjudication, 1 is cross-file arg swap)
            round_n = {"n": 0}

            def repair_transport(messages, cfg):
                round_n["n"] += 1
                if round_n["n"] == 1:
                    return {
                        "patches": [{
                            "file": "src/lib.rs",
                            "before": '_ => Err("InvalidDnaChar"),',
                            "after": "_ => Ok(0),",
                            "reason": "C decode_base maps unknown bytes to 0",
                        }]
                    }
                return {
                    "patches": [{
                        "file": "src/lib.rs",
                        "before": "helper::completely_enclosed(search_lo, search_hi, dom_lo, dom_hi)",
                        "after": "helper::completely_enclosed(dom_lo, dom_hi, search_lo, search_hi)",
                        "reason": "fix swapped (inner, outer) arguments to helper::completely_enclosed",
                    }]
                }

            def adj_transport(messages, cfg):
                return {
                    "verdict_hypothesis": "C_ORACLE_CONTRADICTION",
                    "rationale": "C decode_base('N') returns 0",
                    "called_c_symbol": "decode_base",
                    "c_probe_code": (
                        '#include <stdio.h>\n#include "coupled.h"\n'
                        'int main(void) {\n'
                        '  int32_t v = decode_base(\'N\');\n'
                        '  printf("C_ACTUAL=%d\\n", v);\n'
                        '  printf("RUST_TEST_EXPECTED=Err(InvalidDnaChar)\\n");\n'
                        '  printf("PATCHED_RUST_ACTUAL=0\\n");\n'
                        '  return 0;\n'
                        '}\n'
                    ),
                }

            rep = decomposed_fuzz_repair(
                harness_spec=hspec,
                c_root=c_root,
                rust_root=r_root,
                harness_dir=h_dir,
                val_corpus_dir=val_dir,
                out_dir=tmp / "v17_repair",
                deepseek_transport=repair_transport,
                adjudicator_transport=adj_transport,
                shared_target_dir=tmp / "tgt",
                max_rounds=5,
                max_llm_calls=6,
            )
            self.assertEqual(rep["status"], "REPAIRED_FUZZ_VALIDATED_UNPROVED")
            self.assertFalse(rep["formally_proved"])
            self.assertTrue(rep["original_sources_unchanged"])
            self.assertEqual(rep["adjudicated_skip_test_paths"], ["tests::test_decode_base_invalid_n"])
            self.assertTrue(rep["final_cargo_test"]["ok"])
            self.assertEqual(rep["final_cargo_test"]["passed"], 3)
            self.assertEqual(rep["final_cargo_test"]["filtered_out"], 1)
            self.assertEqual(rep["final_val_fuzz"]["passed_tests"], rep["final_val_fuzz"]["valid_tests"])
            self.assertTrue((tmp / "v17_repair" / "adjudicated-test-conflicts.json").is_file())

            # Unseen holdout evaluation -> 100%!
            after_eval = evaluate_differential_fuzz(
                hspec, c_root, Path(rep["repaired_rust_dir"]), h_dir, eval_dir, tmp / "after_eval", shared_target_dir=tmp / "tgt"
            )
            self.assertEqual(after_eval["passed_tests"], after_eval["valid_tests"])

            # Verify equal-budget iterative Direct LLM baseline stops cleanly on empty patches and obeys call cap
            direct_calls = {"n": 0}

            def direct_iter_transport(messages, cfg):
                direct_calls["n"] += 1
                if direct_calls["n"] == 1:
                    return {
                        "patches": [{
                            "file": "src/lib.rs",
                            "before": "helper::completely_enclosed(search_lo, search_hi, dom_lo, dom_hi)",
                            "after": "helper::completely_enclosed(dom_lo, dom_hi, search_lo, search_hi)",
                            "reason": "fix arg order",
                        }]
                    }
                return {"patches": []}

            d_rep = direct_llm_repair_baseline(
                harness_spec=hspec, c_root=c_root, rust_root=r_root, out_dir=tmp / "direct_iter",
                llm_config=None, shared_target_dir=tmp / "tgt",
                max_attempts=6, max_llm_calls=6, iterative_review_rounds=6,
                transport=direct_iter_transport,
            )
            self.assertTrue(d_rep["patch_compiled_and_passed_cargo"])
            self.assertEqual(d_rep["accepted_rounds"], 1)
            self.assertEqual(d_rep["llm_calls"], 2)  # Round 1 patch + Round 2 empty -> stopped cleanly!
            self.assertTrue(d_rep["original_sources_unchanged"])


if __name__ == "__main__":
    unittest.main()
