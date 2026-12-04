"""Unit & integration tests for disjoint fuzz splits, Rust Ochiai SBFL, and decomposed repair."""
from __future__ import annotations

import json
from pathlib import Path
import shutil
import tempfile
import unittest

from automatch.diff_fuzz import evaluate_differential_fuzz, generate_disjoint_fuzz_splits
from automatch.fuzz_localize import build_subtask_context, extract_rust_functions, localize_faults_from_fuzz
from automatch.fuzz_repair import decomposed_fuzz_repair, direct_llm_repair_baseline

MINI_C = """
#include <stdint.h>
int32_t step_a(int32_t x) {
    if (x < 0) return -x;
    return x + 1;
}
int32_t step_b(int32_t y) {
    if (y > 20) return y * 2;
    return y + 3;
}
int32_t combine(int32_t x, int32_t y) {
    return step_a(x) + step_b(y);
}
"""

MINI_C_HARNESS = """
#include <stdint.h>
#include <stddef.h>
int32_t combine(int32_t x, int32_t y);
typedef struct {
    int32_t status;
    int64_t ret_code;
    uint64_t out_hash;
    uint32_t out_len;
    uint8_t preview[64];
    char note[128];
} DiffOutcome;
void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    int32_t x = size > 0 ? (int32_t)(int8_t)data[0] : 0;
    int32_t y = size > 1 ? (int32_t)(int8_t)data[1] : 0;
    int32_t r = combine(x, y);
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

MINI_RUST_BRIDGE = """
use std::panic;
use std::slice;
use mini_two_bug::combine;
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
    let x = if !inp.is_empty() { (inp[0] as i8) as i32 } else { 0 };
    let y = if inp.len() > 1 { (inp[1] as i8) as i32 } else { 0 };
    let r = panic::catch_unwind(|| combine(x, y));
    match r {
        Ok(v) => {
            o.status = 0;
            o.ret_code = v as i64;
            o.out_hash = (v as u32) as u64;
            o.out_len = 4;
            o.preview[0..4].copy_from_slice(&v.to_le_bytes());
        }
        Err(_) => {
            o.status = 1;
        }
    }
}
"""

MINI_RUST_LIB = """
pub fn step_a(x: i32) -> i32 {
    if x < 0 {
        return x; // BUG 1: should be -x
    }
    x + 1
}

pub fn step_b(y: i32) -> i32 {
    if y > 20 {
        return y * 3; // BUG 2: should be y * 2
    }
    y + 3
}

pub fn combine(x: i32, y: i32) -> i32 {
    step_a(x) + step_b(y)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_positive_small() {
        assert_eq!(combine(5, 10), 6 + 13);
    }
}
"""


class TestFuzzLocalizationDecomposedV16(unittest.TestCase):
    def _make_fixture(self, tmp: Path) -> tuple[dict, Path, Path, Path]:
        c_root = tmp / "c_proj"
        r_root = tmp / "rust_proj"
        h_dir = tmp / "harness"
        (c_root).mkdir(parents=True)
        (r_root / "src").mkdir(parents=True)
        (h_dir / "seeds").mkdir(parents=True)

        (c_root / "mini.c").write_text(MINI_C, encoding="utf-8")
        (r_root / "Cargo.toml").write_text(
            '[package]\nname = "mini_two_bug"\nversion = "0.1.0"\nedition = "2021"\n',
            encoding="utf-8",
        )
        (r_root / "src/lib.rs").write_text(MINI_RUST_LIB, encoding="utf-8")
        (h_dir / "c_harness.c").write_text(MINI_C_HARNESS, encoding="utf-8")
        (h_dir / "rust_bridge.rs").write_text(MINI_RUST_BRIDGE, encoding="utf-8")
        (h_dir / "seeds/s0.bin").write_bytes(bytes([5, 10]))
        (h_dir / "seeds/s1.bin").write_bytes(bytes([250, 10]))
        (h_dir / "seeds/s2.bin").write_bytes(bytes([5, 40]))
        (h_dir / "seeds/s3.bin").write_bytes(bytes([240, 50]))

        hspec = {
            "name": "mini_two_bug",
            "c_sources": ["mini.c"],
            "c_includes": ["."],
            "c_flags": ["-std=c11"],
            "coverage_files": ["mini.c"],
            "c_harness": "c_harness.c",
            "rust_bridge": "rust_bridge.rs",
            "rust_crate_name": "mini_two_bug",
            "seed_dir": "seeds",
        }
        return hspec, c_root, r_root, h_dir

    def test_disjoint_splits_sbfl_and_two_round_decomposed_repair(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            hspec, c_root, r_root, h_dir = self._make_fixture(tmp)

            # 1. Verify strictly disjoint repair_val vs eval_holdout splits (overlap == 0)
            splits = generate_disjoint_fuzz_splits(
                hspec, c_root, h_dir, tmp / "splits",
                val_iters=400, eval_iters=500, max_len=8,
                val_max_corpus=40, eval_max_corpus=50,
                val_rng_seed=11111, eval_rng_seed=22222,
            )
            self.assertTrue(splits["disjoint_verified"])
            self.assertEqual(splits["overlap_count"], 0)
            val_dir = Path(splits["repair_val"]["frozen_corpus_dir"])
            eval_dir = Path(splits["eval_holdout"]["frozen_corpus_dir"])
            self.assertGreater(splits["eval_holdout"]["deduplicated_tests"], 5)

            # 2. Verify non-test extraction excludes #[cfg(test)]
            funcs = extract_rust_functions(r_root)
            fn_names = {f["name"] for f in funcs}
            self.assertEqual(fn_names, {"step_a", "step_b", "combine"})
            self.assertNotIn("test_positive_small", fn_names)

            # 3. Multi-round decomposed repair:
            #    Round 1 gets 1 Cargo-breaking patch + 1 real fix for step_a
            #    Round 2 gets real fix for step_b -> reaches 100% on BOTH repair_val AND unseen eval_holdout!
            call_count = {"n": 0}

            def mock_transport(messages, cfg):
                call_count["n"] += 1
                user_msg = messages[1]["content"]
                # Verify eval_holdout path is NEVER leaked into repair prompt
                self.assertNotIn("eval_holdout", user_msg)
                if call_count["n"] == 1:
                    return {
                        "patches": [
                            {
                                "file": "src/lib.rs",
                                "before": "x + 1",
                                "after": "x + 999",  # breaks Cargo test!
                                "reason": "bad patch that must be caught by Gate 1",
                            },
                            {
                                "file": "src/lib.rs",
                                "before": "return x; // BUG 1: should be -x",
                                "after": "return -x;",
                                "reason": "fix negation in step_a",
                            },
                        ]
                    }
                return {
                    "patches": [
                        {
                            "file": "src/lib.rs",
                            "before": "return y * 3; // BUG 2: should be y * 2",
                            "after": "return y * 2;",
                            "reason": "fix multiplier in step_b",
                        }
                    ]
                }

            rep = decomposed_fuzz_repair(
                harness_spec=hspec,
                c_root=c_root,
                rust_root=r_root,
                harness_dir=h_dir,
                val_corpus_dir=val_dir,
                out_dir=tmp / "repair",
                deepseek_transport=mock_transport,
                shared_target_dir=tmp / "tgt",
                max_rounds=4,
            )
            self.assertEqual(rep["status"], "REPAIRED_FUZZ_VALIDATED_UNPROVED")
            self.assertFalse(rep["formally_proved"])
            self.assertTrue(rep["original_sources_unchanged"])
            self.assertEqual(rep["accepted_rounds"], 2)
            self.assertEqual(rep["final_val_fuzz"]["passed_tests"], rep["final_val_fuzz"]["valid_tests"])

            # 4. Evaluate on UNSEEN eval_holdout corpus: before vs after!
            base_eval = evaluate_differential_fuzz(
                hspec, c_root, r_root, h_dir, eval_dir, tmp / "base_eval", shared_target_dir=tmp / "tgt"
            )
            after_eval = evaluate_differential_fuzz(
                hspec, c_root, Path(rep["repaired_rust_dir"]), h_dir, eval_dir, tmp / "after_eval", shared_target_dir=tmp / "tgt"
            )
            self.assertLess(base_eval["passed_tests"], base_eval["valid_tests"])
            self.assertEqual(after_eval["passed_tests"], after_eval["valid_tests"])
            self.assertFalse(after_eval["formally_proved"])

            # 5. Also verify direct_llm_repair_baseline works cleanly without verifier feedback
            def mock_direct(messages, cfg):
                return {"patches": [{"file": "src/lib.rs", "before": "return x; // BUG 1: should be -x", "after": "return -x;", "reason": "fix step_a"}]}

            d_rep = direct_llm_repair_baseline(
                harness_spec=hspec, c_root=c_root, rust_root=r_root, out_dir=tmp / "direct",
                llm_config=None, shared_target_dir=tmp / "tgt", max_attempts=1, transport=mock_direct,
            )
            self.assertTrue(d_rep["patch_compiled_and_passed_cargo"])
            self.assertTrue(d_rep["original_sources_unchanged"])
            self.assertFalse(d_rep["formally_proved"])


if __name__ == "__main__":
    unittest.main()
