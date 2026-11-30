"""Unit & integration tests for v1.5 fuzzing-first + DeepSeek-assisted repair gates."""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from automatch.diff_fuzz import generate_heldout_corpus
from automatch.fuzz_repair import fuzz_guided_repair


def _make_buggy_crate(root: Path) -> tuple[Path, Path, Path, dict]:
    c_root = root / "c"
    r_root = root / "rust"
    h_dir = root / "harness"
    c_root.mkdir(parents=True)
    (r_root / "src").mkdir(parents=True)
    (h_dir / "seeds").mkdir(parents=True)

    (c_root / "clamp.c").write_text(
        """#include <stdint.h>
int32_t clamp_sum(int32_t x, int32_t limit) {
    if (x < 0) return 0;
    if (x <= limit) return x;
    return limit;
}
""",
        encoding="utf-8",
    )
    (r_root / "Cargo.toml").write_text(
        '[package]\nname = "clamp_rs"\nversion = "0.1.0"\nedition = "2021"\n',
        encoding="utf-8",
    )
    # Bug: uses `x < limit` instead of `x <= limit` AND returns `limit + 1` on >= limit!
    (r_root / "src/lib.rs").write_text(
        """pub fn clamp_sum(x: i32, limit: i32) -> i32 {
    if x < 0 { return 0; }
    if x < limit { return x; }
    limit.wrapping_add(1)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_neg() { assert_eq!(clamp_sum(-5, 10), 0); }
    #[test]
    fn test_in_range() { assert_eq!(clamp_sum(3, 10), 3); }
}
""",
        encoding="utf-8",
    )
    (h_dir / "c_harness.c").write_text(
        """#include <stdint.h>
#include <stddef.h>
extern int32_t clamp_sum(int32_t x, int32_t limit);
typedef struct { int32_t status; int64_t ret_code; uint64_t out_hash; uint32_t out_len; uint8_t preview[64]; char note[128]; } DiffOutcome;
void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    int32_t x = size > 0 ? (int32_t)(int8_t)data[0] : 0;
    int32_t lim = size > 1 ? (int32_t)(data[1] % 64u) : 10;
    int32_t r = clamp_sum(x, lim);
    out->status = 0;
    out->ret_code = r;
    out->out_hash = (uint64_t)(uint32_t)r;
    out->out_len = 4;
}
""",
        encoding="utf-8",
    )
    (h_dir / "rust_bridge.rs").write_text(
        """use std::panic::{catch_unwind, AssertUnwindSafe};
#[repr(C)]
pub struct DiffOutcome { pub status: i32, pub ret_code: i64, pub out_hash: u64, pub out_len: u32, pub preview: [u8; 64], pub note: [u8; 128] }
#[no_mangle]
pub unsafe extern "C" fn diff_rust_candidate(data: *const u8, size: usize, out: *mut DiffOutcome) {
    let out_ref = &mut *out;
    let slice = if data.is_null() || size == 0 { &[][..] } else { std::slice::from_raw_parts(data, size) };
    let res = catch_unwind(AssertUnwindSafe(|| {
        let x = if !slice.is_empty() { (slice[0] as i8) as i32 } else { 0 };
        let lim = if slice.len() > 1 { (slice[1] % 64) as i32 } else { 10 };
        let r = clamp_rs::clamp_sum(x, lim);
        out_ref.status = 0;
        out_ref.ret_code = r as i64;
        out_ref.out_hash = (r as u32) as u64;
        out_ref.out_len = 4;
    }));
    if res.is_err() { out_ref.status = 1; }
}
""",
        encoding="utf-8",
    )
    (h_dir / "seeds/s1.bin").write_bytes(bytes([250, 10]))  # negative x
    (h_dir / "seeds/s2.bin").write_bytes(bytes([5, 10]))    # x < limit
    (h_dir / "seeds/s3.bin").write_bytes(bytes([10, 10]))   # x == limit
    (h_dir / "seeds/s4.bin").write_bytes(bytes([40, 10]))   # x > limit

    spec = {
        "name": "clamp_mini",
        "c_sources": ["clamp.c"],
        "c_includes": ["."],
        "c_flags": ["-std=c11"],
        "coverage_files": ["clamp.c"],
        "c_harness": "c_harness.c",
        "rust_bridge": "rust_bridge.rs",
        "rust_crate_name": "clamp_rs",
        "seed_dir": "seeds",
    }
    (h_dir / "harness.json").write_text(json.dumps(spec), encoding="utf-8")
    return c_root, r_root, h_dir, spec


class TestFuzzDeepSeekRepairV15(unittest.TestCase):
    def test_deepseek_mock_gates_reject_bad_and_accept_proved_patch(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            c_root, r_root, h_dir, spec = _make_buggy_crate(root)
            gen = generate_heldout_corpus(spec, c_root, h_dir, root / "corpus", iters=300, max_len=16, max_corpus=40)
            frozen = Path(gen["frozen_corpus_dir"])

            # 1. Mock DeepSeek proposes:
            #    (a) Forbidden patch touching Cargo.toml -> MUST BE REJECTED
            #    (b) Regression patch breaking negative-input tests -> MUST BE REJECTED
            #    (c) Correct patch -> MUST BE ACCEPTED, passing Cargo test + 100% held-out corpus + formal gate!
            seen_prompts: list[str] = []

            def mock_deepseek_transport(messages, _cfg):
                seen_prompts.append(messages[-1]["content"])
                return {
                    "patches": [
                        {
                            "file": "Cargo.toml",
                            "before": 'name = "clamp_rs"',
                            "after": 'name = "hacked"',
                            "reason": "illegal manifest tamper",
                        },
                        {
                            "file": "src/lib.rs",
                            "before": "if x < 0 { return 0; }",
                            "after": "if x < 0 { return -999; }",
                            "reason": "regresses unit tests and fuzz tests",
                        },
                        {
                            "file": "src/lib.rs",
                            "before": "if x < limit { return x; }\n    limit.wrapping_add(1)",
                            "after": "if x <= limit { return x; }\n    limit",
                            "reason": "Fix boundary <= and remove spurious +1 on clamped limit.",
                        },
                    ]
                }

            # Gate 3 formal verifier checks actual repaired source via simple predicate (real cvc5 tested in TestOwnershipAndIoV15)
            def formal_gate_accept(cand_rust: Path, _out: Path) -> dict:
                src = (cand_rust / "src/lib.rs").read_text(encoding="utf-8")
                if "if x <= limit { return x; }" in src and "wrapping_add(1)" not in src:
                    return {"status": "PROVED_SCOPED"}
                return {"status": "DIFFERENT", "reason": "counterexample"}

            rep = fuzz_guided_repair(
                harness_spec=spec,
                c_root=c_root,
                rust_root=r_root,
                harness_dir=h_dir,
                frozen_corpus_dir=frozen,
                out_dir=root / "repair_full",
                shared_target_dir=root / "shared_target",
                max_patches=4,
                deepseek_transport=mock_deepseek_transport,
                formal_verify_fn=formal_gate_accept,
            )
            self.assertTrue(rep["original_sources_unchanged"])
            self.assertEqual(rep["status"], "REPAIRED_FORMALLY_PROVED")
            self.assertTrue(rep["formally_proved"])
            self.assertEqual(rep["repaired_fuzz"]["pass_rate_pct"], 100.0)
            self.assertEqual(rep["accepted_patch"]["kind"], "deepseek_fuzz_repair")
            # First two attempts MUST have been rejected by safety & regression gates
            self.assertFalse(rep["attempts"][0]["accepted"])
            self.assertIn("outside library source", rep["attempts"][0]["rejection_reason"])
            self.assertFalse(rep["attempts"][1]["accepted"])
            self.assertIn("cargo_test_regression", rep["attempts"][1]["rejection_reason"])
            # Verify prompt sent C source & fuzz summary, never #[cfg(test)] block
            self.assertTrue(seen_prompts)
            self.assertIn("clamp_sum", seen_prompts[0])
            self.assertNotIn("test_neg", seen_prompts[0])

            # 2. If formal gate FAILS (returns UNKNOWN), even a 100%-fuzz-passing patch MUST BE REJECTED!
            def formal_gate_reject(_cand_rust: Path, _out: Path) -> dict:
                return {"status": "UNKNOWN", "reason": "unproved contract"}

            rep_rej = fuzz_guided_repair(
                harness_spec=spec,
                c_root=c_root,
                rust_root=r_root,
                harness_dir=h_dir,
                frozen_corpus_dir=frozen,
                out_dir=root / "repair_formal_rej",
                shared_target_dir=root / "shared_target",
                max_patches=3,
                deepseek_transport=mock_deepseek_transport,
                formal_verify_fn=formal_gate_reject,
            )
            self.assertEqual(rep_rej["status"], "UNREPAIRED")
            self.assertFalse(rep_rej["formally_proved"])
            self.assertTrue(any("formal_smt_gate_failed" in str(a.get("rejection_reason")) for a in rep_rej["attempts"]))


if __name__ == "__main__":
    unittest.main()
