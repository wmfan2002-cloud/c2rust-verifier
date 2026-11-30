"""Unit & integration tests for v1.5 differential fuzzing & corpus management.

Covers:
  - SanitizerCoverage mutational corpus generation + SHA-256 deduplication/freezing
  - Corpus integrity check detecting 1-byte tampering
  - Exact llvm-cov C line & branch coverage measurement filtered to target C sources
  - 4-way classification: PASS (`DIFFERENTIAL_FUZZ_PASS_UNPROVED`, `formally_proved: False`),
    `DIFFERENTIAL_FUZZ_MISMATCH`, `DIFFERENTIAL_FUZZ_MEMORY_VIOLATION` (Rust panic),
    and `C_ORACLE_UB_SKIPPED` (never blamed on Rust!)
"""
from __future__ import annotations

import json
import tempfile
import unittest
from pathlib import Path

from automatch.diff_fuzz import evaluate_differential_fuzz, generate_heldout_corpus
from automatch.fuzz_corpus import deduplicate_and_freeze_corpus, verify_frozen_corpus


def _write_mini_repo(root: Path, *, rust_body: str, c_ub_on_magic: bool = False) -> tuple[Path, Path, Path, dict]:
    c_root = root / "c"
    r_root = root / "rust"
    h_dir = root / "harness"
    (c_root).mkdir(parents=True)
    (r_root / "src").mkdir(parents=True)
    (h_dir / "seeds").mkdir(parents=True)

    c_src = """#include <stdint.h>
#include <stddef.h>
int32_t mini_calc(const uint8_t *buf, size_t n) {
    if (n == 0) return 0;
    int32_t acc = 0;
    for (size_t i = 0; i < n; i++) {
        if (buf[i] > 200) acc += (int32_t)buf[i] * 2;
        else if (buf[i] > 100) acc -= (int32_t)buf[i];
        else acc += (int32_t)buf[i];
    }
    return acc;
}
"""
    (c_root / "mini.c").write_text(c_src, encoding="utf-8")

    (r_root / "Cargo.toml").write_text(
        '[package]\nname = "mini_rs"\nversion = "0.1.0"\nedition = "2021"\n',
        encoding="utf-8",
    )
    (r_root / "src/lib.rs").write_text(rust_body, encoding="utf-8")

    ub_block = "if (size > 0 && data[0] == 0xFE) { out->status = 2; return; }\n" if c_ub_on_magic else ""
    (h_dir / "c_harness.c").write_text(
        f"""#include <stdint.h>
#include <stddef.h>
extern int32_t mini_calc(const uint8_t *buf, size_t n);
typedef struct {{ int32_t status; int64_t ret_code; uint64_t out_hash; uint32_t out_len; uint8_t preview[64]; char note[128]; }} DiffOutcome;
void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {{
    {ub_block}
    int32_t r = mini_calc(data, size);
    out->status = 0;
    out->ret_code = r;
    out->out_hash = (uint64_t)(uint32_t)r;
    out->out_len = 4;
}}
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
        let r = mini_rs::mini_calc(slice);
        out_ref.status = 0;
        out_ref.ret_code = r as i64;
        out_ref.out_hash = (r as u32) as u64;
        out_ref.out_len = 4;
    }));
    if res.is_err() {
        out_ref.status = 1;
        let msg = b"rust panic caught";
        out_ref.note[..msg.len()].copy_from_slice(msg);
    }
}
""",
        encoding="utf-8",
    )
    (h_dir / "seeds/s0.bin").write_bytes(b"")
    (h_dir / "seeds/s1.bin").write_bytes(bytes([10, 150, 220]))
    if c_ub_on_magic:
        (h_dir / "seeds/s_ub.bin").write_bytes(bytes([0xFE, 1, 2]))

    spec = {
        "name": "mini",
        "c_sources": ["mini.c"],
        "c_includes": ["."],
        "c_flags": ["-std=c11"],
        "coverage_files": ["mini.c"],
        "c_harness": "c_harness.c",
        "rust_bridge": "rust_bridge.rs",
        "rust_crate_name": "mini_rs",
        "seed_dir": "seeds",
    }
    (h_dir / "harness.json").write_text(json.dumps(spec), encoding="utf-8")
    return c_root, r_root, h_dir, spec


class TestDiffFuzzV15(unittest.TestCase):
    def test_corpus_dedup_and_tamper_detection(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            raw = root / "raw"
            raw.mkdir()
            (raw / "a.bin").write_bytes(b"hello")
            (raw / "b.bin").write_bytes(b"hello")  # duplicate
            (raw / "c.bin").write_bytes(b"world")
            frozen = root / "frozen"
            man = deduplicate_and_freeze_corpus(raw, frozen)
            self.assertEqual(man["deduplicated_count"], 2)
            self.assertEqual(man["duplicates_removed"], 1)
            v1 = verify_frozen_corpus(frozen)
            self.assertTrue(v1["verified"])
            # Tamper 1 byte -> integrity MUST fail
            first_file = frozen / man["files"][0]["name"]
            first_file.write_bytes(first_file.read_bytes() + b"!")
            v2 = verify_frozen_corpus(frozen)
            self.assertFalse(v2["verified"])
            self.assertTrue(any(m.startswith("sha256:") for m in v2["mismatches"]))

    def test_pass_unproved_soundness_and_coverage(self):
        rust_ok = """pub fn mini_calc(buf: &[u8]) -> i32 {
    let mut acc: i32 = 0;
    for &b in buf {
        if b > 200 { acc = acc.wrapping_add((b as i32).wrapping_mul(2)); }
        else if b > 100 { acc = acc.wrapping_sub(b as i32); }
        else { acc = acc.wrapping_add(b as i32); }
    }
    acc
}
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            c_root, r_root, h_dir, spec = _write_mini_repo(root, rust_body=rust_ok)
            gen = generate_heldout_corpus(spec, c_root, h_dir, root / "gen", iters=400, max_len=32, max_corpus=50)
            self.assertTrue(gen["coverage"]["ok"])
            self.assertGreaterEqual(gen["coverage"]["line_coverage_pct"], 95.0)
            self.assertTrue(gen["coverage"]["meets_80pct_line_coverage"])

            res = evaluate_differential_fuzz(spec, c_root, r_root, h_dir, Path(gen["frozen_corpus_dir"]), root / "eval", coverage_info=gen["coverage"])
            self.assertEqual(res["status"], "DIFFERENTIAL_FUZZ_PASS_UNPROVED")
            # NON-NEGOTIABLE SOUNDNESS INVARIANT
            self.assertFalse(res["formally_proved"])
            self.assertFalse(res["formal_equivalence_claimed"])
            self.assertEqual(res["semantic_mismatches"], 0)
            self.assertEqual(res["rust_memory_or_panic_violations"], 0)
            self.assertEqual(res["passed_tests"], res["valid_tests"])

    def test_semantic_mismatch_and_rust_panic_and_c_ub_isolation(self):
        rust_bug = """pub fn mini_calc(buf: &[u8]) -> i32 {
    let mut acc: i32 = 0;
    for &b in buf {
        if b > 200 { acc = acc.wrapping_add(b as i32); } // bug: missing * 2
        else if b > 100 { acc = acc.wrapping_sub(b as i32); }
        else { acc = acc.wrapping_add(b as i32); }
    }
    acc
}
"""
        rust_panic = """pub fn mini_calc(buf: &[u8]) -> i32 {
    if buf.iter().any(|&b| b > 200) { panic!("boom on >200"); }
    0
}
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            c_root, r_bug, h_dir, spec = _write_mini_repo(root, rust_body=rust_bug, c_ub_on_magic=True)
            # Build corpus explicitly including UB seed + normal seeds
            raw = root / "raw_c"
            raw.mkdir()
            (raw / "ok1.bin").write_bytes(bytes([5, 120, 210]))
            (raw / "ok2.bin").write_bytes(bytes([1, 2, 3]))
            (raw / "c_ub.bin").write_bytes(bytes([0xFE, 9, 9]))
            frozen = root / "frozen_c"
            deduplicate_and_freeze_corpus(raw, frozen)

            # 1. Semantic mismatch + C UB skipped cleanly
            res_m = evaluate_differential_fuzz(spec, c_root, r_bug, h_dir, frozen, root / "eval_m")
            self.assertEqual(res_m["status"], "DIFFERENTIAL_FUZZ_MISMATCH")
            self.assertGreaterEqual(res_m["semantic_mismatches"], 1)
            self.assertEqual(res_m["c_oracle_ub_skips"], 1)
            self.assertEqual(res_m["rust_memory_or_panic_violations"], 0)
            self.assertFalse(res_m["formally_proved"])

            # 2. Rust panic classified as DIFFERENTIAL_FUZZ_MEMORY_VIOLATION
            r_pan = root / "rust_panic"
            (r_pan / "src").mkdir(parents=True)
            (r_pan / "Cargo.toml").write_text((r_bug / "Cargo.toml").read_text(), encoding="utf-8")
            (r_pan / "src/lib.rs").write_text(rust_panic, encoding="utf-8")
            res_p = evaluate_differential_fuzz(spec, c_root, r_pan, h_dir, frozen, root / "eval_p")
            self.assertEqual(res_p["status"], "DIFFERENTIAL_FUZZ_MEMORY_VIOLATION")
            self.assertGreaterEqual(res_p["rust_memory_or_panic_violations"], 1)
            self.assertEqual(res_p["c_oracle_ub_skips"], 1)


if __name__ == "__main__":
    unittest.main()
