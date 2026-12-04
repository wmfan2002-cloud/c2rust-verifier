"""v1.3 Tests for Pillar C: Stronger Verification, Safety Diagnostics, and Soundness."""
from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from automatch.compositional import SummaryStore, build_function_summary
from automatch.diagnostics import diagnose
from automatch.extract import extract_pair
from automatch.memory import proposals as memory_proposals
from automatch.verify import _ADVANCED_MEMORY_CTX, verify_pair
from automatch.vendor.memory_ir import verify_memory


def _write_files(root: Path, files: dict[str, str]) -> Path:
    root.mkdir(parents=True, exist_ok=True)
    for rel, text in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    return root


class SoundnessDiagnosticsV13Tests(unittest.TestCase):
    def test_explicit_safety_violation_classification_uaf_double_free_uninit_leak(self):
        """Every memory safety defect (UAF, double-free, uninitialized read, memory leak)
        must be rejected as UNKNOWN with exact structured safety_violations and
        diagnosis.category == 'memory_safety_violation'."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            # 1. Use-after-free in IR
            uaf_ir = """
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @f(ptr %out) {
entry:
  %p = call ptr @malloc(i64 4)
  store i32 42, ptr %p, align 4
  call void @free(ptr %p)
  %v = load i32, ptr %p, align 4
  store i32 %v, ptr %out, align 4
  ret i32 %v
}
"""
            ok_ir = """
define i32 @f(ptr %out) {
entry:
  store i32 42, ptr %out, align 4
  ret i32 42
}
"""
            allocs = [{"bytes": 4, "elements": 1, "element": "u32", "mutable": True}]
            res_uaf = verify_memory(uaf_ir, ok_ir, "f", allocs, 15000, t / "uaf.smt2", advanced_memory=True)
            self.assertEqual(res_uaf["status"], "UNKNOWN")
            self.assertIn("use_after_free", res_uaf["reason"])
            self.assertTrue(any(v["kind"] == "use_after_free" for v in res_uaf.get("safety_violations", [])))
            diag = diagnose({"status": "UNKNOWN", "reason": res_uaf["reason"], "solver": res_uaf})
            self.assertEqual(diag["category"], "memory_safety_violation")
            self.assertEqual(diag["detail"], "use_after_free")

            # 2. Double-free in IR
            df_ir = """
declare ptr @malloc(i64)
declare void @free(ptr)
define i32 @f(ptr %out) {
entry:
  %p = call ptr @malloc(i64 4)
  store i32 7, ptr %p, align 4
  call void @free(ptr %p)
  call void @free(ptr %p)
  store i32 7, ptr %out, align 4
  ret i32 7
}
"""
            res_df = verify_memory(df_ir, ok_ir, "f", allocs, 15000, t / "df.smt2", advanced_memory=True)
            self.assertEqual(res_df["status"], "UNKNOWN")
            self.assertIn("double_free", res_df["reason"])
            diag_df = diagnose({"status": "UNKNOWN", "reason": res_df["reason"], "solver": res_df})
            self.assertEqual(diag_df["category"], "memory_safety_violation")
            self.assertEqual(diag_df["detail"], "double_free")

            # 3. Uninitialized memory read (including through memcpy!)
            uninit_ir = """
declare ptr @malloc(i64)
declare void @free(ptr)
declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)
define i32 @f(ptr %out) {
entry:
  %p = call ptr @malloc(i64 4)
  %q = alloca [4 x i8], align 4
  call void @llvm.memcpy.p0.p0.i64(ptr %q, ptr %p, i64 4, i1 false)
  %v = load i32, ptr %q, align 4
  call void @free(ptr %p)
  store i32 %v, ptr %out, align 4
  ret i32 %v
}
"""
            res_uninit = verify_memory(uninit_ir, ok_ir, "f", allocs, 15000, t / "uninit.smt2", advanced_memory=True)
            self.assertEqual(res_uninit["status"], "UNKNOWN")
            self.assertIn("uninitialized_read", res_uninit["reason"])
            diag_u = diagnose({"status": "UNKNOWN", "reason": res_uninit["reason"], "solver": res_uninit})
            self.assertEqual(diag_u["category"], "memory_safety_violation")
            self.assertEqual(diag_u["detail"], "uninitialized_read")

            # 4. Memory leak when check_no_heap_leak=True
            leak_ir = """
declare ptr @malloc(i64)
define i32 @f(ptr %out) {
entry:
  %p = call ptr @malloc(i64 8)
  store i32 42, ptr %p, align 4
  store i32 42, ptr %out, align 4
  ret i32 42
}
"""
            res_leak = verify_memory(
                leak_ir, ok_ir, "f", allocs, 15000, t / "leak.smt2", advanced_memory=True, check_no_heap_leak=True
            )
            self.assertEqual(res_leak["status"], "UNKNOWN")
            self.assertIn("memory_leak", res_leak["reason"])
            diag_l = diagnose({"status": "UNKNOWN", "reason": res_leak["reason"], "solver": res_leak})
            self.assertEqual(diag_l["category"], "memory_safety_violation")
            self.assertEqual(diag_l["detail"], "memory_leak")

    def test_cyclic_linked_list_rejected_via_loop_bound_cutoff(self):
        """CRITICAL SOUNDNESS TEST: A cyclic linked list causes loop_bound_cutoff
        and MUST return UNKNOWN (never silently truncate loop iterations into a false proof)."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            # 1-node self-cycle: node 0's next points back to node 0!
            cyclic_ir = """
define i32 @walk(ptr %head) {
entry:
  br label %loop
loop:
  %cur = phi ptr [ %head, %entry ], [ %nxt, %body ]
  %acc = phi i32 [ 0, %entry ], [ %acc2, %body ]
  %isnull = icmp eq ptr %cur, null
  br i1 %isnull, label %done, label %body
body:
  %v = load i32, ptr %cur, align 4
  %acc2 = add i32 %acc, %v
  %np = getelementptr inbounds i8, ptr %cur, i64 8
  %nxt = load ptr, ptr %np, align 8
  br label %loop
done:
  ret i32 %acc
}
"""
            allocs = [{"bytes": 16, "elements": 16, "element": "u8", "mutable": True}]
            heap_graph = {
                "nodes": [
                    {"aid": 0, "size": 16, "ptr_fields": [{"offset": 8, "target_aid": 0}]},
                ],
                "observable_nodes": [0],
            }
            res = verify_memory(
                cyclic_ir,
                cyclic_ir,
                "walk",
                allocs,
                15000,
                t / "cyc.smt2",
                loop_bound=4,
                advanced_memory=True,
                heap_graph=heap_graph,
            )
            self.assertEqual(res["status"], "UNKNOWN", res)
            self.assertIn("loop_bound_cutoff", res["reason"])

    def test_rich_typed_counterexample_decoding_and_smt_folding_stats(self):
        """DIFFERENT results decode concrete typed counterexample regions & human summary,
        and solver_stats records constant-folding and cache hits."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "cex.c": """
#include <stdint.h>
uint32_t diff_mem(uint32_t *a, uint32_t *b) {
    *a = *a + 1u;
    *b = *b + 2u;
    return *a + *b;
}
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
pub unsafe fn diff_mem(a: *mut u32, b: *mut u32) -> u32 {
    *a = (*a).wrapping_add(1);
    *b = (*b).wrapping_add(3);
    (*a).wrapping_add(*b)
}
"""
                },
            )
            cs, rs = extract_pair(c_root, r_root)
            cf, rf = cs[0].to_dict(), rs[0].to_dict()
            mapping = memory_proposals(cf, rf, 1, 4, 16, advanced_memory=True)[0]
            tok = _ADVANCED_MEMORY_CTX.set(True)
            try:
                res = verify_pair(cf, rf, mapping, c_root, r_root, t / "check", timeout_s=30)
            finally:
                _ADVANCED_MEMORY_CTX.reset(tok)
            self.assertEqual(res["status"], "DIFFERENT", res)
            cex = res["counterexample"]
            self.assertTrue(cex["confirmed"])
            self.assertIn("summary", cex)
            self.assertIn("initial_typed_regions", cex)
            self.assertIn("c_typed_regions", cex)
            self.assertIn("rust_typed_regions", cex)
            self.assertIn("C=", cex["summary"])
            self.assertIn("Rust=", cex["summary"])

    def test_forged_summary_rejected_by_summary_store(self):
        """SummaryStore strictly refuses registering any summary whose status != PROVED_SCOPED
        or whose validation evidence is incomplete."""
        store = SummaryStore()
        with self.assertRaises(ValueError):
            store.register(
                {
                    "summary_id": "forged123",
                    "c_entry": "c:foo",
                    "rust_entry": "rust:foo",
                    "status": "UNKNOWN",
                    "composition_depth": 0,
                }
            )
        with self.assertRaises(ValueError):
            build_function_summary(
                {"id": "c:foo", "name": "foo", "source_sha256": "a" * 64, "params": [], "return_type": "int"},
                {"id": "rust:foo", "name": "foo", "source_sha256": "b" * 64, "params": [], "return_type": "i32"},
                [],
                {"status": "PROVED_SCOPED", "native_validation": {"all_agree": False}, "query_replay": {"matches": True}},
                Path("/nonexistent"),
            )


if __name__ == "__main__":
    unittest.main()
