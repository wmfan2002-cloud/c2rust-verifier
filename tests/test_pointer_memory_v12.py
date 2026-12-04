import json
from pathlib import Path
import tempfile
import unittest

from automatch.extract import extract_pair
from automatch.memory import proposals as memory_proposals, verify as verify_memory_rel
from automatch.pipeline import main as run_pipeline
from automatch.verify import verify_pair


class PointerMemoryV12Tests(unittest.TestCase):
    def _extract_maps(self, c_code, r_code):
        tmp = tempfile.TemporaryDirectory()
        root = Path(tmp.name)
        (root / "c").mkdir()
        (root / "r").mkdir()
        (root / "c/mem.c").write_text(c_code)
        (root / "r/mem.rs").write_text(r_code)
        cs, rs = extract_pair(root / "c", root / "r")
        return tmp, root, {f.name: f.to_dict() for f in cs}, {f.name: f.to_dict() for f in rs}

    def test_aliased_and_disjoint_update_proved_scoped(self):
        c_code = """
#include <stdint.h>
void update(int32_t *a, int32_t *b) {
    *a = (int32_t)((uint32_t)*a + 5u);
    *b = (int32_t)((uint32_t)*b + (uint32_t)*a);
}
"""
        r_code = """
pub unsafe fn update(a: *mut i32, b: *mut i32) {
    *a = (*a).wrapping_add(5);
    *b = (*b).wrapping_add(*a);
}
"""
        tmp, root, c_map, r_map = self._extract_maps(c_code, r_code)
        try:
            props = memory_proposals(c_map["update"], r_map["update"], bound=1, advanced_memory=True)
            self.assertTrue(props)
            rel = props[0]
            self.assertTrue(rel.get("allow_aliasing"))
            res = verify_memory_rel(c_map["update"], r_map["update"], rel, root / "c", root / "r", root / "out", timeout_s=30)
            self.assertEqual(res["status"], "PROVED_SCOPED")
            topos = [e["topology"] for e in res["extent_results"]]
            self.assertIn("disjoint", topos)
            self.assertIn("aliased_0_1", topos)
        finally:
            tmp.cleanup()

    def test_alias_divergence_caught_as_different(self):
        c_code = """
#include <stdint.h>
void update_bug(int32_t *a, int32_t *b) {
    *a = (int32_t)((uint32_t)*a + (uint32_t)*b);
    *b = (int32_t)((uint32_t)*a + (uint32_t)*b);
}
"""
        r_code = """
pub unsafe fn update_bug(a: *mut i32, b: *mut i32) {
    let va = *a;
    let vb = *b;
    *a = va.wrapping_add(vb);
    *b = va.wrapping_add(vb).wrapping_add(vb);
}
"""
        tmp, root, c_map, r_map = self._extract_maps(c_code, r_code)
        try:
            # Disjoint-only (v1.1) sees them as equivalent when a != b
            props_v11 = memory_proposals(c_map["update_bug"], r_map["update_bug"], bound=1, advanced_memory=False)
            res_v11 = verify_memory_rel(c_map["update_bug"], r_map["update_bug"], props_v11[0], root / "c", root / "r", root / "out-v11", timeout_s=30)
            self.assertEqual(res_v11["status"], "PROVED_SCOPED")

            # Alias-aware (v1.2) detects divergence when a == b!
            props_v12 = memory_proposals(c_map["update_bug"], r_map["update_bug"], bound=1, advanced_memory=True)
            self.assertTrue(props_v12[0].get("allow_aliasing"))
            res_v12 = verify_memory_rel(c_map["update_bug"], r_map["update_bug"], props_v12[0], root / "c", root / "r", root / "out-v12", timeout_s=30)
            self.assertEqual(res_v12["status"], "DIFFERENT")
            self.assertEqual(res_v12["counterexample"]["topology_mode"], "aliased")
            self.assertTrue(res_v12["counterexample"]["confirmed"])
        finally:
            tmp.cleanup()

    def test_pointer_equality_and_cross_alloc_select(self):
        c_code = """
#include <stdint.h>
int32_t select_update(int32_t *a, int32_t *b, int32_t choose_a) {
    int32_t *t = choose_a ? a : b;
    *t = (int32_t)((uint32_t)*t + 7u);
    return (a == b) ? 1 : 0;
}
"""
        r_code = """
pub unsafe fn select_update(a: *mut i32, b: *mut i32, choose_a: i32) -> i32 {
    let t = if choose_a != 0 { a } else { b };
    *t = (*t).wrapping_add(7);
    if a == b { 1 } else { 0 }
}
"""
        tmp, root, c_map, r_map = self._extract_maps(c_code, r_code)
        try:
            props = memory_proposals(c_map["select_update"], r_map["select_update"], bound=1, advanced_memory=True)
            self.assertTrue(props)
            res = verify_memory_rel(c_map["select_update"], r_map["select_update"], props[0], root / "c", root / "r", root / "out", timeout_s=30)
            self.assertEqual(res["status"], "PROVED_SCOPED")
            self.assertEqual(len(res["extent_results"]), 2)
        finally:
            tmp.cleanup()

    def test_nullable_pointers_guarded_option_different_and_unguarded(self):
        c_code = """
#include <stdint.h>
#include <stddef.h>
int32_t read_or_default(const int32_t *p, int32_t fallback) {
    if (p == NULL) return fallback;
    return *p;
}
int32_t read_or_default_diff(const int32_t *p, int32_t fallback) {
    if (p == NULL) return fallback;
    return *p;
}
int32_t read_unguarded(const int32_t *p, int32_t fallback) {
    (void)fallback;
    return *p;
}
"""
        r_code = """
pub unsafe fn read_or_default(p: *const i32, fallback: i32) -> i32 {
    if p.is_null() { fallback } else { *p }
}
pub fn read_or_default_opt(p: Option<&i32>, fallback: i32) -> i32 {
    match p {
        Some(v) => *v,
        None => fallback,
    }
}
pub unsafe fn read_or_default_diff(p: *const i32, _fallback: i32) -> i32 {
    if p.is_null() { 0 } else { *p }
}
pub unsafe fn read_unguarded(p: *const i32, fallback: i32) -> i32 {
    if p.is_null() { fallback } else { *p }
}
"""
        tmp, root, c_map, r_map = self._extract_maps(c_code, r_code)
        try:
            # 1. Raw nullable pointer equivalent
            p1 = memory_proposals(c_map["read_or_default"], r_map["read_or_default"], bound=1, advanced_memory=True)
            self.assertTrue(p1 and p1[0]["buffers"][0].get("nullable"))
            r1 = verify_memory_rel(c_map["read_or_default"], r_map["read_or_default"], p1[0], root / "c", root / "r", root / "out1", timeout_s=30)
            self.assertEqual(r1["status"], "PROVED_SCOPED")
            self.assertIn("null_0", [e["topology"] for e in r1["extent_results"]])

            # 2. Idiomatic Rust Option<&i32>
            p2 = memory_proposals(c_map["read_or_default"], r_map["read_or_default_opt"], bound=1, advanced_memory=True)
            self.assertTrue(p2 and p2[0]["buffers"][0].get("nullable"))
            r2 = verify_memory_rel(c_map["read_or_default"], r_map["read_or_default_opt"], p2[0], root / "c", root / "r", root / "out2", timeout_s=30)
            self.assertEqual(r2["status"], "PROVED_SCOPED")

            # 3. Null branch divergence -> DIFFERENT with confirmed witness
            p3 = memory_proposals(c_map["read_or_default_diff"], r_map["read_or_default_diff"], bound=1, advanced_memory=True)
            r3 = verify_memory_rel(c_map["read_or_default_diff"], r_map["read_or_default_diff"], p3[0], root / "c", root / "r", root / "out3", timeout_s=30)
            self.assertEqual(r3["status"], "DIFFERENT")
            self.assertEqual(r3["counterexample"]["topology"], "null_0")

            # 4. Unguarded C null dereference -> UNKNOWN (memory safety caught before replay)
            p4 = memory_proposals(c_map["read_unguarded"], r_map["read_unguarded"], bound=1, advanced_memory=True)
            self.assertTrue(p4 and p4[0]["buffers"][0].get("nullable"))
            r4 = verify_memory_rel(c_map["read_unguarded"], r_map["read_unguarded"], p4[0], root / "c", root / "r", root / "out4", timeout_s=30)
            self.assertEqual(r4["status"], "UNKNOWN")
        finally:
            tmp.cleanup()

    def test_bounded_heap_alloc_free_and_uninit_uaf_rejection(self):
        c_code = """
#include <stdint.h>
#include <stdlib.h>

__attribute__((noinline))
static int32_t *alloc_pair(void) {
    return (int32_t *)malloc(8);
}

int32_t heap_xor(int32_t x, int32_t y) {
    int32_t *p = (int32_t *)calloc(2, sizeof(int32_t));
    if (!p) return 0;
    p[0] = x;
    p[1] = y;
    int32_t out = p[0] ^ p[1];
    free(p);
    return out;
}

int32_t heap_uninit_bug(int32_t x) {
    int32_t *p = alloc_pair();
    if (!p) return 0;
    p[0] = x;
    int32_t out = p[1];
    free(p);
    return out;
}

int32_t heap_uaf_bug(int32_t x) {
    int32_t *p = alloc_pair();
    if (!p) return 0;
    p[0] = x;
    free(p);
    return p[0];
}
"""
        r_code = """
pub fn heap_xor(x: i32, y: i32) -> i32 {
    let b = Box::new([x, y]);
    b[0] ^ b[1]
}
pub fn heap_uninit_bug(x: i32) -> i32 {
    x
}
pub fn heap_uaf_bug(x: i32) -> i32 {
    x
}
"""
        tmp, root, c_map, r_map = self._extract_maps(c_code, r_code)
        try:
            res_ok = verify_pair(
                c_map["heap_xor"], r_map["heap_xor"],
                [{"c_arg": "x", "rust_arg": "x"}, {"c_arg": "y", "rust_arg": "y"}],
                root / "c", root / "r", root / "out-ok", timeout_s=30,
            )
            self.assertEqual(res_ok["status"], "PROVED_SCOPED")

            res_uninit = verify_pair(
                c_map["heap_uninit_bug"], r_map["heap_uninit_bug"],
                [{"c_arg": "x", "rust_arg": "x"}],
                root / "c", root / "r", root / "out-uninit", timeout_s=30,
            )
            self.assertEqual(res_uninit["status"], "UNKNOWN")

            res_uaf = verify_pair(
                c_map["heap_uaf_bug"], r_map["heap_uaf_bug"],
                [{"c_arg": "x", "rust_arg": "x"}],
                root / "c", root / "r", root / "out-uaf", timeout_s=30,
            )
            self.assertEqual(res_uaf["status"], "UNKNOWN")
        finally:
            tmp.cleanup()

    def test_compositional_pointer_mutating_helper_with_aliasing(self):
        c_code = """
#include <stdint.h>

__attribute__((noinline))
void add_in_place(int32_t *p, int32_t delta) {
    *p = (int32_t)((uint32_t)*p + (uint32_t)delta);
}

void add_both(int32_t *a, int32_t *b, int32_t delta) {
    add_in_place(a, delta);
    add_in_place(b, (int32_t)((uint32_t)delta + 1u));
}
"""
        r_code = """
#[inline(never)]
pub unsafe fn add_in_place(p: *mut i32, delta: i32) {
    *p = (*p).wrapping_add(delta);
}

pub unsafe fn add_both(a: *mut i32, b: *mut i32, delta: i32) {
    add_in_place(a, delta);
    add_in_place(b, delta.wrapping_add(1));
}
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "c").mkdir()
            (root / "r").mkdir()
            (root / "c/m.c").write_text(c_code)
            (root / "r/m.rs").write_text(r_code)

            out_no = root / "out-no"
            rc1 = run_pipeline([
                "--project", "pm_comp",
                "--c-root", str(root / "c"),
                "--rust-root", str(root / "r"),
                "--out", str(out_no),
                "--no-compositional",
                "--advanced-memory",
                "--k", "1",
                "--rounds", "1",
                "--permutations", "1",
                "--timeout", "30",
            ])
            self.assertEqual(rc1, 0)
            cov_no = json.loads((out_no / "verification-coverage.json").read_text())
            self.assertEqual(cov_no["functions_with_scoped_candidate_proof"], 1)

            out_yes = root / "out-yes"
            rc2 = run_pipeline([
                "--project", "pm_comp",
                "--c-root", str(root / "c"),
                "--rust-root", str(root / "r"),
                "--out", str(out_yes),
                "--compositional",
                "--advanced-memory",
                "--k", "1",
                "--rounds", "1",
                "--permutations", "1",
                "--timeout", "30",
            ])
            self.assertEqual(rc2, 0)
            cov_yes = json.loads((out_yes / "verification-coverage.json").read_text())
            self.assertEqual(cov_yes["functions_with_scoped_candidate_proof"], 2)
            self.assertEqual(cov_yes["compositional_verification"]["functions_proved_compositionally"], 1)

    def test_symbolic_heap_ir_malloc_free_double_free_and_uaf(self):
        from automatch.vendor.memory_ir import verify_memory

        c_ok = """
define i32 @automatch_entry(i32 %x, i32 %y) {
entry:
  %p = call noalias ptr @malloc(i64 8)
  store i32 %x, ptr %p, align 4
  %p1 = getelementptr inbounds i32, ptr %p, i64 1
  store i32 %y, ptr %p1, align 4
  %a = load i32, ptr %p, align 4
  %b = load i32, ptr %p1, align 4
  %res = add i32 %a, %b
  call void @free(ptr %p)
  ret i32 %res
}
"""
        r_ok = """
define i32 @automatch_entry(i32 %x, i32 %y) {
entry:
  %p = call noalias ptr @_RNvCs_7___rustc12___rust_alloc(i64 8, i64 4)
  store i32 %x, ptr %p, align 4
  %p1 = getelementptr inbounds i32, ptr %p, i64 1
  store i32 %y, ptr %p1, align 4
  %a = load i32, ptr %p, align 4
  %b = load i32, ptr %p1, align 4
  %res = add i32 %a, %b
  call void @_RNvCs_7___rustc14___rust_dealloc(ptr %p, i64 8, i64 4)
  ret i32 %res
}
"""
        c_uninit = """
define i32 @automatch_entry(i32 %x, i32 %y) {
entry:
  %p = call noalias ptr @malloc(i64 8)
  store i32 %x, ptr %p, align 4
  %p1 = getelementptr inbounds i32, ptr %p, i64 1
  %b = load i32, ptr %p1, align 4
  call void @free(ptr %p)
  ret i32 %b
}
"""
        c_uaf = """
define i32 @automatch_entry(i32 %x, i32 %y) {
entry:
  %p = call noalias ptr @malloc(i64 8)
  store i32 %x, ptr %p, align 4
  call void @free(ptr %p)
  %a = load i32, ptr %p, align 4
  ret i32 %a
}
"""
        c_double_free = """
define i32 @automatch_entry(i32 %x, i32 %y) {
entry:
  %p = call noalias ptr @malloc(i64 8)
  store i32 %x, ptr %p, align 4
  call void @free(ptr %p)
  call void @free(ptr %p)
  ret i32 %x
}
"""
        with tempfile.TemporaryDirectory() as td:
            out = Path(td)
            res_ok = verify_memory(c_ok, r_ok, "automatch_entry", [], 10000, out / "ok.smt2")
            self.assertEqual(res_ok["status"], "PROVED_SCOPED")

            res_uninit = verify_memory(c_uninit, r_ok, "automatch_entry", [], 10000, out / "uninit.smt2")
            self.assertEqual(res_uninit["status"], "UNKNOWN")
            self.assertEqual(res_uninit["memory_safety_query"], "sat")

            res_uaf = verify_memory(c_uaf, r_ok, "automatch_entry", [], 10000, out / "uaf.smt2")
            self.assertEqual(res_uaf["status"], "UNKNOWN")
            self.assertEqual(res_uaf["memory_safety_query"], "sat")

            res_df = verify_memory(c_double_free, r_ok, "automatch_entry", [], 10000, out / "df.smt2")
            self.assertEqual(res_df["status"], "UNKNOWN")
            self.assertEqual(res_df["memory_safety_query"], "sat")


if __name__ == "__main__":
    unittest.main()
