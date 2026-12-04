"""v1.3 Tests for Pillar A: Memory-Aware Compositional Verification."""
from __future__ import annotations

import json
from pathlib import Path
import tempfile
import unittest

from automatch.compositional import (
    SummaryStore,
    build_call_graphs,
    build_function_summary,
)
from automatch.extract import extract_pair
from automatch.memory import proposals as memory_proposals
from automatch.pipeline import main as pipeline_main
from automatch.verify import (
    _ADVANCED_MEMORY_CTX,
    _CALLEE_SUMMARIES_CTX,
    verify_pair,
)


def _write_files(root: Path, files: dict[str, str]) -> Path:
    root.mkdir(parents=True, exist_ok=True)
    for rel, text in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    return root


class CompositionalMemoryV13Tests(unittest.TestCase):
    def test_memory_summary_template_reuse_across_disjoint_and_aliased_calls(self):
        """Pointer-mutating noinline helper generates an alias-aware SMT memory template
        and caller reuses it soundly for BOTH disjoint (x != y) and aliased (x == y) calls."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "mem_chain.c": """
#include <stdint.h>

__attribute__((noinline))
uint32_t mix_pair(uint32_t *a, uint32_t *b, int32_t k) {
    uint32_t av = *a;
    uint32_t bv = *b;
    uint32_t ku = (uint32_t)k;
    *a = av + bv + ku;
    *b = (*b) + 1u;
    return (*a) ^ (*b);
}

uint32_t double_mix(uint32_t *x, uint32_t *y, int32_t k) {
    uint32_t r1 = mix_pair(x, y, k);
    uint32_t r2 = mix_pair(x, y, (int32_t)((uint32_t)k + 2u));
    return r1 + r2;
}
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
#[inline(never)]
pub unsafe fn mix_pair(a: *mut u32, b: *mut u32, k: i32) -> u32 {
    let av = *a;
    let bv = *b;
    let ku = k as u32;
    *a = av.wrapping_add(bv).wrapping_add(ku);
    *b = (*b).wrapping_add(1);
    (*a) ^ (*b)
}

pub unsafe fn double_mix(x: *mut u32, y: *mut u32, k: i32) -> u32 {
    let r1 = mix_pair(x, y, k);
    let r2 = mix_pair(x, y, k.wrapping_add(2));
    r1.wrapping_add(r2)
}
"""
                },
            )
            out_comp = t / "out_comp"
            rc = pipeline_main(
                [
                    "--project",
                    "mem_comp_v13",
                    "--c-root",
                    str(c_root),
                    "--rust-root",
                    str(r_root),
                    "--out",
                    str(out_comp),
                    "--k",
                    "2",
                    "--rounds",
                    "1",
                    "--permutations",
                    "2",
                    "--memory-max-elements",
                    "1",
                    "--timeout",
                    "30",
                    "--compositional",
                    "--advanced-memory",
                ]
            )
            self.assertEqual(rc, 0)
            results = {r["c_name"]: r for r in json.loads((out_comp / "results.json").read_text())}
            self.assertEqual(results["mix_pair"]["status"], "PROVED_SCOPED_CANDIDATE")
            self.assertEqual(results["double_mix"]["status"], "PROVED_SCOPED_CANDIDATE")

            # Verify Schema v2 memory summary metadata on mix_pair
            summaries = json.loads((out_comp / "function-summaries.json").read_text())["summaries"]
            mix_sum = next(s for s in summaries if s["c_name"] == "mix_pair")
            self.assertEqual(mix_sum["schema_version"], 2)
            self.assertEqual(mix_sum["preconditions"]["aliasing_contract"]["mode"], "alias_aware")
            self.assertTrue(mix_sum["postconditions"]["memory_effects_summary"]["reads"])
            self.assertTrue(mix_sum["postconditions"]["memory_effects_summary"]["writes"])
            self.assertEqual(len(mix_sum["memory_effects_sha256"]), 64)
            self.assertGreaterEqual(len(mix_sum["postconditions"].get("topology_templates", {})), 2)

            # Verify caller reused mix_pair's summary across BOTH disjoint and aliased topologies
            caller_att = next(
                a for a in results["double_mix"]["attempts"] if a["verification"]["status"] == "PROVED_SCOPED"
            )
            self.assertGreaterEqual(caller_att["compositional"]["composition_depth"], 1)
            self.assertIn(mix_sum["summary_id"], caller_att["compositional"]["used_summaries"])
            extents = caller_att["verification"]["extent_results"]
            labels = {e.get("topology") for e in extents}
            self.assertIn("disjoint", labels)
            self.assertTrue(any("alias" in str(lbl) for lbl in labels), labels)
            # Check SMT memory template reuse happened!
            reuses = [r for e in extents for r in e.get("summary_reuses", [])]
            self.assertTrue(any(r.get("reuse_mode") == "smt_memory_template" for r in reuses), reuses)

    def test_disjoint_only_callee_summary_rejects_aliased_call_site(self):
        """CRITICAL SOUNDNESS TEST: A callee proved ONLY for disjoint &mut Rust references
        must NEVER be reused when a caller passes aliased pointers (p, p) to it."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "alias_sound.c": """
#include <stdint.h>

__attribute__((noinline))
uint32_t disjoint_update(uint32_t *a, uint32_t *b) {
    *a = *a + 1u;
    *b = *b + 2u;
    return *a + *b;
}

uint32_t bad_aliased_caller(uint32_t *p) {
    return disjoint_update(p, p);
}
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
#[inline(never)]
pub fn disjoint_update(a: &mut u32, b: &mut u32) -> u32 {
    *a = (*a).wrapping_add(1);
    *b = (*b).wrapping_add(2);
    (*a).wrapping_add(*b)
}

pub unsafe fn bad_aliased_caller(p: *mut u32) -> u32 {
    // UB in Rust to pass aliased &mut, emulated via raw ptr mismatch
    *p = (*p).wrapping_add(3);
    (*p).wrapping_mul(2)
}
"""
                },
            )
            cs, rs = extract_pair(c_root, r_root)
            c_by_name = {f.name: f.to_dict() for f in cs}
            r_by_name = {f.name: f.to_dict() for f in rs}
            for f in list(c_by_name.values()) + list(r_by_name.values()):
                f["id"] = f"{f['language']}:{f['name']}"

            # 1. Verify callee disjoint_update (Rust uses &mut u32, &mut u32 -> disjoint_only!)
            callee_mapping = memory_proposals(
                c_by_name["disjoint_update"], r_by_name["disjoint_update"], 1, 4, 16, advanced_memory=True
            )[0]
            tok_mem = _ADVANCED_MEMORY_CTX.set(True)
            try:
                callee_out = t / "check_callee"
                callee_res = verify_pair(
                    c_by_name["disjoint_update"],
                    r_by_name["disjoint_update"],
                    callee_mapping,
                    c_root,
                    r_root,
                    callee_out,
                    timeout_s=30,
                )
            finally:
                _ADVANCED_MEMORY_CTX.reset(tok_mem)
            self.assertEqual(callee_res["status"], "PROVED_SCOPED", callee_res)

            callee_summary = build_function_summary(
                c_by_name["disjoint_update"],
                r_by_name["disjoint_update"],
                callee_mapping,
                callee_res,
                callee_out,
            )
            self.assertEqual(callee_summary["preconditions"]["aliasing_contract"]["mode"], "disjoint_only")
            self.assertIn([0, 1], callee_summary["preconditions"]["aliasing_contract"]["disjoint_required_pairs"])

            # 2. Now attempt to verify bad_aliased_caller(p) calling disjoint_update(p, p)
            #    with ONLY callee_summary supplied! MUST return UNKNOWN with callee_aliasing_precondition_violation!
            caller_mapping = memory_proposals(
                c_by_name["bad_aliased_caller"], r_by_name["bad_aliased_caller"], 1, 4, 16, advanced_memory=True
            )[0]
            tok_sum = _CALLEE_SUMMARIES_CTX.set([callee_summary])
            tok_mem = _ADVANCED_MEMORY_CTX.set(True)
            try:
                caller_res = verify_pair(
                    c_by_name["bad_aliased_caller"],
                    r_by_name["bad_aliased_caller"],
                    caller_mapping,
                    c_root,
                    r_root,
                    t / "check_caller",
                    timeout_s=30,
                )
            finally:
                _ADVANCED_MEMORY_CTX.reset(tok_mem)
                _CALLEE_SUMMARIES_CTX.reset(tok_sum)

            self.assertEqual(caller_res["status"], "UNKNOWN", caller_res)
            self.assertIn("callee_aliasing_precondition_violation", caller_res.get("reason", ""))
            self.assertEqual(caller_res["diagnosis"]["category"], "callee_precondition_violation")

    def test_nonnull_callee_summary_rejects_nullable_call_site(self):
        """CRITICAL SOUNDNESS TEST: Calling a non-null verified callee with an unguarded
        nullable pointer must be rejected as UNKNOWN (callee_nullability_precondition_violation)."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "null_sound.c": """
#include <stdint.h>

__attribute__((noinline))
uint32_t read_nonnull(const uint32_t *p) {
    return *p + 1u;
}

uint32_t caller_unchecked(const uint32_t *p) {
    return read_nonnull(p);
}
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
#[inline(never)]
pub fn read_nonnull(p: &u32) -> u32 {
    (*p).wrapping_add(1)
}

pub fn caller_unchecked(p: Option<&u32>) -> u32 {
    match p {
        Some(r) => read_nonnull(r),
        None => 0,
    }
}
"""
                },
            )
            cs, rs = extract_pair(c_root, r_root)
            c_by_name = {f.name: f.to_dict() for f in cs}
            r_by_name = {f.name: f.to_dict() for f in rs}
            for f in list(c_by_name.values()) + list(r_by_name.values()):
                f["id"] = f"{f['language']}:{f['name']}"

            callee_mapping = memory_proposals(
                c_by_name["read_nonnull"], r_by_name["read_nonnull"], 1, 4, 16, advanced_memory=True
            )[0]
            tok_mem = _ADVANCED_MEMORY_CTX.set(True)
            try:
                callee_out = t / "check_callee"
                callee_res = verify_pair(
                    c_by_name["read_nonnull"],
                    r_by_name["read_nonnull"],
                    callee_mapping,
                    c_root,
                    r_root,
                    callee_out,
                    timeout_s=30,
                )
            finally:
                _ADVANCED_MEMORY_CTX.reset(tok_mem)
            self.assertEqual(callee_res["status"], "PROVED_SCOPED", callee_res)
            callee_summary = build_function_summary(
                c_by_name["read_nonnull"], r_by_name["read_nonnull"], callee_mapping, callee_res, callee_out
            )
            self.assertFalse(callee_summary["preconditions"]["pointer_params"][0]["nullable"])

            caller_mapping = memory_proposals(
                c_by_name["caller_unchecked"], r_by_name["caller_unchecked"], 1, 4, 16, advanced_memory=True
            )[0]
            tok_sum = _CALLEE_SUMMARIES_CTX.set([callee_summary])
            tok_mem = _ADVANCED_MEMORY_CTX.set(True)
            try:
                caller_res = verify_pair(
                    c_by_name["caller_unchecked"],
                    r_by_name["caller_unchecked"],
                    caller_mapping,
                    c_root,
                    r_root,
                    t / "check_caller",
                    timeout_s=30,
                )
            finally:
                _ADVANCED_MEMORY_CTX.reset(tok_mem)
                _CALLEE_SUMMARIES_CTX.reset(tok_sum)
            self.assertEqual(caller_res["status"], "UNKNOWN", caller_res)
            self.assertIn("callee_nullability_precondition_violation", caller_res.get("reason", ""))
            self.assertEqual(caller_res["diagnosis"]["category"], "callee_precondition_violation")

    def test_effect_aware_transitive_summary_invalidation(self):
        """Modifying a callee's memory effects or source hash invalidates both the callee
        summary and every caller summary that depended on it."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "inv.c": """
#include <stdint.h>
__attribute__((noinline))
uint32_t inc_one(uint32_t *p) { *p = *p + 1u; return *p; }
uint32_t inc_two(uint32_t *p) { inc_one(p); return inc_one(p); }
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
#[inline(never)]
pub fn inc_one(p: &mut u32) -> u32 { *p = (*p).wrapping_add(1); *p }
pub fn inc_two(p: &mut u32) -> u32 { inc_one(p); inc_one(p) }
"""
                },
            )
            out = t / "out"
            rc = pipeline_main(
                [
                    "--project",
                    "inv_v13",
                    "--c-root",
                    str(c_root),
                    "--rust-root",
                    str(r_root),
                    "--out",
                    str(out),
                    "--k",
                    "2",
                    "--rounds",
                    "1",
                    "--permutations",
                    "2",
                    "--memory-max-elements",
                    "1",
                    "--timeout",
                    "30",
                    "--compositional",
                    "--advanced-memory",
                ]
            )
            self.assertEqual(rc, 0)
            c_inv = json.loads((out / "inventory-c.json").read_text())
            r_inv = json.loads((out / "inventory-rust.json").read_text())
            store = SummaryStore.from_dict(json.loads((out / "function-summaries.json").read_text()))
            self.assertEqual(len(store.summaries), 2)

            # Tamper with callee memory_effects_sha256 -> BOTH callee and caller must be invalidated!
            callee_s = next(s for s in store.summaries.values() if s["c_name"] == "inc_one")
            callee_s["memory_effects_sha256"] = "0" * 64
            removed = store.validate_against_inventories(c_inv, r_inv)
            self.assertEqual(len(removed), 2, f"Expected transitive invalidation of both summaries, got {removed}")
            self.assertEqual(len(store.summaries), 0)

    def test_interprocedural_heap_alloc_free_and_uaf_double_free(self):
        """Interprocedural heap round-trip proves soundly, while interprocedural UAF
        and double-free are caught explicitly with exact safety violation diagnostics."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            c_root = _write_files(
                t / "c",
                {
                    "heap_ip.c": """
#include <stdint.h>
#include <stdlib.h>

static uint32_t *make_cell(uint32_t v) {
    uint32_t *p = (uint32_t *)malloc(sizeof(uint32_t));
    if (!p) return NULL;
    *p = v;
    return p;
}

static void free_cell(uint32_t *p) {
    free(p);
}

uint32_t heap_ok(uint32_t x) {
    uint32_t *p = make_cell(x);
    if (!p) return 0u;
    uint32_t v = *p + 5u;
    free_cell(p);
    return v;
}

uint32_t heap_uaf(uint32_t x) {
    uint32_t *p = make_cell(x);
    if (!p) return 0u;
    free_cell(p);
    return *p;
}

uint32_t heap_double_free(uint32_t x) {
    uint32_t *p = make_cell(x);
    if (!p) return 0u;
    uint32_t v = *p;
    free_cell(p);
    free_cell(p);
    return v;
}
"""
                },
            )
            r_root = _write_files(
                t / "rust",
                {
                    "lib.rs": """
pub fn heap_ok(x: u32) -> u32 {
    let b = Box::new(x);
    let v = (*b).wrapping_add(5);
    drop(b);
    v
}

pub fn heap_uaf(x: u32) -> u32 {
    x
}

pub fn heap_double_free(x: u32) -> u32 {
    x
}
"""
                },
            )
            cs, rs = extract_pair(c_root, r_root)
            c_by = {f.name: f.to_dict() for f in cs}
            r_by = {f.name: f.to_dict() for f in rs}

            tok = _ADVANCED_MEMORY_CTX.set(True)
            try:
                cflags = ["-fno-builtin-malloc", "-fno-builtin-free"]
                res_ok = verify_pair(c_by["heap_ok"], r_by["heap_ok"], [{"c_arg": "x", "rust_arg": "x"}], c_root, r_root, t / "ok", timeout_s=30, c_flags=cflags)
                res_uaf = verify_pair(c_by["heap_uaf"], r_by["heap_uaf"], [{"c_arg": "x", "rust_arg": "x"}], c_root, r_root, t / "uaf", timeout_s=30, c_flags=cflags)
                res_df = verify_pair(c_by["heap_double_free"], r_by["heap_double_free"], [{"c_arg": "x", "rust_arg": "x"}], c_root, r_root, t / "df", timeout_s=30, c_flags=cflags)
            finally:
                _ADVANCED_MEMORY_CTX.reset(tok)

            self.assertEqual(res_ok["status"], "PROVED_SCOPED", res_ok)
            self.assertEqual(res_uaf["status"], "UNKNOWN", res_uaf)
            self.assertIn("use_after_free", res_uaf.get("reason", ""))
            self.assertEqual(res_uaf["diagnosis"]["category"], "memory_safety_violation")
            self.assertEqual(res_df["status"], "UNKNOWN", res_df)
            self.assertIn("double_free", res_df.get("reason", ""))
            self.assertEqual(res_df["diagnosis"]["category"], "memory_safety_violation")


if __name__ == "__main__":
    unittest.main()
