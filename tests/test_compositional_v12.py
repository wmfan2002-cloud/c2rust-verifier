import json
from pathlib import Path
import tempfile
import unittest

from automatch.compositional import CallGraph, SummaryStore, build_call_graphs, build_function_summary
from automatch.extract import extract_pair
from automatch.pipeline import main as run_pipeline
from automatch.verify import verify_pair


class CompositionalVerificationV12Tests(unittest.TestCase):
    def test_call_graph_topological_ordering_and_scc_detection(self):
        c_inv = [
            {"id": "c:top", "name": "top_caller", "file": "a.c", "line": 1, "callees": ["mid_helper"]},
            {"id": "c:mid", "name": "mid_helper", "file": "a.c", "line": 10, "callees": ["leaf_fn"]},
            {"id": "c:leaf", "name": "leaf_fn", "file": "a.c", "line": 20, "callees": []},
            {"id": "c:rec1", "name": "ping", "file": "a.c", "line": 30, "callees": ["pong"]},
            {"id": "c:rec2", "name": "pong", "file": "a.c", "line": 40, "callees": ["ping"]},
        ]
        cg = CallGraph(c_inv, "c")
        self.assertEqual(cg.topo_depth["c:leaf"], 0)
        self.assertEqual(cg.topo_depth["c:mid"], 1)
        self.assertEqual(cg.topo_depth["c:top"], 2)
        self.assertEqual(cg.recursive, {"c:rec1", "c:rec2"})
        order = cg.topological_order()
        self.assertLess(order.index("c:leaf"), order.index("c:mid"))
        self.assertLess(order.index("c:mid"), order.index("c:top"))

    def test_unverified_summary_refused_and_transitive_invalidation(self):
        store = SummaryStore()
        c_leaf = {"id": "c:1", "name": "leaf", "file": "a.c", "source_sha256": "h1", "body": "{return x;}"}
        r_leaf = {"id": "r:1", "name": "leaf", "file": "a.rs", "source_sha256": "h2", "body": "{x}"}
        with self.assertRaises(ValueError):
            build_function_summary(c_leaf, r_leaf, [], {"status": "UNKNOWN"}, "/tmp")
        with self.assertRaises(ValueError):
            build_function_summary(c_leaf, r_leaf, [], {"status": "DIFFERENT"}, "/tmp")

        fake_ver = {
            "status": "PROVED_SCOPED",
            "native_validation": {"all_agree": True},
            "query_replay": {"matches": True},
            "observation_contract": {"sha256": "c_sha_1", "observations": ["return"]},
            "contract": {"inputs_in_c_parameter_order": ["i32"], "output": "i32", "rust_argument_indices": [0]},
            "seconds": 0.05,
        }
        s_leaf = build_function_summary(c_leaf, r_leaf, [{"c_arg": "x", "rust_arg": "x"}], fake_ver, "/tmp/1")
        store.register(s_leaf)

        c_mid = {"id": "c:2", "name": "mid", "file": "a.c", "source_sha256": "h1", "body": "{return leaf(x);}"}
        r_mid = {"id": "r:2", "name": "mid", "file": "a.rs", "source_sha256": "h2", "body": "{leaf(x)}"}
        s_mid = build_function_summary(c_mid, r_mid, [{"c_arg": "x", "rust_arg": "x"}], fake_ver, "/tmp/2", used_summaries=[s_leaf])
        store.register(s_mid)
        self.assertEqual(s_mid["composition_depth"], 1)

        c_top = {"id": "c:3", "name": "top", "file": "a.c", "source_sha256": "h1", "body": "{return mid(x);}"}
        r_top = {"id": "r:3", "name": "top", "file": "a.rs", "source_sha256": "h2", "body": "{mid(x)}"}
        s_top = build_function_summary(c_top, r_top, [{"c_arg": "x", "rust_arg": "x"}], fake_ver, "/tmp/3", used_summaries=[s_mid])
        store.register(s_top)
        self.assertEqual(s_top["composition_depth"], 2)
        self.assertEqual(len(store.summaries), 3)

        # Modify leaf body: must transitively invalidate leaf, mid, and top
        c_leaf_modified = {**c_leaf, "body": "{return x + 1;}"}
        invalidated = store.validate_against_inventories([c_leaf_modified, c_mid, c_top], [r_leaf, r_mid, r_top])
        self.assertEqual(len(invalidated), 3)
        self.assertEqual(len(store.summaries), 0)

    def test_compositional_pipeline_proves_noinline_call_chain_and_reuses_summary(self):
        c_code = """
#include <stdint.h>

/* Caller placed BEFORE callee to test bottom-up call-graph scheduling */
int32_t normalize_pair(int32_t a, int32_t b, int32_t lo, int32_t hi);

__attribute__((noinline))
int32_t clamp_val(int32_t x, int32_t lo, int32_t hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

int32_t normalize_pair(int32_t a, int32_t b, int32_t lo, int32_t hi) {
    int32_t ca = clamp_val(a, lo, hi);
    int32_t cb = clamp_val(b, lo, hi);
    return (ca ^ cb) + (ca & cb);
}
"""
        r_code = """
#[inline(never)]
pub fn clamp_val(x: i32, lo: i32, hi: i32) -> i32 {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

pub fn normalize_pair(a: i32, b: i32, lo: i32, hi: i32) -> i32 {
    let ca = clamp_val(a, lo, hi);
    let cb = clamp_val(b, lo, hi);
    (ca ^ cb).wrapping_add(ca & cb)
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "c").mkdir()
            (root / "r").mkdir()
            (root / "c/alg.c").write_text(c_code)
            (root / "r/lib.rs").write_text(r_code)

            # 1. Run with compositional verification DISABLED
            out_no_comp = root / "out-no-comp"
            rc1 = run_pipeline([
                "--project", "comp_test",
                "--c-root", str(root / "c"),
                "--rust-root", str(root / "r"),
                "--out", str(out_no_comp),
                "--no-compositional",
                "--k", "1",
                "--rounds", "1",
                "--permutations", "1",
                "--timeout", "30",
            ])
            self.assertEqual(rc1, 0)
            cov_no_comp = json.loads((out_no_comp / "verification-coverage.json").read_text())
            # Without compositional summary reuse, clamp_val is proved, but normalize_pair
            # hits the uninlined call to clamp_val and remains UNKNOWN.
            self.assertEqual(cov_no_comp["functions_with_scoped_candidate_proof"], 1)

            # 2. Run with compositional verification ENABLED
            out_comp = root / "out-comp"
            rc2 = run_pipeline([
                "--project", "comp_test",
                "--c-root", str(root / "c"),
                "--rust-root", str(root / "r"),
                "--out", str(out_comp),
                "--compositional",
                "--k", "1",
                "--rounds", "1",
                "--permutations", "1",
                "--timeout", "30",
            ])
            self.assertEqual(rc2, 0)
            cov_comp = json.loads((out_comp / "verification-coverage.json").read_text())
            self.assertEqual(cov_comp["functions_with_scoped_candidate_proof"], 2)
            comp_stats = cov_comp["compositional_verification"]
            self.assertEqual(comp_stats["functions_proved_independently"], 1)
            self.assertEqual(comp_stats["functions_proved_compositionally"], 1)
            self.assertGreaterEqual(comp_stats["ir_call_sites_summarized"], 4)

    def test_callee_precondition_violation_rejected_at_call_site(self):
        c_code = """
#include <stdint.h>

__attribute__((noinline))
int32_t bounded_double(int32_t x) {
    return x * 2;
}

int32_t bad_caller(int32_t x) {
    return bounded_double(x);
}
"""
        r_code = """
#[inline(never)]
pub fn bounded_double(x: i32) -> i32 {
    x * 2
}

pub fn bad_caller(x: i32) -> i32 {
    bounded_double(x)
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "c").mkdir()
            (root / "r").mkdir()
            (root / "c/p.c").write_text(c_code)
            (root / "r/p.rs").write_text(r_code)
            cs, rs = extract_pair(root / "c", root / "r")
            c_map = {f.name: f.to_dict() for f in cs}
            r_map = {f.name: f.to_dict() for f in rs}

            # Verify bounded_double under a restricted range contract [0, 100]
            restricted_contract = {
                "schema_version": 2,
                "inputs": {"policy": "integer_ranges", "ranges": [{"arg_index": 0, "min": 0, "max": 100}]},
                "observations": ["return"],
                "memory": {"policy": "no_observable_access"},
                "termination": "acyclic_compiled_body",
            }
            callee_res = verify_pair(
                c_map["bounded_double"],
                r_map["bounded_double"],
                [{"c_arg": "x", "rust_arg": "x"}],
                root / "c",
                root / "r",
                root / "callee-check",
                timeout_s=30,
                contract=restricted_contract,
            )
            self.assertEqual(callee_res["status"], "PROVED_SCOPED")
            summary = build_function_summary(
                c_map["bounded_double"],
                r_map["bounded_double"],
                [{"c_arg": "x", "rust_arg": "x"}],
                callee_res,
                root / "callee-check",
            )

            # 1. Verify bad_caller over ALL i32 inputs: violates bounded_double's [0, 100] precondition -> UNKNOWN!
            bad_res = verify_pair(
                c_map["bad_caller"],
                r_map["bad_caller"],
                [{"c_arg": "x", "rust_arg": "x"}],
                root / "c",
                root / "r",
                root / "caller-bad",
                timeout_s=30,
                callee_summaries=[summary],
            )
            self.assertEqual(bad_res["status"], "UNKNOWN")
            self.assertIn("safety", bad_res.get("reason", ""))

            # 2. Verify bad_caller under [0, 50] range contract: satisfies [0, 100] precondition -> PROVED_SCOPED!
            good_contract = {
                "schema_version": 2,
                "inputs": {"policy": "integer_ranges", "ranges": [{"arg_index": 0, "min": 0, "max": 50}]},
                "observations": ["return"],
                "memory": {"policy": "no_observable_access"},
                "termination": "acyclic_compiled_body",
            }
            good_res = verify_pair(
                c_map["bad_caller"],
                r_map["bad_caller"],
                [{"c_arg": "x", "rust_arg": "x"}],
                root / "c",
                root / "r",
                root / "caller-good",
                timeout_s=30,
                contract=good_contract,
                callee_summaries=[summary],
            )
            self.assertEqual(good_res["status"], "PROVED_SCOPED")

    def test_three_level_call_chain_and_buggy_caller_refutation(self):
        c_code = """
#include <stdint.h>

__attribute__((noinline))
uint32_t mix_step(uint32_t x) {
    return (x ^ (x >> 16)) * 0x45d9f3bu;
}

__attribute__((noinline))
uint32_t mix_round(uint32_t a, uint32_t b) {
    return mix_step(a) ^ mix_step(b);
}

uint32_t mix_top(uint32_t a, uint32_t b, uint32_t c) {
    return mix_round(a, b) + mix_step(c);
}

uint32_t mix_top_buggy(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    return mix_round(a, b) + mix_round(c, d);
}
"""
        r_code = """
#[inline(never)]
pub fn mix_step(x: u32) -> u32 {
    (x ^ (x >> 16)).wrapping_mul(0x45d9f3b)
}

#[inline(never)]
pub fn mix_round(a: u32, b: u32) -> u32 {
    mix_step(a) ^ mix_step(b)
}

pub fn mix_top(a: u32, b: u32, c: u32) -> u32 {
    mix_round(a, b).wrapping_add(mix_step(c))
}

pub fn mix_top_buggy(a: u32, b: u32, c: u32, d: u32) -> u32 {
    mix_round(a, b).wrapping_sub(mix_round(c, d))
}
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "c").mkdir()
            (root / "r").mkdir()
            (root / "c/mix.c").write_text(c_code)
            (root / "r/mix.rs").write_text(r_code)
            out_dir = root / "out"
            rc = run_pipeline([
                "--project", "mix_chain",
                "--c-root", str(root / "c"),
                "--rust-root", str(root / "r"),
                "--out", str(out_dir),
                "--compositional",
                "--k", "1",
                "--rounds", "1",
                "--permutations", "1",
                "--timeout", "30",
            ])
            self.assertEqual(rc, 0)
            cov = json.loads((out_dir / "verification-coverage.json").read_text())
            by_name = {f["name"]: f for f in cov["functions"]}
            self.assertEqual(by_name["mix_step"]["status"], "PROVED_SCOPED_CANDIDATE")
            self.assertEqual(by_name["mix_round"]["status"], "PROVED_SCOPED_CANDIDATE")
            self.assertEqual(by_name["mix_top"]["status"], "PROVED_SCOPED_CANDIDATE")
            self.assertEqual(by_name["mix_top_buggy"]["status"], "CANDIDATE_DIFFERENCES")
            self.assertEqual(by_name["mix_top"]["composition_depth"], 2)


if __name__ == "__main__":
    unittest.main()
