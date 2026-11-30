"""Unit and integration tests for v1.5 performance optimizations.

Covers:
  - SHA-256 content-addressed ProofCache hit & strict invalidation
  - Parallel DAG wave scheduling preserving callee-before-caller order
  - Complexity-aware adaptive timeout planning & escalation
  - Incremental cvc5 base-precondition reuse & sound periodic SMT path pruning
"""
from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from automatch.adaptive_timeout import compute_adaptive_timeout, estimate_ir_complexity
from automatch.parallel import compute_dag_levels, run_dag_parallel, run_parallel_map
from automatch.proof_cache import ProofCache, compute_tree_fingerprint


class TestPerfOptimizationsV15(unittest.TestCase):
    def test_proof_cache_hit_and_strict_invalidation(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            c_dir = root / "c"
            r_dir = root / "rust"
            c_dir.mkdir()
            r_dir.mkdir()
            (c_dir / "a.c").write_text("int add(int x, int y) { return x + y; }\n")
            (r_dir / "lib.rs").write_text("pub fn add(x: i32, y: i32) -> i32 { x.wrapping_add(y) }\n")

            cache = ProofCache(cache_dir=root / "cache", enabled=True)
            c_fp1 = compute_tree_fingerprint(c_dir, (".c", ".h"))
            r_fp1 = compute_tree_fingerprint(r_dir, (".rs",))
            entry = {"c_entry": "a.c:add", "rust_entry": "lib.rs:add", "mapping": [{"c": 0, "rust": 0}]}

            k1 = cache.make_key(c_fingerprint=c_fp1, rust_fingerprint=r_fp1, entry=entry)
            self.assertIsNone(cache.get(k1))

            cache.put(k1, {"status": "PROVED_SCOPED", "scope": "scalar"}, elapsed_seconds=1.25)
            hit = cache.get(k1)
            self.assertIsNotNone(hit)
            self.assertEqual(hit["status"], "PROVED_SCOPED")
            self.assertTrue(hit["proof_cache"]["hit"])
            self.assertEqual(hit["proof_cache"]["key"], k1)

            # 1-byte change in C source MUST invalidate cache
            (c_dir / "a.c").write_text("int add(int x, int y) { return x - y; }\n")
            c_fp2 = compute_tree_fingerprint(c_dir, (".c", ".h"))
            k_c_changed = cache.make_key(c_fingerprint=c_fp2, rust_fingerprint=r_fp1, entry=entry)
            self.assertNotEqual(k1, k_c_changed)
            self.assertIsNone(cache.get(k_c_changed))

            # 1-byte change in Rust source MUST invalidate cache
            (r_dir / "lib.rs").write_text("pub fn add(x: i32, y: i32) -> i32 { x.wrapping_sub(y) }\n")
            r_fp2 = compute_tree_fingerprint(r_dir, (".rs",))
            k_r_changed = cache.make_key(c_fingerprint=c_fp1, rust_fingerprint=r_fp2, entry=entry)
            self.assertNotEqual(k1, k_r_changed)
            self.assertIsNone(cache.get(k_r_changed))

            # Change in callee summaries MUST invalidate cache
            k_sum = cache.make_key(
                c_fingerprint=c_fp1,
                rust_fingerprint=r_fp1,
                entry=entry,
                callee_summaries=[{"name": "helper", "summary_sha256": "aaa"}],
            )
            self.assertNotEqual(k1, k_sum)

            # Change in checker digest MUST invalidate cache
            k_chk = cache.make_key(
                c_fingerprint=c_fp1,
                rust_fingerprint=r_fp1,
                entry=entry,
                checker_digest="0" * 64,
            )
            self.assertNotEqual(k1, k_chk)

            # Transient timeout UNKNOWN MUST NOT be cached
            k_to = cache.make_key(c_fingerprint=c_fp1, rust_fingerprint=r_fp1, entry={"id": "to"})
            cache.put(k_to, {"status": "UNKNOWN", "reason": "solver timeout after 5000ms"}, elapsed_seconds=5.0)
            self.assertIsNone(cache.get(k_to))

            st = cache.stats()
            self.assertEqual(st["hits"], 1)
            self.assertGreaterEqual(st["estimated_saved_seconds"], 1.2)

    def test_parallel_dag_waves_preserve_order_and_dependencies(self):
        # DAG: d depends on b & c; b & c depend on a; e is independent
        nodes = ["a", "b", "c", "d", "e"]
        deps = {"a": [], "b": ["a"], "c": ["a"], "d": ["b", "c"], "e": []}
        waves = compute_dag_levels(nodes, key_fn=lambda x: x, deps_fn=lambda x: deps[x])
        self.assertEqual(waves[0], ["a", "e"])
        self.assertEqual(waves[1], ["b", "c"])
        self.assertEqual(waves[2], ["d"])

        finished: list[str] = []
        wave_barriers: list[list[str]] = []

        def on_wave(pairs):
            wave_barriers.append([k for k, _ in pairs])
            for k, _ in pairs:
                for dep in deps[k]:
                    self.assertIn(dep, finished)
            finished.extend(k for k, _ in pairs)

        out = run_dag_parallel(
            nodes,
            key_fn=lambda x: x,
            deps_fn=lambda x: deps[x],
            fn=lambda x: x.upper(),
            max_workers=4,
            on_wave_complete=on_wave,
        )
        self.assertEqual(out, ["A", "B", "C", "D", "E"])
        self.assertEqual(len(wave_barriers), 3)

        # Parallel map preserves exact input ordering
        nums = list(range(20))
        squared = run_parallel_map(nums, lambda x: x * x, max_workers=4)
        self.assertEqual(squared, [x * x for x in nums])

    def test_adaptive_timeout_tiers_and_escalation(self):
        fast = compute_adaptive_timeout(base_timeout_ms=20000, contract_kind="scalar", ir_lines=30, branch_count=2)
        self.assertEqual(fast.tier, "fast")
        self.assertLess(fast.initial_ms, 20000)
        esc = fast.escalated_ms(fast.initial_ms)
        self.assertIsNotNone(esc)
        self.assertGreater(esc, fast.initial_ms)
        self.assertLessEqual(esc, 20000)

        full = compute_adaptive_timeout(
            base_timeout_ms=20000, contract_kind="bounded_heap_graph", ir_lines=500, has_loops=True, has_heap=True
        )
        self.assertEqual(full.tier, "full")
        self.assertEqual(full.initial_ms, 20000)
        self.assertIsNone(full.escalated_ms(full.initial_ms))

        fixed = compute_adaptive_timeout(base_timeout_ms=15000, contract_kind="scalar", adaptive=False)
        self.assertEqual(fixed.tier, "fixed")
        self.assertEqual(fixed.initial_ms, 15000)

        ir_est = estimate_ir_complexity("entry:\n  %p = call ptr @malloc(i64 8)\n  br i1 %c, label %entry, label %exit\nexit:\n  ret i32 0\n")
        self.assertTrue(ir_est["has_loops"])
        self.assertTrue(ir_est["has_heap"])
        self.assertEqual(ir_est["branch_count"], 1)

    def test_incremental_pre_and_smt_path_pruning_soundness(self):
        try:
            import cvc5  # noqa: F401
        except ImportError:
            self.skipTest("cvc5 not available in interpreter")
        from automatch.vendor.verify_ir import verify

        c_ir = """
define i32 @f(i32 %x, i32 %y) {
entry:
  %c1 = icmp sgt i32 %x, 10
  br i1 %c1, label %b1, label %b_other
b1:
  %c2 = icmp slt i32 %x, 5
  br i1 %c2, label %dead, label %live1
dead:
  %c3 = icmp eq i32 %y, 1
  br i1 %c3, label %dead2, label %dead3
dead2:
  ret i32 999
dead3:
  ret i32 888
live1:
  %s1 = add i32 %x, %y
  ret i32 %s1
b_other:
  %s2 = add i32 %x, %y
  ret i32 %s2
}
"""
        r_ir_ok = """
define i32 @f(i32 %x, i32 %y) {
entry:
  %s = add i32 %x, %y
  ret i32 %s
}
"""
        r_ir_bug = """
define i32 @f(i32 %x, i32 %y) {
entry:
  %s = sub i32 %x, %y
  ret i32 %s
}
"""
        res_ok = verify(c_ir, r_ir_ok, "f", timeout=5000)
        self.assertEqual(res_ok["status"], "PROVED_SCOPED")
        self.assertTrue(res_ok["solver_stats"]["incremental_pre_reused"])
        self.assertGreaterEqual(res_ok["solver_stats"]["smt_branches_pruned"], 1)

        # Ensure pruning NEVER hides a real counterexample
        res_bug = verify(c_ir, r_ir_bug, "f", timeout=5000)
        self.assertEqual(res_bug["status"], "COUNTEREXAMPLE_MODEL")

    def test_compositional_warm_cache_preserves_summaries_and_verdicts(self):
        import json
        from automatch.pipeline import main as run_pipeline

        suite = Path(__file__).resolve().parents[1] / "benchmarks" / "v12-suite" / "comp_suite"
        if not suite.is_dir():
            self.skipTest("comp_suite benchmark missing")
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            cache_dir = root / "cache"
            out_cold = root / "cold"
            out_warm = root / "warm"
            base_argv = [
                "--project", "comp_cache_test",
                "--c-root", str(suite / "c"),
                "--rust-root", str(suite / "rust"),
                "--k", "2", "--rounds", "1", "--permutations", "2",
                "--timeout", "30", "--loop-bound", "16",
                "--compositional", "--advanced-memory", "--jobs", "4",
                "--proof-cache-dir", str(cache_dir),
            ]
            run_pipeline(base_argv + ["--out", str(out_cold)])
            run_pipeline(base_argv + ["--out", str(out_warm)])

            s_cold = json.loads((out_cold / "summary.json").read_text())
            s_warm = json.loads((out_warm / "summary.json").read_text())
            r_cold = {row["c_name"]: row["status"] for row in json.loads((out_cold / "results.json").read_text())}
            r_warm = {row["c_name"]: row["status"] for row in json.loads((out_warm / "results.json").read_text())}
            self.assertEqual(r_cold, r_warm)
            self.assertEqual(s_cold["statuses"], s_warm["statuses"])
            self.assertGreaterEqual(s_warm["statuses"].get("PROVED_SCOPED_CANDIDATE", 0), 7)
            pc = s_warm["performance"]["proof_cache"]
            self.assertEqual(pc["misses"], 0)
            self.assertGreater(pc["hits"], 0)


if __name__ == "__main__":
    unittest.main()
