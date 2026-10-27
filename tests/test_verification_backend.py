"""Compiler-backed regression tests for typed candidate verification."""
from __future__ import annotations

import importlib.util
import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

from automatch.verify import _signature, verify_pair


def functions(c_type="uint64_t", rust_type="u64", c_name="calculate", rust_name="compute"):
    return ({"name": c_name, "file": "original.c", "line": 2,
             "return_type": f"{c_type} ({c_type})", "params": [{"name": "x", "type": c_type}]},
            {"name": rust_name, "file": "original.rs", "line": 1,
             "return_type": rust_type, "params": [{"name": "value", "type": rust_type}]})


class MappingContractTests(unittest.TestCase):
    def test_no_integer_width_narrowing(self):
        c, r = functions()
        self.assertEqual(_signature(c, r, [{"c_arg": "x", "rust_arg": "value"}]),
                         (["u64"], ["u64"], "u64", [0]))
        r["params"][0]["type"] = "u32"
        with self.assertRaisesRegex(ValueError, "preserve width"):
            _signature(c, r, [{"c_arg": "x", "rust_arg": "value"}])

    def test_duplicate_or_partial_mappings_are_rejected(self):
        c, r = functions()
        with self.assertRaisesRegex(ValueError, "bijection"):
            _signature(c, r, [])
        with self.assertRaisesRegex(ValueError, "exactly once"):
            _signature(c, r, [{"c_arg": "no_such_arg", "rust_arg": "value"}])

    def test_pointer_and_ambiguous_target_types_are_rejected(self):
        for ty in ("uint64_t *", "char", "size_t", "long", "struct record"):
            c, r = functions(c_type=ty)
            with self.subTest(type=ty), self.assertRaisesRegex(ValueError, "unsupported"):
                _signature(c, r, [{"c_arg": "x", "rust_arg": "value"}])

    def test_signedness_is_not_erased(self):
        c, r = functions(rust_type="i64")
        with self.assertRaisesRegex(ValueError, "preserve width, signedness"):
            _signature(c, r, [{"c_arg": "x", "rust_arg": "value"}])

    def test_static_c_inventory_qualification_is_accepted(self):
        c, r = functions()
        c.update(qualified_name="original.c::calculate", is_static=True)
        self.assertEqual(_signature(c, r, [{"c_arg": "x", "rust_arg": "value"}])[-1], [0])

    def test_inactive_rust_definition_cannot_inherit_an_active_definitions_proof(self):
        c, r = functions()
        r["attributes"] = ['#[cfg(feature = "alternate")]']
        with self.assertRaisesRegex(ValueError, "compiler-resolved source identity"):
            _signature(c, r, [{"c_arg": "x", "rust_arg": "value"}])

    def test_receiver_and_floating_output_are_rejected(self):
        c, r = functions()
        r["receiver"] = "&self"
        with self.assertRaisesRegex(ValueError, "receivers"):
            _signature(c, r, [{"c_arg": "x", "rust_arg": "value"}])
        c, r = functions(c_type="double", rust_type="f64")
        with self.assertRaisesRegex(ValueError, "floating outputs"):
            _signature(c, r, [{"c_arg": "x", "rust_arg": "value"}])


HAVE_SOLVER = importlib.util.find_spec("cvc5") is not None or bool(os.environ.get("AUTOMATCH_SOLVER_PYTHON"))
HAVE_COMPILERS = bool(shutil.which("clang") and shutil.which("rustc"))


@unittest.skipUnless(HAVE_SOLVER and HAVE_COMPILERS, "requires clang, rustc, and cvc5")
class CompilerBackedTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="automatch-verifier-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.c_root, self.rust_root = self.root / "c", self.root / "rust"
        self.c_root.mkdir()
        self.rust_root.mkdir()

    def run_pair(self, c_source, rust_source, c_fn=None, rust_fn=None, mapping=None):
        (self.c_root / "original.c").write_text("#include <stdint.h>\n" + c_source)
        (self.rust_root / "original.rs").write_text(rust_source)
        c, r = functions()
        return verify_pair(c_fn or c, rust_fn or r,
                           mapping if mapping is not None else [{"c_arg": "x", "rust_arg": "value"}],
                           self.c_root, self.rust_root, self.root / "result", timeout_s=30)

    def test_high_bit_u64_mismatch_is_not_hidden_by_u32_wrapper(self):
        result = self.run_pair("uint64_t calculate(uint64_t x) { return x; }",
                               "fn compute(value: u64) -> u64 { value ^ (1u64 << 63) }")
        self.assertEqual(result["status"], "DIFFERENT", result)
        witness = result["counterexample"]
        self.assertTrue(witness["confirmed"])
        self.assertEqual(witness["c_output_bits"] ^ witness["rust_output_bits"], 1 << 63)
        self.assertFalse(result["coverage_discharged"])

    def test_argument_permutation_is_applied_and_order_sensitive(self):
        c, r = functions()
        c.update(return_type="uint64_t (uint64_t, uint64_t)", params=[
            {"name": "x", "type": "uint64_t"}, {"name": "y", "type": "uint64_t"}])
        r["params"] = [{"name": "right", "type": "u64"}, {"name": "left", "type": "u64"}]
        mapping = [{"c_arg": "x", "rust_arg": "left"}, {"c_arg": "y", "rust_arg": "right"}]
        result = self.run_pair("uint64_t calculate(uint64_t x, uint64_t y) { return x - y; }",
                               "fn compute(right: u64, left: u64) -> u64 { left.wrapping_sub(right) }", c, r, mapping)
        self.assertEqual(result["status"], "PROVED_SCOPED", result)
        self.assertEqual(result["contract"]["rust_argument_indices"], [1, 0])
        wrong = [{"c_arg": "x", "rust_arg": "right"}, {"c_arg": "y", "rust_arg": "left"}]
        result = verify_pair(c, r, wrong, self.c_root, self.rust_root, self.root / "wrong")
        self.assertEqual(result["status"], "DIFFERENT", result)

    def test_private_function_with_restructured_helper_is_proved(self):
        result = self.run_pair("static uint64_t calculate(uint64_t x) { return (x ^ 7) + 9; }",
                               "fn helper(x: u64) -> u64 { x ^ 7 }\n"
                               "fn compute(value: u64) -> u64 { helper(value).wrapping_add(9) }")
        self.assertEqual(result["status"], "PROVED_SCOPED", result)
        self.assertTrue(result["query_replay"]["matches"])
        self.assertTrue(result["native_validation"]["all_agree"])
        self.assertTrue(result["source_inputs_unchanged"])
        self.assertTrue((self.root / "result/query.smt2").is_file())

    def test_side_effects_are_unknown(self):
        result = self.run_pair("volatile uint64_t counter; uint64_t calculate(uint64_t x) { counter += x; return x; }",
                               "fn compute(value: u64) -> u64 { value }")
        self.assertEqual(result["status"], "UNKNOWN", result)
        self.assertRegex(result.get("reason", ""), "unsupported")

    def test_actual_signature_mismatch_cannot_be_proved(self):
        result = self.run_pair("uint32_t calculate(uint32_t x) { return x; }",
                               "fn compute(value: u64) -> u64 { value }")
        self.assertEqual(result["status"], "UNKNOWN", result)
        self.assertIn("c-ir", result["reason"])

    def test_actual_rust_return_type_mismatch_cannot_be_proved(self):
        result = self.run_pair("uint64_t calculate(uint64_t x) { return x; }",
                               "fn compute(value: u64) -> u32 { value as u32 }")
        self.assertEqual(result["status"], "UNKNOWN", result)
        self.assertIn("rust-ir", result["reason"])

    def test_stale_success_is_not_reused(self):
        result = self.run_pair("uint64_t calculate(uint64_t x) { return x; }",
                               "fn compute(value: u64) -> u64 { value }")
        self.assertEqual(result["status"], "PROVED_SCOPED", result)
        c, r = functions()
        stale = verify_pair(c, r, [{"c_arg": "x", "rust_arg": "value"}],
                            self.c_root, self.rust_root, self.root / "result")
        self.assertEqual(stale["status"], "UNKNOWN")
        self.assertIn("stale", stale["reason"])
        self.assertEqual(json.loads((self.root / "result/result.json").read_text())["status"], "PROVED_SCOPED")

    def test_stale_source_inventory_is_refused(self):
        c, r = functions()
        c["source_sha256"] = hashlib.sha256(b"obsolete source").hexdigest()
        result = self.run_pair("uint64_t calculate(uint64_t x) { return x; }",
                               "fn compute(value: u64) -> u64 { value }", c, r)
        self.assertEqual(result["status"], "UNKNOWN", result)
        self.assertIn("inventory is stale", result["reason"])
        self.assertFalse((self.root / "result/c.ll").exists())

    def test_explicit_build_flags_apply_to_actual_source(self):
        (self.c_root / "original.c").write_text("#include <stdint.h>\n"
                                               "uint64_t calculate(uint64_t x) { return x ^ MASK; }")
        (self.rust_root / "original.rs").write_text("fn compute(value: u64) -> u64 { value ^ 7 }")
        c, r = functions()
        result = verify_pair(c, r, [{"c_arg": "x", "rust_arg": "value"}], self.c_root,
                             self.rust_root, self.root / "flags", c_flags=["-DMASK=7"])
        self.assertEqual(result["status"], "PROVED_SCOPED", result)
        self.assertEqual(result["build_configuration"]["c_flags"], ["-DMASK=7"])
        self.assertIn("clang", result["toolchains"])
        self.assertIn("rustc", result["toolchains"])


if __name__ == "__main__":
    unittest.main()
