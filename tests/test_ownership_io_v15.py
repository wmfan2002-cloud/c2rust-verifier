"""Unit & integration tests for v1.5 extended heap/ownership/pointer-diff/I/O verification."""
from __future__ import annotations

import dataclasses
import tempfile
import unittest
from pathlib import Path

from automatch.correspondence import argument_maps
from automatch.extract import extract_c, extract_rust
from automatch.io_contracts import detect_relation as detect_io
from automatch.memory import proposals as mem_proposals
from automatch.ownership_contracts import detect_relation as detect_own
from automatch.verify import verify_pair

SUITE_ROOT = Path(__file__).resolve().parents[1] / "benchmarks" / "v15-extended-suite"


def _to_dict(x):
    return x if isinstance(x, dict) else dataclasses.asdict(x)


class TestOwnershipAndIoV15(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.c_root = SUITE_ROOT / "c"
        cls.r_root = SUITE_ROOT / "rust"
        cls.c_inv = {_to_dict(f)["name"]: _to_dict(f) for f in extract_c(cls.c_root)}
        cls.r_inv = {_to_dict(f)["name"]: _to_dict(f) for f in extract_rust(cls.r_root)}

    def _run_pair(self, name: str, td: Path) -> dict:
        cf, rf = self.c_inv[name], self.r_inv[name]
        mapping = detect_own(cf, rf) or detect_io(cf, rf)
        if mapping is None:
            mp = mem_proposals(cf, rf, 3, 4, 16, advanced_memory=True)
            mapping = mp[0] if mp else argument_maps(cf, rf, 4)[0]
        crate_cfg = {"manifest": "Cargo.toml", "profile": "release", "shared_target_dir": str(td / "_shared")}
        return verify_pair(cf, rf, mapping, self.c_root, self.r_root, td / name, timeout_s=25, crate_config=crate_cfg)

    def test_realloc_grow_shrink_and_uaf_rejection(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self.assertEqual(self._run_pair("realloc_grow_sum", root)["status"], "PROVED_SCOPED")
            self.assertEqual(self._run_pair("realloc_shrink_prefix", root)["status"], "PROVED_SCOPED")
            self.assertEqual(self._run_pair("realloc_buggy_sum", root)["status"], "DIFFERENT")
            uaf = self._run_pair("realloc_use_after_old_ptr", root)
            self.assertEqual(uaf["status"], "UNKNOWN")
            self.assertIn("use_after_free", str(uaf.get("reason", "")))

    def test_ownership_box_transfer_and_leak_rejection(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self.assertEqual(self._run_pair("box_create_doubled", root)["status"], "PROVED_SCOPED")
            self.assertEqual(self._run_pair("box_option_positive", root)["status"], "PROVED_SCOPED")
            self.assertEqual(self._run_pair("box_consume_and_free", root)["status"], "PROVED_SCOPED")
            self.assertEqual(self._run_pair("box_consume_buggy_val", root)["status"], "DIFFERENT")
            leak = self._run_pair("box_consume_memory_leak", root)
            self.assertEqual(leak["status"], "UNKNOWN")
            self.assertIn("leak", str(leak.get("reason", "")).lower())

    def test_same_alloc_ptr_diff_and_stream_io(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            self.assertEqual(self._run_pair("ptr_span_diff", root)["status"], "PROVED_SCOPED")
            self.assertEqual(self._run_pair("ptr_span_diff_buggy", root)["status"], "DIFFERENT")
            self.assertEqual(self._run_pair("stream_read_u16_le", root)["status"], "PROVED_SCOPED")
            self.assertEqual(self._run_pair("stream_copy_transform", root)["status"], "PROVED_SCOPED")
            self.assertEqual(self._run_pair("stream_read_u16_buggy_endian", root)["status"], "DIFFERENT")
            self.assertEqual(self._run_pair("stream_copy_off_by_one_pos", root)["status"], "DIFFERENT")


if __name__ == "__main__":
    unittest.main()
