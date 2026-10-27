import asyncio
from collections import Counter
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import AsyncMock, patch

from automatch.integration import post_translation_verify


class IntegrationTests(unittest.IsolatedAsyncioTestCase):
    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.c = self.root / "c"
        self.rust = self.root / "rust"
        self.out = self.root / "evidence"
        self.c.mkdir()
        self.rust.mkdir()
        (self.c / "a.c").write_text("unsigned f(unsigned x) { return x; }\n")
        (self.rust / "lib.rs").write_text("pub fn f(x: u32) -> u32 { x }\n")

    def launcher(self, statuses=("PROVED_SCOPED_CANDIDATE",), exit_code=0,
                 integrity=True, summary_changes=None, missing=False):
        async def launch(*command, **kwargs):
            out = Path(command[command.index("--out") + 1])
            out.mkdir(parents=True)
            if not missing:
                summary = {"schema_version": 2, "project": "sample",
                           "source_integrity": integrity,
                           "statuses": dict(Counter(statuses))}
                summary.update(summary_changes or {})
                (out / "summary.json").write_text(json.dumps(summary))
                (out / "results.json").write_text(json.dumps([{"status": s} for s in statuses]))
            return SimpleNamespace(returncode=exit_code, pid=10101,
                                   communicate=AsyncMock(return_value=(None, None)), kill=AsyncMock())
        return AsyncMock(side_effect=launch)

    async def call(self, **kwargs):
        return await post_translation_verify(self.c, self.rust, self.out, "sample", **kwargs)

    def assert_not_certified(self, result):
        self.assertIs(result["whole_phase_verified"], False)
        self.assertIs(result["can_accept_verified"], False)
        self.assertEqual(result["region_obligations_discharged"], 0)

    async def test_all_scalar_candidates_proved_still_does_not_certify_phase(self):
        launcher = self.launcher(summary_changes={"whole_project_equivalence": "PROVED",
                                                  "whole_phase_verified": True,
                                                  "region_obligations_discharged": 99})
        with patch("automatch.integration.asyncio.create_subprocess_exec", launcher):
            result = await self.call(phase_targets=["a.c:1:function:f"], phase_id=3, transpiler="rust-ortho")
        self.assertEqual(result["verification_status"], "partial")
        self.assertEqual(result["phase_target_locators"], ["a.c:1:function:f"])
        self.assert_not_certified(result)
        saved = json.loads((self.out / "integration-result.json").read_text())
        self.assertEqual(saved, result)

    async def test_candidate_difference_does_not_refute_or_verify_phase(self):
        with patch("automatch.integration.asyncio.create_subprocess_exec", self.launcher(("CANDIDATE_DIFFERENCES",))):
            result = await self.call()
        self.assertEqual(result["verification_status"], "unknown")
        self.assertEqual(result["run_status"], "completed")
        self.assert_not_certified(result)

    async def test_unsuccessful_process_cannot_promote_partial_artifacts(self):
        with patch("automatch.integration.asyncio.create_subprocess_exec", self.launcher(exit_code=2)):
            result = await self.call()
        self.assertEqual(result["verification_status"], "unknown")
        self.assertEqual(result["run_status"], "failed")
        self.assertEqual(result["candidate_statuses"], {})
        self.assert_not_certified(result)

    async def test_integrity_failure_invalidates_candidate_evidence(self):
        with patch("automatch.integration.asyncio.create_subprocess_exec", self.launcher(integrity=False)):
            result = await self.call()
        self.assertEqual(result["verification_status"], "unknown")
        self.assertEqual(result["run_status"], "invalid_evidence")
        self.assertEqual(result["candidate_statuses"], {})

    async def test_missing_evidence_is_unknown_even_on_exit_zero(self):
        with patch("automatch.integration.asyncio.create_subprocess_exec", self.launcher(missing=True)):
            result = await self.call()
        self.assertEqual(result["run_status"], "invalid_evidence")
        self.assert_not_certified(result)

    async def test_inconsistent_or_foreign_summary_is_rejected(self):
        for changes in ({"project": "other"}, {"statuses": {}}, {"schema_version": 99}):
            with self.subTest(changes=changes):
                self.out = self.root / ("evidence-" + str(len(list(self.root.iterdir()))))
                with patch("automatch.integration.asyncio.create_subprocess_exec", self.launcher(summary_changes=changes)):
                    result = await self.call()
                self.assertEqual(result["run_status"], "invalid_evidence")
                self.assert_not_certified(result)

    async def test_stale_output_is_not_read_or_overwritten(self):
        self.out.mkdir()
        prior = self.out / "summary.json"
        prior.write_text('{"whole_phase_verified": true}')
        launcher = self.launcher()
        with patch("automatch.integration.asyncio.create_subprocess_exec", launcher):
            result = await self.call()
        launcher.assert_not_called()
        self.assertEqual(result["run_status"], "invalid_input")
        self.assertEqual(prior.read_text(), '{"whole_phase_verified": true}')
        self.assertFalse((self.out / "integration-result.json").exists())

    async def test_api_key_inherits_without_command_or_file_serialization(self):
        launcher = self.launcher()
        fake_secret = "example-test-credential-do-not-serialize"
        coverage = self.root / "coverage.json"
        coverage.write_text("[]")
        with patch.dict(os.environ, {"DEEPSEEK_API_KEY": fake_secret}), \
                patch("automatch.integration.asyncio.create_subprocess_exec", launcher):
            result = await self.call(llm=True, model="deepseek-chat", coverage=coverage,
                                     c_flags=["-DVALUE=1", "-I../include"])
        command = launcher.call_args.args
        self.assertNotIn("env", launcher.call_args.kwargs)
        self.assertIn("--llm", command)
        self.assertIn("--c-flag=-DVALUE=1", command)
        self.assertIn("--c-flag=-I../include", command)
        self.assertEqual(command[command.index("--coverage") + 1], str(coverage.resolve()))
        self.assertNotIn(fake_secret, repr(command))
        self.assertNotIn(fake_secret, json.dumps(result))
        self.assertNotIn(fake_secret, (self.out / "integration-result.json").read_text())

    async def test_timeout_stops_subprocess_group_and_rejects_evidence(self):
        process = SimpleNamespace(returncode=-9, pid=10101,
                                  communicate=AsyncMock(side_effect=[asyncio.TimeoutError(), (None, None)]),
                                  kill=AsyncMock())
        with patch("automatch.integration.asyncio.create_subprocess_exec", AsyncMock(return_value=process)), \
                patch("automatch.integration.os.killpg") as killpg:
            result = await self.call(timeout_s=1)
        if os.name == "posix":
            killpg.assert_called_once()
        self.assertEqual(result["run_status"], "timeout")
        self.assertEqual(result["verification_status"], "unknown")
        self.assert_not_certified(result)

    async def test_launch_error_is_safe_and_unknown(self):
        with patch("automatch.integration.asyncio.create_subprocess_exec", AsyncMock(side_effect=OSError("private details"))):
            result = await self.call()
        self.assertEqual(result["run_status"], "launch_failed")
        self.assertNotIn("private details", json.dumps(result))
        self.assert_not_certified(result)

    async def test_nonfinite_or_noninteger_budgets_do_not_launch(self):
        launcher = self.launcher()
        for kwargs in ({"timeout_s": float("nan")}, {"timeout_s": float("inf")},
                       {"max_checks": 1.5}, {"max_agent_calls": True}):
            with self.subTest(kwargs=kwargs), patch("automatch.integration.asyncio.create_subprocess_exec", launcher):
                result = await self.call(**kwargs)
            self.assertEqual(result["run_status"], "invalid_input")
        launcher.assert_not_called()

    async def test_contract_crate_and_memory_options_forwarded(self):
        launcher=self.launcher();contract=self.root/'contract.json';contract.write_text('{}')
        database=self.c/'compile_commands.json';database.write_text('[]')
        with patch("automatch.integration.asyncio.create_subprocess_exec",launcher):
            result=await self.call(contract=contract,compile_commands=database,cargo_manifest='sub/Cargo.toml',cargo_package='project',cargo_features=['variant'],no_default_features=True,memory_max_elements=4,loop_bound=12)
        command=launcher.call_args.args
        self.assertEqual(command[command.index('--memory-max-elements')+1],'4')
        self.assertEqual(command[command.index('--loop-bound')+1],'12')
        self.assertEqual(command[command.index('--cargo-feature')+1],'variant')
        self.assertIn('--no-default-features',command)
        self.assertEqual(command[command.index('--compile-commands')+1],str(database.resolve()))
        self.assert_not_certified(result)


if __name__ == "__main__":
    unittest.main()
