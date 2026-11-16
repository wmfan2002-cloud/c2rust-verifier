"""Fail-closed post-translation hook for automatic correspondence checking.

The subprocess inherits credentials from its environment; the hook neither
accepts API-key values nor writes process output or environment variables.
Candidate-level evidence never certifies an entire translation phase.
"""
from __future__ import annotations

import asyncio
from collections import Counter
import json
import math
import os
from pathlib import Path
import re
import signal
import sys
from typing import Sequence
from urllib.parse import urlsplit


def _result(project, phase_targets, transpiler, phase_id):
    return {
        "schema_version": 1,
        "project": project,
        "transpiler": transpiler,
        "phase_id": phase_id,
        "phase_target_locators": list(phase_targets),
        "phase_targets_are_search_metadata_only": True,
        "verification_status": "unknown",
        "whole_phase_verified": False,
        "can_accept_verified": False,
        "run_status": "not_started",
        "pipeline_exit_code": None,
        "source_integrity": None,
        "candidate_statuses": {},
        "region_obligations_discharged": 0,
        "reason": "Complete phase contract closure is not implemented.",
        "scope": "Candidate scalar/typed-memory contract equivalence; no whole-phase, caller, general heap or I/O certification.",
    }


def _persist(out: Path, result: dict) -> dict:
    """Only call after this invocation launched into an empty output directory."""
    if out.is_dir():
        path = out / "integration-result.json"
        temporary = out / "integration-result.json.tmp"
        temporary.write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
        temporary.replace(path)
    return result


async def _terminate(process) -> None:
    # Give the pipeline's SIGTERM handler time to kill/reap its separately
    # grouped compiler/solver children before escalating the parent group.
    try:
        if os.name == "posix" and process.pid and process.pid > 0:
            os.killpg(process.pid, signal.SIGTERM)
        else:
            process.terminate()
    except ProcessLookupError:
        pass
    try:
        await asyncio.wait_for(process.communicate(),timeout=5)
    except asyncio.TimeoutError:
        try:
            if os.name == "posix" and process.pid and process.pid > 0:
                os.killpg(process.pid, signal.SIGKILL)
            else:
                process.kill()
        except ProcessLookupError:
            pass
        await process.communicate()


async def post_translation_verify(
    c_root: str | Path,
    rust_root: str | Path,
    out: str | Path,
    project: str,
    *,
    llm: bool = False,
    model: str = "auto",
    phase_targets: Sequence[str] = (),
    transpiler: str | None = None,
    phase_id: str | int | None = None,
    provenance: str | Path | None = None,
    coverage: str | Path | None = None,
    python_executable: str | Path | None = None,
    base_url: str = "https://api.deepseek.com",
    api_key_env: str = "DEEPSEEK_API_KEY",
    authorize_source: bool = False,
    api_budget_usd: float = 0.0,
    reasoning_effort: str = "high",
    timeout_s: float = 900,
    check_timeout_s: int = 20,
    api_timeout_s: int = 60,
    max_functions: int = 20,
    max_checks: int = 80,
    max_agent_calls: int = 12,
    k: int = 6,
    rounds: int = 2,
    permutations: int = 6,
    c_flags: Sequence[str] = (),
    compile_commands: str | Path | None = None,
    contract: str | Path | None = None,
    cargo_manifest: str | None = None,
    cargo_package: str | None = None,
    cargo_profile: str = "release",
    cargo_features: Sequence[str] = (),
    no_default_features: bool = False,
    memory_max_elements: int = 3,
    buffer_max_length: int = 3,
    loop_bound: int = 16,
    candidate_pool: int = 256,
    c_link_mode: str = "auto",
    record_contracts: bool = True,
    prepare_build: bool = False,
    fetch_dependencies: bool = False,
    repair: bool = False,
    repair_max_functions: int = 1,
    repair_max_patches: int = 6,
) -> dict:
    """Run the pipeline without asking for manual C/Rust correspondence pairs.

    ``phase_targets`` preserves original transpiler locators for auditing; it
    does not filter extraction or assert a correspondence. ``coverage`` can
    prioritize uncovered C spans. Budget exclusions remain unknown.

    Build success belongs to the caller. Even a successful run with every
    candidate proved returns ``can_accept_verified=False`` because intended
    correspondence, observation contracts and phase closure are not proved.
    """
    if isinstance(phase_targets, str) or not all(isinstance(x, str) for x in phase_targets):
        raise ValueError("phase_targets must be a sequence of component locator strings")
    result = _result(project, phase_targets, transpiler, phase_id)
    c_root, rust_root, out = (Path(p).expanduser().resolve() for p in (c_root, rust_root, out))
    if not c_root.is_dir() or not rust_root.is_dir():
        result.update(run_status="invalid_input", reason="Both source roots must be existing directories.")
        return result
    if any(out == root or out.is_relative_to(root) for root in (c_root, rust_root)):
        result.update(run_status="invalid_input", reason="Evidence output must be outside both source roots.")
        return result
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        result.update(run_status="invalid_input", reason="A fresh empty output directory is required; existing evidence was not read.")
        return result
    integer_budgets = [check_timeout_s, api_timeout_s, max_functions, max_checks, k, rounds, permutations]
    if (not isinstance(timeout_s, (int, float)) or isinstance(timeout_s, bool)
            or not math.isfinite(timeout_s) or timeout_s <= 0
            or any(type(x) is not int or x <= 0 for x in integer_budgets)
            or type(max_agent_calls) is not int or max_agent_calls < 0):
        result.update(run_status="invalid_input", reason="Execution budgets must be positive; the agent-call budget may be zero.")
        return result
    if c_link_mode not in {'auto','single','all'} or type(record_contracts)!=bool:
        result.update(run_status='invalid_input',reason='Invalid C linkage or record configuration.')
        return result
    if (type(memory_max_elements)!=int or not 0<=memory_max_elements<=16
            or type(buffer_max_length)!=int or not 0<=buffer_max_length<=8
            or type(loop_bound)!=int or not 1<=loop_bound<=64
            or type(candidate_pool)!=int or candidate_pool<1
            or isinstance(cargo_features,str) or not all(isinstance(x,str) for x in cargo_features)
            or type(no_default_features)!=bool):
        result.update(run_status="invalid_input",reason="Invalid memory, search or Cargo configuration.")
        return result
    if isinstance(c_flags, str) or not all(isinstance(flag, str) for flag in c_flags):
        result.update(run_status="invalid_input", reason="c_flags must be a sequence of compiler argument strings.")
        return result
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", api_key_env):
        result.update(run_status="invalid_input", reason="api_key_env must name an environment variable, not contain a credential.")
        return result
    try:
        endpoint = urlsplit(base_url)
    except ValueError:
        result.update(run_status="invalid_input", reason="The model endpoint is malformed.")
        return result
    if llm and (endpoint.scheme != "https" or not endpoint.netloc or endpoint.username or endpoint.password or endpoint.query or endpoint.fragment):
        result.update(run_status="invalid_input", reason="The model endpoint must use HTTPS without credentials, query parameters or fragments.")
        return result
    if type(authorize_source)!=bool or not 0<=api_budget_usd<=1000 or reasoning_effort not in {'none','low','high','max'}:
        raise ValueError('Invalid DeepSeek authorization, budget or effort')
    command = [str(python_executable or sys.executable), "-m", "automatch.pipeline",
               "--project", project, "--c-root", str(c_root), "--rust-root", str(rust_root), "--out", str(out),
               "--model", model, "--base-url", base_url, "--api-key-env", api_key_env,
               "--timeout", str(check_timeout_s), "--api-timeout", str(api_timeout_s),
               "--max-functions", str(max_functions), "--max-checks", str(max_checks),
               "--max-agent-calls", str(max_agent_calls), "--k", str(k),
               "--rounds", str(rounds), "--permutations", str(permutations)]
    command.extend(['--api-budget-usd',str(api_budget_usd),'--reasoning-effort',reasoning_effort])
    if authorize_source:command.append('--authorize-source')
    for name,value in [('prepare-build',prepare_build),('fetch-dependencies',fetch_dependencies),('repair',repair)]:
        if type(value)!=bool:raise ValueError('build/repair switches must be boolean')
        if value:command.append('--'+name)
    if type(repair_max_functions)!=int or repair_max_functions<1 or type(repair_max_patches)!=int or not 1<=repair_max_patches<=32:raise ValueError('invalid repair budget')
    command.extend(['--repair-max-functions',str(repair_max_functions),'--repair-max-patches',str(repair_max_patches)])
    if llm:
        command.append("--llm")
    for option, path in (("--provenance", provenance), ("--coverage", coverage), ("--contract", contract), ("--compile-commands", compile_commands)):
        if path is not None:
            path = Path(path).expanduser().resolve()
            if not path.is_file():
                result.update(run_status="invalid_input", reason=f"{option} must refer to an existing JSON file.")
                return result
            command.extend([option, str(path)])
    for option,value in [("--cargo-manifest",cargo_manifest),("--cargo-package",cargo_package),("--cargo-profile",cargo_profile),
                         ("--memory-max-elements",memory_max_elements),("--buffer-max-length",buffer_max_length),("--loop-bound",loop_bound),("--candidate-pool",candidate_pool),("--c-link-mode",c_link_mode)]:
        if value is not None:command.extend([option,str(value)])
    for feature in cargo_features:command.extend(["--cargo-feature",feature])
    if not record_contracts:command.append('--no-records')
    if no_default_features:command.append("--no-default-features")
    for flag in c_flags:
        command.append("--c-flag=" + flag)
    try:
        process = await asyncio.create_subprocess_exec(
            *command,
            cwd=str(Path(__file__).resolve().parent.parent),
            stdin=asyncio.subprocess.DEVNULL,
            stdout=asyncio.subprocess.DEVNULL,
            stderr=asyncio.subprocess.DEVNULL,
            start_new_session=os.name == "posix",
            # No explicit env: inherit the caller's key without serializing it.
        )
    except (OSError, ValueError):
        result.update(run_status="launch_failed", reason="The verification subprocess could not be launched.")
        return result
    try:
        await asyncio.wait_for(process.communicate(), timeout=timeout_s)
    except asyncio.TimeoutError:
        await _terminate(process)
        result.update(run_status="timeout", pipeline_exit_code=process.returncode,
                      reason="The run exceeded its time budget; partial artifacts are not accepted as verified evidence.")
        return _persist(out, result)
    except asyncio.CancelledError:
        await _terminate(process)
        raise
    result["pipeline_exit_code"] = process.returncode
    if process.returncode != 0:
        result.update(run_status="failed", reason="The pipeline exited unsuccessfully; partial evidence is not accepted.")
        return _persist(out, result)
    try:
        summary = json.loads((out / "summary.json").read_text())
        rows = json.loads((out / "results.json").read_text())
        if not isinstance(summary, dict) or summary.get("schema_version") != 2:
            raise ValueError("unsupported summary")
        if summary.get("project") != project or not isinstance(rows, list) or not rows:
            raise ValueError("missing or mismatched result")
        if any(not isinstance(row, dict) or not isinstance(row.get("status"), str) for row in rows):
            raise ValueError("invalid results")
        counts = dict(Counter(row["status"] for row in rows))
        if counts != summary.get("statuses"):
            raise ValueError("inconsistent result counts")
    except (OSError, ValueError, TypeError):
        result.update(run_status="invalid_evidence", reason="Pipeline evidence is absent, malformed, incompatible or inconsistent.")
        return _persist(out, result)
    result["source_integrity"] = summary.get("source_integrity") is True
    if not result["source_integrity"]:
        result.update(run_status="invalid_evidence", reason="Source integrity was not established; candidate results are invalidated.")
        return _persist(out, result)
    result.update(run_status="completed", candidate_statuses=counts,
                  evidence={"summary": "summary.json", "candidates": "results.json", "source_manifest": "source-manifest.json", "verification_coverage":"verification-coverage.json", "diagnoses":"diagnoses.json", "transpiler_feedback":"transpiler-feedback.json"})
    if counts.get("PROVED_SCOPED_CANDIDATE", 0):
        result["verification_status"] = "partial"
        result["reason"] = "Some candidate relations were proved under recorded scalar or memory contracts; intended correspondence and complete phase contract closure remain unproved."
    else:
        result["reason"] = "No scoped candidate proof was established; differences may reflect a wrong correspondence or a translation defect."
    # Deliberately do not propagate whole-project/phase claims from any summary.
    return _persist(out, result)
