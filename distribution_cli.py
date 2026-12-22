#!/usr/bin/env python3
"""C-to-Rust verifier, single-file distribution (2.1.0.dev1).

REQUIREMENTS: Python 3.11+ (tested with 3.12), Clang, rustc, cvc5==1.3.1.
For relational families, install the source package with pip install '.[families]'.
For the basic solver only:
    python3 -m venv .venv
    .venv/bin/python -m pip install cvc5==1.3.1
    .venv/bin/python c2rust_verifier.py

With no arguments, run regression tests, an automatic matching demonstration,
and the real post-translation integration hook. No API key is needed.
    python3 c2rust_verifier.py --self-test --out test-results
    python3 c2rust_verifier.py --check-env

For Cargo projects, --rust-root must include Cargo.toml, modules and local
dependencies. Options: --cargo-manifest (relative path), --cargo-package,
--cargo-profile, --cargo-feature (repeatable), --no-default-features.
Cargo verification builds are offline. --fetch-dependencies fetches declared
dependencies first; --prepare-build runs recognized C build rules on a snapshot.
--memory-max-elements bounds typed slices (default 3); --loop-bound bounds CFG repeats.
--compile-commands preserves supported per-file C build settings.
Named nested return structs and fixed arrays (up to eight scalar leaves),
fieldless enums, byte/Unicode relations and scalar Result/Option outcomes have
explicit contracts. C external definitions are resolved by a cached provider index.
Safe observation bridges preserve forbid(unsafe_code) in supported library crates. --contract accepts an explicit JSON observation contract; unsupported clauses
are UNKNOWN. See verification/verification-coverage.json and diagnoses.json.
--repair proposes bounded Rust edits on copies and requires fixed-contract proof,
frozen C-oracle tests, Cargo regressions and repository rechecking before acceptance.
An accepted candidate patch still requires intended-correspondence validation.

To check your own sources (no manually supplied function pairs):
    python3 c2rust_verifier.py --c-root original-c --rust-root translated-rust \
        --project my-project --out project-results

Use a NEW output directory, outside both source trees. C build flags may be
passed as --c-flag=-DMACRO=1. Optional --coverage accepts a JSON list of
{file,start_line,end_line,count} records; count=0 prioritizes uncovered C spans.
Coverage prioritization does not prove those spans or callers equivalent.

Optional --llm enables live DeepSeek correspondence proposals and review,
using DEEPSEEK_API_KEY from the environment. It sends source snippets to that
provider. Offline matching and verification are the default; no API requests
or package installations happen implicitly. No credential is included.

Outputs: results.txt, results.json, logs, and verification/ with source
snapshots, mappings, LLVM IR, SMT queries, solver results and native replay.
verification/transpiler-feedback.json provides structured diagnoses and source spans.
Readable Python modules are embedded below and unpacked into _runtime/ on
each run. No other source file needs to be sent with this file.

Project integration: invoke this file after translation with subprocess.run
([sys.executable, 'c2rust_verifier.py', '--c-root', c_dir, '--rust-root', r_dir,
  '--out', fresh_evidence_dir], check=False), then read results.json.
Exit 0 means the run completed (or self-tests met expectations), NOT that the
project is equivalent. Exit 1 means failed self-tests; 2 means invalid setup
or run failure; 130 means interrupted. Inspect candidate statuses separately.

Scope: selected scalar, explicit plain-char byte-pattern, bounded memory and logical-record return relations on the compiled target. The solver,
restricted IR translator, adapters, compilers and system headers are trusted.
PROVED_SCOPED_CANDIDATE is not proof of intended correspondence or repository
equivalence. CANDIDATE_DIFFERENCES can also indicate an incorrect mapping.
Unsupported pointer/heap/state/receiver relations and loops remain UNKNOWN.
Whole-project equivalence remains UNKNOWN, even when this self-test passes.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import time
from uuid import uuid4

VERSION = "2.1.0.dev1"

# EMBEDDED_FILES_INSERTED_HERE


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, allow_nan=False) + "\n", encoding="utf-8")


def probe(command):
    try:
        p = subprocess.run(command, capture_output=True, text=True, timeout=15)
        return {"ok": p.returncode == 0, "version": p.stdout.strip() if p.returncode == 0 else "unavailable"}
    except (OSError, subprocess.TimeoutExpired):
        return {"ok": False, "version": "unavailable"}


def environment():
    compiler = {name: probe([shutil.which(name) or name, "--version"]) for name in ("clang", "rustc")}
    solver_python = os.environ.get("AUTOMATCH_SOLVER_PYTHON", sys.executable)
    solver = probe([solver_python, "-c", "import cvc5; print(cvc5.__version__)"])
    data = {"system": platform.system(), "macos_version": platform.mac_ver()[0],
            "machine": platform.machine(), "python": platform.python_version(),
            "compilers": compiler, "cvc5": solver,
            "separate_solver_interpreter": solver_python != sys.executable}
    data["ready"] = (sys.version_info >= (3, 11) and sys.platform in ("darwin", "linux")
                     and solver["ok"] and all(item["ok"] for item in compiler.values()))
    data["setup"] = "Use Python 3.11+ (3.12 tested), clang and rustc on PATH, and install cvc5==1.3.1 into that Python environment."
    return data


def execute(command, runtime, log):
    """Run a child with isolated module lookup, retaining its output as evidence."""
    child_env = os.environ.copy()
    child_env["PYTHONPATH"] = str(runtime)
    with log.open("w", encoding="utf-8") as stream:
        process = subprocess.Popen(command, cwd=runtime, env=child_env,
                                   stdin=subprocess.DEVNULL, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            return process.wait()
        except BaseException:
            if process.poll() is None:
                try:
                    os.killpg(process.pid, signal.SIGTERM)
                    process.wait(timeout=10)
                except ProcessLookupError:
                    pass
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
            raise


def unpack(out):
    runtime = out / "_runtime"
    runtime.mkdir()
    manifest = {}
    for relative, content in EMBEDDED_FILES.items():
        path = runtime / relative
        if not path.resolve().is_relative_to(runtime.resolve()):
            raise ValueError("invalid embedded path")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
        manifest[relative] = hashlib.sha256(path.read_bytes()).hexdigest()
    write_json(out / "embedded-source-sha256.json", manifest)
    return runtime


def load(path):
    return json.loads(path.read_text(encoding="utf-8"))


def inspect_verification(directory):
    summary = load(directory / "summary.json")
    rust_names = {row["id"]: row["name"] for row in load(directory / "inventory-rust.json")}
    candidates = []
    for row in load(directory / "results.json"):
        proofs, differences = [], []
        for attempt in row.get("attempts", []):
            checked = attempt["verification"]
            item = {"rust_entry": attempt["rust_entry"],
                    "rust_name": rust_names.get(attempt["rust_entry"], "unknown"),
                    "argument_mapping": attempt["argument_mapping"],
                    "artifact_directory": attempt["artifact_directory"]}
            if checked.get("status") == "PROVED_SCOPED":
                item.update(observation_contract=checked.get("observation_contract"),length_results=checked.get("length_results"),extent_results=checked.get("extent_results"),query_replay=checked.get("query_replay"),
                            native_validation=checked.get("native_validation"))
                proofs.append(item)
            elif checked.get("status") == "DIFFERENT":
                item["counterexample"] = checked.get("counterexample")
                differences.append(item)
        candidates.append({"c_name": row["c_name"], "status": row["status"],
                           "proofs": proofs, "candidate_differences": differences,
                           "reason": row.get("reason")})
    return {"summary": summary, "candidates": candidates}


def self_test(runtime, out):
    print("Running embedded regression tests...", flush=True)
    regression_exit = execute([sys.executable, str(runtime / "selftest_regression.py"),
                               str(out / "regression.json")], runtime, out / "regression.log")
    regression = load(out / "regression.json")
    print("Running automatic structural matching and verification...", flush=True)
    command = [sys.executable, "-m", "automatch.pipeline", "--project", "automatic-self-test",
               "--c-root", str(runtime / "examples/structural/c"),
               "--rust-root", str(runtime / "examples/structural/rust"),
               "--out", str(out / "verification"), "--k", "4", "--max-functions", "3",
               "--max-checks", "30", "--timeout", "30"]
    demo_exit = execute(command, runtime, out / "verification.log")
    demo = inspect_verification(out / "verification") if demo_exit == 0 else {}
    print("Running the post-translation integration hook...", flush=True)
    hook_exit = execute([sys.executable, str(runtime / "selftest_integration.py"),
                         str(out / "integration")], runtime, out / "integration.log")
    hook_path = out / "integration/integration-result.json"
    hook = load(hook_path) if hook_path.exists() else {}
    actual = {row["c_name"]: row["status"] for row in demo.get("candidates", [])}
    expected = {"pack_words": "PROVED_SCOPED_CANDIDATE",
                "rotate_byte": "PROVED_SCOPED_CANDIDATE", "flip_upper_bit": "CANDIDATE_DIFFERENCES"}
    mutation = next((row for row in demo.get("candidates", []) if row["c_name"] == "flip_upper_bit"), {})
    mutation_confirmed = any(d["rust_name"] == "changed_upper_bit"
                             and d.get("counterexample", {}).get("confirmed")
                             and d["counterexample"]["c_output_bits"] ^ d["counterexample"]["rust_output_bits"] == 1 << 48
                             for d in mutation.get("candidate_differences", []))
    checks = {
        "regression_suite_passes_without_skips": regression_exit == 0 and regression["run"] > 0 and regression["skipped"] == 0,
        "automatic_demo_matches_expected_statuses": demo_exit == 0 and actual == expected,
        "deliberate_bit48_mutation_replays": mutation_confirmed,
        "sources_unchanged": demo.get("summary", {}).get("source_integrity") is True,
        "integration_runs_automatically": hook_exit == 0 and hook.get("run_status") == "completed",
        "integration_reports_partial_and_no_whole_phase_proof": hook.get("verification_status") == "partial" and hook.get("whole_phase_verified") is False and hook.get("can_accept_verified") is False,
        "whole_project_stays_unknown": demo.get("summary", {}).get("whole_project_equivalence") == "UNKNOWN" and demo.get("summary", {}).get("region_obligations_discharged") == 0,
    }
    passed = all(checks.values())
    return {"run_status": "SELF_TEST_PASSED" if passed else "SELF_TEST_FAILED",
            "checks": checks, "regression": regression, "demonstration": demo,
            "integration": hook, "live_model_used": False}, 0 if passed else 1


def project_run(args, runtime, out):
    command = [sys.executable, "-m", "automatch.pipeline", "--project", args.project,
               "--c-root", str(args.c_root), "--rust-root", str(args.rust_root),
               "--out", str(out / "verification")]
    for name in ("k", "max_functions", "max_checks", "timeout", "max_agent_calls", "rounds", "permutations", "api_timeout", "model", "base_url", "api_key_env", "reasoning_effort", "api_budget_usd", "api_max_tokens", "api_retries", "api_concurrency", "max_diagnoses"):
        command.extend(["--" + name.replace("_", "-"), str(getattr(args, name, {"reasoning_effort":"high", "api_budget_usd":0.0, "api_max_tokens":4096, "api_retries":2, "api_concurrency":2, "max_diagnoses":2}.get(name)))])
    if args.llm:
        command.append("--llm")
    for name in ("coverage", "provenance", "contract", "compile_commands", "proof_cache_dir", "fuzz_harness", "fuzz_corpus"):
        if getattr(args, name, None):
            command.extend(["--" + name.replace("_", "-"), str(getattr(args, name).expanduser().resolve())])
    for name in ("cargo_manifest", "cargo_package", "cargo_profile", "candidate_pool", "buffer_max_length", "memory_max_elements", "loop_bound", "c_link_mode", "prepare_timeout", "repair_max_functions", "repair_max_patches", "repair_rounds", "repair_test_timeout", "jobs", "fuzz_iters"):
        value = getattr(args, name, None)
        if value is not None:
            command.extend(["--" + name.replace("_", "-"), str(value)])
    for feature in args.cargo_feature:
        command.extend(["--cargo-feature", feature])
    if args.no_records:command.append('--no-records')
    if not getattr(args,'auto_prepare',True):command.append('--no-auto-prepare')
    if not getattr(args,'compositional',True):command.append('--no-compositional')
    if not getattr(args,'advanced_memory',True):command.append('--no-advanced-memory')
    if not getattr(args,'pbt_prefilter',True):command.append('--no-pbt-prefilter')
    if not getattr(args,'unbounded_induction',True):command.append('--no-unbounded-induction')
    if not getattr(args,'export_verus',True):command.append('--no-export-verus')
    if not getattr(args,'adaptive_timeout',True):command.append('--no-adaptive-timeout')
    if getattr(args,'proof_cache',False):command.append('--proof-cache')
    for name in ['prepare_build','fetch_dependencies','repair','authorize_source','api_stream','diagnose_unknown']:
        if getattr(args,name,False):command.append('--'+name.replace('_','-'))
    if args.no_default_features:
        command.append("--no-default-features")
    command += ["--c-flag=" + flag for flag in args.c_flag]
    code = execute(command, runtime, out / "verification.log")
    if code:
        return {"run_status": "RUN_FAILED", "pipeline_exit_code": code,
                "reason": "See verification.log; incomplete evidence is not accepted."}, 2
    return {"run_status": "COMPLETED", "verification": inspect_verification(out / "verification"),
            "live_model_requested": args.llm,
            "live_model_used": any(e.get('endpoint')=='/chat/completions' and e.get('status')=='OK' for e in
                (json.loads((out/'verification/deepseek-usage.json').read_text()).get('events',[]) if (out/'verification/deepseek-usage.json').exists() else []))}, 0


def save_report(out, report):
    write_json(out / "results.json", report)
    lines = ["C-TO-RUST VERIFIER: TEST / RUN RESULTS", "", "Version: " + VERSION,
             "Recorded at (UTC): " + report["started_at_utc"],
             "Run status: " + report["run_status"],
             "Python file SHA256: " + report["verifier_sha256"], "",
             "Environment: " + json.dumps(report["environment"], indent=2), ""]
    if "regression" in report:
        lines += ["Regression tests: " + json.dumps(report["regression"]), "",
                  "Automation checks: " + json.dumps(report["checks"], indent=2), ""]
    verified = report.get("demonstration", report.get("verification", {}))
    if verified:
        summary = verified["summary"]
        lines += ["C functions: " + str(summary["c_functions"]),
                  "Rust functions: " + str(summary["rust_functions"]),
                  "Candidate checks: " + str(summary["checks_attempted"]),
                  "Statuses: " + json.dumps(summary["statuses"]),
                  "Original and snapshot source integrity: " + str(summary["source_integrity"]), ""]
        for row in verified["candidates"]:
            lines.append(row["c_name"] + ": " + row["status"])
            for proof in row["proofs"]:
                lines.append("  Proved candidate: " + proof["rust_name"] + " (" + proof["rust_entry"] + "); argument mapping: " + json.dumps(proof["argument_mapping"]))
            if row["c_name"] == "flip_upper_bit":
                for difference in row["candidate_differences"]:
                    if difference["rust_name"] == "changed_upper_bit":
                        lines.append("  Deliberate mutation witness: " + json.dumps(difference["counterexample"]))
    if report.get("reason"):
        lines += ["", "Reason: " + report["reason"]]
    lines += ["", "Elapsed seconds: " + str(report["seconds"]), "",
              "INTERPRETATION", "Self-test success means the verifier behaved as expected on these tests.",
              "Offline candidate search was used unless live_model_used is true in results.json.",
              "A scoped proof checks the recorded scalar or bounded memory-state contract on the compiled target.",
              "Candidate differences can indicate a wrong correspondence or a translation defect.",
              "General aliasing, arbitrary structures, allocation, unsupported receivers and unestablished termination remain UNKNOWN.",
              "No uncovered caller region is discharged. Whole-project equivalence is UNKNOWN.",
              "Exit zero is run completion, not permission to accept a whole translation as verified.", "",
              "REPRODUCTION", "python3 c2rust_verifier.py --self-test --out fresh-test-results",
              "python3 c2rust_verifier.py --c-root original-c --rust-root translated-rust --out fresh-project-results",
              "Read the Python file header or run --help for setup and integration instructions.",
              "Retain the output folder for raw compiler, solver and replay evidence."]
    (out / "results.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--version", action="version", version=VERSION)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--buffer-max-length", type=int, choices=range(0,9), default=3)
    parser.add_argument("--check-env", action="store_true")
    parser.add_argument("--c-root", type=Path)
    parser.add_argument("--rust-root", type=Path)
    parser.add_argument("--project", default="my-project")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--llm", action="store_true")
    parser.add_argument('--authorize-source',action='store_true')
    parser.add_argument('--reasoning-effort',choices=['none','low','high','max'],default='high')
    parser.add_argument('--api-budget-usd',type=float,default=0.0)
    parser.add_argument('--api-max-tokens',type=int,default=4096)
    parser.add_argument('--api-retries',type=int,default=2)
    parser.add_argument('--api-concurrency',type=int,default=2)
    parser.add_argument('--api-stream',action='store_true')
    parser.add_argument('--diagnose-unknown',action='store_true')
    parser.add_argument('--max-diagnoses',type=int,choices=range(1,9),default=2)
    parser.add_argument("--contract", type=Path)
    parser.add_argument("--compile-commands", type=Path)
    parser.add_argument("--c-link-mode",choices=["auto","single","all"],default="auto")
    parser.add_argument("--no-records",action="store_true")
    parser.add_argument("--compositional",dest="compositional",action="store_true",default=True)
    parser.add_argument("--no-compositional",dest="compositional",action="store_false")
    parser.add_argument("--advanced-memory",dest="advanced_memory",action="store_true",default=True)
    parser.add_argument("--no-advanced-memory",dest="advanced_memory",action="store_false")
    parser.add_argument("--pbt-prefilter",dest="pbt_prefilter",action="store_true",default=True)
    parser.add_argument("--no-pbt-prefilter",dest="pbt_prefilter",action="store_false")
    parser.add_argument("--unbounded-induction",dest="unbounded_induction",action="store_true",default=True)
    parser.add_argument("--no-unbounded-induction",dest="unbounded_induction",action="store_false")
    parser.add_argument("--export-verus",dest="export_verus",action="store_true",default=True)
    parser.add_argument("--no-export-verus",dest="export_verus",action="store_false")
    parser.add_argument("--jobs",type=int,default=1)
    parser.add_argument("--proof-cache",dest="proof_cache",action="store_true",default=False)
    parser.add_argument("--no-proof-cache",dest="proof_cache",action="store_false")
    parser.add_argument("--proof-cache-dir",type=Path,default=None)
    parser.add_argument("--adaptive-timeout",dest="adaptive_timeout",action="store_true",default=True)
    parser.add_argument("--no-adaptive-timeout",dest="adaptive_timeout",action="store_false")
    parser.add_argument("--fuzz-harness",type=Path,default=None)
    parser.add_argument("--fuzz-corpus",type=Path,default=None)
    parser.add_argument("--fuzz-iters",type=int,default=4000)
    parser.add_argument("--memory-max-elements",type=int,choices=range(0,17),default=3)
    parser.add_argument("--loop-bound",type=int,choices=range(1,65),default=16)
    parser.add_argument("--cargo-manifest")
    parser.add_argument("--cargo-package")
    parser.add_argument("--cargo-profile", default="release")
    parser.add_argument("--cargo-feature", action="append", default=[])
    parser.add_argument("--no-default-features", action="store_true")
    parser.add_argument('--prepare-build',action='store_true')
    parser.add_argument('--no-auto-prepare',dest='auto_prepare',action='store_false')
    parser.add_argument('--fetch-dependencies',action='store_true')
    parser.add_argument('--prepare-timeout',type=int,default=120)
    parser.add_argument('--repair',action='store_true')
    parser.add_argument('--repair-max-functions',type=int,default=1)
    parser.add_argument('--repair-max-patches',type=int,default=6)
    parser.add_argument('--repair-rounds',type=int,choices=range(1,6),default=3)
    parser.add_argument('--repair-test-timeout',type=int,default=180)
    parser.add_argument("--candidate-pool", type=int, default=256)
    parser.add_argument("--coverage", type=Path)
    parser.add_argument("--provenance", type=Path)
    parser.add_argument("--c-flag", action="append", default=[])
    for name, default in [("k", 6), ("max-functions", 20), ("max-checks", 80), ("timeout", 30),
                          ("max-agent-calls", 12), ("rounds", 2), ("permutations", 6), ("api-timeout", 60)]:
        parser.add_argument("--" + name, type=int, default=default)
    parser.add_argument("--model", default="auto")
    parser.add_argument("--base-url", default="https://api.deepseek.com")
    parser.add_argument("--api-key-env", default="DEEPSEEK_API_KEY")
    args = parser.parse_args(argv)
    if bool(args.c_root) != bool(args.rust_root):
        parser.error("--c-root and --rust-root must be supplied together")
    if args.self_test and args.c_root:
        parser.error("Choose --self-test or source directories")
    if args.llm and not args.c_root:
        parser.error("Self-tests are offline; use --llm with source directories")
    env = environment()
    if args.check_env:
        print(json.dumps(env, indent=2))
        return 0 if env["ready"] else 2
    out = (args.out or Path("verifier-results-" + datetime.now().strftime("%Y%m%d-%H%M%S-") + uuid4().hex[:8])).expanduser().resolve()
    if args.c_root:
        args.c_root, args.rust_root = args.c_root.expanduser().resolve(), args.rust_root.expanduser().resolve()
        for root in (args.c_root, args.rust_root):
            if not root.is_dir():
                parser.error("Both source roots must be existing directories")
            if out == root or out.is_relative_to(root):
                parser.error("Output must be outside both source trees")
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        parser.error("Output directory must be new or empty; stale evidence is refused")
    out.mkdir(parents=True, exist_ok=True)
    report = {"version": VERSION, "started_at_utc": datetime.now(timezone.utc).isoformat(),
              "mode": "project" if args.c_root else "self-test", "environment": env,
              "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "whole_project_equivalence": "UNKNOWN"}
    started = time.monotonic()
    try:
        if not env["ready"]:
            report.update(run_status="SETUP_REQUIRED", reason=env["setup"])
            code = 2
        else:
            runtime = unpack(out)
            if args.c_root:
                result, code = project_run(args, runtime, out)
            else:
                result, code = self_test(runtime, out)
            report.update(result)
    except KeyboardInterrupt:
        report.update(run_status="INTERRUPTED", reason="Partial evidence is not accepted.")
        code = 130
    except Exception as exc:
        report.update(run_status="RUN_FAILED", reason=type(exc).__name__ + ": " + str(exc))
        code = 2
    report["seconds"] = round(time.monotonic() - started, 2)
    save_report(out, report)
    print(report["run_status"] + "\nResults: " + str(out / "results.txt"), flush=True)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
