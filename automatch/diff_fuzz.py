"""Repository-level differential fuzzing engine (C oracle vs Rust translation).

Compiles the original C repository with ASan/UBSan + SanitizerCoverage (and a
separate llvm-cov instrumented build for exact line/branch coverage), links it
against a C-ABI `staticlib` wrapper of the translated Rust Cargo crate (with
`std::panic::catch_unwind` isolating Rust panics cleanly), generates a fixed,
deduplicated held-out fuzz corpus, and evaluates behavioral equivalence +
memory safety.

SOUNDNESS RULE:
  Passing 100% of differential fuzz tests NEVER constitutes a formal proof of
  equivalence. Verdict is explicitly tagged `DIFFERENTIAL_FUZZ_PASS_UNPROVED`
  with `formally_proved: False`, strictly distinct from `PROVED_SCOPED`.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess
import time

from .fuzz_corpus import (
    deduplicate_and_freeze_corpus,
    measure_c_coverage,
    verify_frozen_corpus,
)

SANCOV_DRIVER = Path(__file__).resolve().parent / "vendor" / "sancov_fuzzer.c"


def _build_rust_bridge_staticlib(
    rust_root: Path,
    bridge_rs: Path,
    crate_name: str,
    build_dir: Path,
    shared_target_dir: Path | None = None,
    timeout_s: float = 180.0,
) -> Path:
    """Compile a thin wrapper Cargo crate producing a staticlib exposing `diff_rust_candidate`."""
    wrapper_dir = build_dir / "rust_bridge_crate"
    src_dir = wrapper_dir / "src"
    if wrapper_dir.exists():
        shutil.rmtree(wrapper_dir)
    src_dir.mkdir(parents=True, exist_ok=True)

    # Read target crate package name from its Cargo.toml if needed
    cargo_toml = (
        '[package]\n'
        'name = "automatch_diff_bridge"\n'
        'version = "0.1.0"\n'
        'edition = "2021"\n\n'
        '[lib]\n'
        'name = "automatch_diff_bridge"\n'
        'crate-type = ["staticlib"]\n\n'
        '[dependencies]\n'
        f'{crate_name} = {{ path = {json.dumps(str(rust_root.resolve()))} }}\n\n'
        '[profile.release]\n'
        'opt-level = 2\n'
        'panic = "unwind"\n'
    )
    (wrapper_dir / "Cargo.toml").write_text(cargo_toml, encoding="utf-8")
    lock_src = rust_root / "Cargo.lock"
    if lock_src.is_file():
        shutil.copy2(lock_src, wrapper_dir / "Cargo.lock")
    shutil.copy2(bridge_rs, src_dir / "lib.rs")

    tgt_dir = shared_target_dir or (build_dir / "cargo-target")
    tgt_dir.mkdir(parents=True, exist_ok=True)
    cmd = [
        "cargo",
        "build",
        "--release",
        "--offline",
        "--manifest-path",
        str(wrapper_dir / "Cargo.toml"),
        "--target-dir",
        str(tgt_dir),
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
    (build_dir / "rust-bridge-build.log").write_text(proc.stdout + "\n" + proc.stderr, encoding="utf-8")
    if proc.returncode != 0:
        raise RuntimeError(f"Rust differential bridge build failed (rc={proc.returncode}): {proc.stderr[-800:]}")

    lib_path = tgt_dir / "release" / "libautomatch_diff_bridge.a"
    if not lib_path.is_file():
        raise RuntimeError(f"expected staticlib missing: {lib_path}")
    return lib_path


def _compile_c_runner(
    c_sources: list[Path],
    c_harness: Path,
    c_includes: list[Path],
    c_flags: list[str],
    out_bin: Path,
    mode: str,
    rust_staticlib: Path | None = None,
    log_path: Path | None = None,
) -> Path:
    """Compile a fuzz/cov/diff executable using Apple/LLVM Clang."""
    cmd = ["clang", "-O2", "-g"]
    if mode == "sancov_gen":
        # Corpus generation runs C oracle only (stub Rust symbol so no Rust dep needed during corpus generation!)
        cmd += ["-fsanitize-coverage=trace-pc-guard", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-DDIFF_C_ONLY_STUB=1"]
    elif mode == "llvm_cov":
        cmd += ["-O1", "-fprofile-instr-generate", "-fcoverage-mapping", "-DDIFF_C_ONLY_STUB=1"]
    elif mode == "diff_eval":
        # Differential evaluation runs C oracle with UBSan + Rust staticlib cleanly
        # Note: ASan on C + Rust staticlib works cleanly on macOS when clang links ASan runtime!
        cmd += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
    else:
        raise ValueError(f"unknown compile mode: {mode}")

    for inc in c_includes:
        cmd.extend(["-I", str(inc)])
    cmd.extend(c_flags)
    cmd.append(str(SANCOV_DRIVER))
    cmd.append(str(c_harness))
    for src in c_sources:
        cmd.append(str(src))

    if rust_staticlib is not None:
        cmd.append(str(rust_staticlib))
        # Standard system libraries needed by Rust std on macOS/Linux
        if os.uname().sysname == "Darwin":
            cmd.extend(["-lpthread", "-ldl", "-lm", "-liconv"])
        else:
            cmd.extend(["-lpthread", "-ldl", "-lm"])
    else:
        cmd.append("-lm")

    cmd.extend(["-o", str(out_bin)])
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    if log_path is not None:
        log_path.write_text("CMD: " + " ".join(cmd) + "\n\n" + proc.stdout + "\n" + proc.stderr, encoding="utf-8")
    if proc.returncode != 0:
        raise RuntimeError(f"clang ({mode}) build failed (rc={proc.returncode}): {proc.stderr[-800:]}")
    return out_bin


def generate_heldout_corpus(
    harness_spec: dict,
    c_root: Path,
    harness_dir: Path,
    out_dir: Path,
    iters: int = 8000,
    max_len: int = 4096,
    max_corpus: int = 1200,
    rng_seed: int = 0xC257F02215,
) -> dict:
    """Generate, deduplicate, freeze, and measure llvm-cov line/branch coverage of a held-out C-oracle corpus."""
    t0 = time.monotonic()
    out_dir = Path(out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    build_dir = out_dir / "build"
    build_dir.mkdir(exist_ok=True)

    c_root = Path(c_root).resolve()
    c_sources = [c_root / rel for rel in harness_spec["c_sources"]]
    c_includes = [c_root / rel for rel in harness_spec.get("c_includes", ["."])] + [Path(harness_dir)]
    c_flags = list(harness_spec.get("c_flags", []))
    c_harness = Path(harness_dir) / harness_spec["c_harness"]
    seed_dir = (Path(harness_dir) / harness_spec["seed_dir"]) if harness_spec.get("seed_dir") else None

    # 1. Build SanitizerCoverage C-oracle corpus generator
    gen_bin = _compile_c_runner(
        c_sources, c_harness, c_includes, c_flags,
        build_dir / "sancov_gen", mode="sancov_gen",
        log_path=build_dir / "sancov_gen.log",
    )

    # 2. Run coverage-guided mutational fuzzing on C oracle
    raw_dir = out_dir / "raw_corpus"
    if raw_dir.exists():
        shutil.rmtree(raw_dir)
    raw_dir.mkdir()
    gen_stats_path = out_dir / "gen_stats.json"
    cmd = [
        str(gen_bin),
        "--generate-corpus", str(raw_dir),
        "--out", str(gen_stats_path),
        "--iters", str(iters),
        "--max-len", str(max_len),
        "--max-corpus", str(max_corpus),
        "--rng-seed", str(rng_seed),
    ]
    if seed_dir and seed_dir.is_dir():
        cmd.extend(["--seed-dir", str(seed_dir)])

    env = dict(os.environ)
    env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=0:handle_segv=0:handle_sigbus=0:handle_sigfpe=0"
    proc = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=180)
    (out_dir / "gen_run.log").write_text(proc.stdout + "\n" + proc.stderr, encoding="utf-8")
    if proc.returncode != 0 or not gen_stats_path.is_file():
        raise RuntimeError(f"corpus generation failed (rc={proc.returncode}): {proc.stderr[-600:]}")
    gen_stats = json.loads(gen_stats_path.read_text(encoding="utf-8"))

    # 3. Deduplicate by SHA-256 and freeze held-out corpus
    frozen_dir = out_dir / "heldout_corpus"
    manifest = deduplicate_and_freeze_corpus(
        raw_dir,
        frozen_dir,
        metadata={
            "repo": harness_spec["name"],
            "iters": iters,
            "max_len": max_len,
            "rng_seed": rng_seed,
            "gen_stats": gen_stats,
        },
    )

    # 4. Measure exact llvm-cov line & branch coverage strictly on target repo C files
    cov_bin = _compile_c_runner(
        c_sources, c_harness, c_includes, c_flags,
        build_dir / "cov_runner", mode="llvm_cov",
        log_path=build_dir / "cov_runner.log",
    )
    coverage = measure_c_coverage(
        cov_bin,
        frozen_dir,
        out_dir / "cov_work",
        target_source_roots=[c_root],
        target_files=harness_spec.get("coverage_files"),
    )

    report = {
        "schema_version": 1,
        "repo": harness_spec["name"],
        "frozen_corpus_dir": str(frozen_dir),
        "manifest_path": str(out_dir / "heldout_corpus-manifest.json"),
        "corpus_sha256": manifest["corpus_sha256"],
        "deduplicated_tests": manifest["deduplicated_count"],
        "duplicates_removed": manifest["duplicates_removed"],
        "gen_stats": gen_stats,
        "coverage": coverage,
        "seconds": round(time.monotonic() - t0, 3),
    }
    (out_dir / "corpus-generation-report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    return report


def evaluate_differential_fuzz(
    harness_spec: dict,
    c_root: Path,
    rust_root: Path,
    harness_dir: Path,
    frozen_corpus_dir: Path,
    out_dir: Path,
    shared_target_dir: Path | None = None,
    coverage_info: dict | None = None,
    timeout_s: float = 180.0,
) -> dict:
    """Evaluate a Rust repository against the original C oracle on a fixed, frozen held-out fuzz corpus."""
    t0 = time.monotonic()
    out_dir = Path(out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    build_dir = out_dir / "build"
    build_dir.mkdir(exist_ok=True)
    mismatch_dir = out_dir / "mismatches"
    mismatch_dir.mkdir(exist_ok=True)

    c_root = Path(c_root).resolve()
    rust_root = Path(rust_root).resolve()
    frozen_corpus_dir = Path(frozen_corpus_dir).resolve()

    integrity = verify_frozen_corpus(frozen_corpus_dir)
    if not integrity["verified"]:
        raise RuntimeError(f"frozen held-out corpus integrity check failed: {integrity['mismatches']}")

    c_sources = [c_root / rel for rel in harness_spec["c_sources"]]
    c_includes = [c_root / rel for rel in harness_spec.get("c_includes", ["."])] + [Path(harness_dir)]
    c_flags = list(harness_spec.get("c_flags", []))
    c_harness = Path(harness_dir) / harness_spec["c_harness"]
    rust_bridge = Path(harness_dir) / harness_spec["rust_bridge"]
    crate_name = harness_spec["rust_crate_name"]

    t_build0 = time.monotonic()
    staticlib = _build_rust_bridge_staticlib(
        rust_root, rust_bridge, crate_name, build_dir,
        shared_target_dir=shared_target_dir, timeout_s=timeout_s,
    )
    diff_bin = _compile_c_runner(
        c_sources, c_harness, c_includes, c_flags,
        build_dir / "diff_runner", mode="diff_eval",
        rust_staticlib=staticlib,
        log_path=build_dir / "diff_runner.log",
    )
    build_seconds = round(time.monotonic() - t_build0, 3)

    eval_json = out_dir / "diff_eval_raw.json"
    env = dict(os.environ)
    env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=0:handle_segv=0:handle_sigbus=0:handle_sigfpe=0"
    proc = subprocess.run(
        [
            str(diff_bin),
            "--eval-corpus", str(frozen_corpus_dir),
            "--out", str(eval_json),
            "--mismatch-dir", str(mismatch_dir),
        ],
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    (out_dir / "diff_eval.log").write_text(proc.stdout + "\n" + proc.stderr, encoding="utf-8")
    if proc.returncode != 0 or not eval_json.is_file():
        return {
            "schema_version": 1,
            "repo": harness_spec["name"],
            "status": "DIFFERENTIAL_FUZZ_ERROR",
            "formally_proved": False,
            "formal_equivalence_claimed": False,
            "error": f"diff_runner exited rc={proc.returncode}: {(proc.stderr or proc.stdout)[-800:]}",
            "build_seconds": build_seconds,
            "total_seconds": round(time.monotonic() - t0, 3),
        }

    raw = json.loads(eval_json.read_text(encoding="utf-8"))
    mismatches = int(raw["semantic_mismatches"])
    mem_viols = int(raw["rust_memory_or_panic_violations"])
    valid = int(raw["valid_c_oracle_tests"])
    passed = int(raw["passed_tests"])

    if mem_viols > 0:
        status = "DIFFERENTIAL_FUZZ_MEMORY_VIOLATION"
    elif mismatches > 0:
        status = "DIFFERENTIAL_FUZZ_MISMATCH"
    elif valid > 0 and passed == valid:
        status = "DIFFERENTIAL_FUZZ_PASS_UNPROVED"
    else:
        status = "DIFFERENTIAL_FUZZ_ERROR"

    result = {
        "schema_version": 1,
        "repo": harness_spec["name"],
        "status": status,
        "formally_proved": False,
        "formal_equivalence_claimed": False,
        "soundness_disclaimer": (
            "Differential fuzzing establishes empirical behavioral parity over the frozen held-out corpus only; "
            "passing 100% of fuzz tests is NOT a formal proof of equivalence."
        ),
        "corpus_integrity": integrity,
        "coverage": coverage_info,
        "valid_tests": valid,
        "passed_tests": passed,
        "pass_rate_pct": round(float(raw["pass_rate_pct"]), 2),
        "semantic_mismatches": mismatches,
        "rust_memory_or_panic_violations": mem_viols,
        "c_oracle_ub_skips": int(raw["c_oracle_ub_skips"]),
        "edges_covered": int(raw["edges_covered"]),
        "total_guards": int(raw["total_guards"]),
        "eval_seconds": round(float(raw["seconds"]), 4),
        "tests_per_sec": round(float(raw["tests_per_sec"]), 1),
        "build_seconds": build_seconds,
        "total_seconds": round(time.monotonic() - t0, 3),
        "failures": raw.get("failures", []),
        "mismatch_dir": str(mismatch_dir),
    }
    (out_dir / "differential-fuzz-result.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    return result
