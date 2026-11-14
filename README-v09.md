# C-to-Rust Verifier 0.9

A repository-aware verification prototype. It discovers candidate C/Rust correspondences independently, compiles supported entries in their project context, and checks explicit input/output and memory contracts. No function mapping or API key is required for the offline workflow.

**A scoped candidate proof is not proof of the intended correspondence or of repository equivalence.** Unsupported behavior, insufficient contracts, failed builds and resource limits remain UNKNOWN. Exit zero means the run completed, not that the translation is correct.

## Install and run

Requirements: Python 3.11+ (3.12 tested), Clang, Rust/Cargo, and cvc5 1.3.1. On macOS install the Xcode command-line tools and a Rust toolchain. On Ubuntu install Clang/LLVM, a Rust toolchain, and Python venv support. Make/Bison or CMake may be needed by the input project. The verifier does not install system tools automatically.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install cvc5==1.3.1
.venv/bin/python c2rust_verifier.py --check-env
.venv/bin/python c2rust_verifier.py --self-test --out fresh-selftest
.venv/bin/python c2rust_verifier.py \
  --project my-project --c-root /path/original-c \
  --rust-root /path/translated-rust --out /path/fresh-evidence \
  --timeout 60 --max-functions 100 --max-checks 120
```

Use a new output directory outside both source trees. The Rust root must include the complete Cargo project and local path dependencies. Add `--cargo-manifest path/to/Cargo.toml`, `--cargo-package`, repeatable `--cargo-feature`, `--no-default-features`, or `--cargo-profile` when needed. The selected configuration is recorded. Verification builds run offline; `--fetch-dependencies` first fetches declared Cargo dependencies. Build scripts from the input project execute as part of its normal build.

`--prepare-build` runs recognized Make/CMake rules on a copy and captures compiler flags and generated headers. Alternatively supply `--compile-commands /path/compile_commands.json` and explicit flags such as `--c-flag=-DRECT_PACK_H_IMPL`. A cached index resolves uniquely defined C external symbols and globals; missing or ambiguous providers remain errors. CMake/Make recovery is bounded and does not manufacture missing declarations.

## Scope

| Feature | Current scope |
| --- | --- |
| Scalars | Supported integer/Boolean operations; explicit ranges; checked definedness and bounded termination in the modeled compiled IR. |
| Pointers and arrays | Initialized, bounded, disjoint regions; selected raw-pointer, slice and mutable-reference interfaces; final bytes and canaries observed. No arbitrary aliasing. |
| Records | Selected flat mutable records; named nested return records and fixed arrays, at most eight integer/Boolean leaves and depth three. |
| Enums and outcomes | Fieldless finite enums; byte-to-Unicode U+0000..U+00FF relations; selected scalar Result/Option payload and outcome tags. |
| Globals | Bounded immutable integer/byte tables. Mutable global state remains unsupported. |
| Whole crates | Selected library target with modules, declared dependencies, features and profile. Safe bridges preserve supported `forbid(unsafe_code)` crates. Binary-only safe bridge, workspace patch/replace, general receiver state and some module configurations remain unresolved. |
| Not established | General heap allocation/free, overlapping aliasing, unions, data-carrying enums, arbitrary I/O/callbacks, volatile/atomics, concurrency, caller contracts and repository equivalence. |

Bounded buffer proofs apply only to recorded lengths. Finite enum proofs apply to the recorded variant domain. A narrowed success precondition requires justification by callers before broader claims are possible. Compilers, adapters, the restricted LLVM interpreter and solver are trusted; this is not a complete source-language undefined-behavior checker.

## Automation and repair

See INTEGRATION-v09.md for the post-translation hook and structured feedback. `--coverage` accepts JSON records with `file`, `start_line`, `end_line`, and `count`; zero-count spans are prioritized. It does not convert verification coverage into test coverage.

`--repair` enables bounded literal/operator edits on copies of Rust source. Acceptance requires a natively replayed difference, the same observation contract, a fresh scoped proof, frozen C-oracle tests, complete passing original Cargo tests, unchanged proof source hashes and preservation of previous proofs in a pipeline rerun. Candidate identity remains a hypothesis. No accepted patch is written to the original project. Inspect `verification/repair-summary.json` and its retained patch before incorporating it.

An optional `--llm` uses the configured provider to propose inventory IDs and argument relations. Source snippets are sent only when that switch is supplied. Read the command help for provider settings; keep the API key in the environment. All published v0.9 corpus results used offline matching.

## Evidence and interpretation

The standalone distribution embeds readable Python source and extracts it into each run's `_runtime/`. Keep `results.json`, `verification/verification-coverage.json`, `verification/transpiler-feedback.json`, source snapshots, per-check contracts, source SHA-256 manifests, compiler commands, LLVM IR, SMT queries and replay logs. The source inventory records file, start/end line and column, and source hashes before IR lowering; no guess from low-level IR is needed to locate the proposed source entry. Optimizer-inlined instructions are not all given a separate precise source map.

The final evaluation uses 11 supplied repositories: 337 extracted C functions on macOS and 355 on Linux. Each platform passed all 255 regression tests. Each denominator is an extraction inventory, not a guarantee that all repository definitions/configurations were discovered. The report contains platform-specific results. Matching labels are a provisional development subset, not independently adjudicated held-out ground truth. Rust test-case counts are not assertion counts. No real-repository translation-quality improvement or accepted repair has yet been established.

## Reproduce from readable source

From the source directory, using the same Python environment:

```sh
python -m unittest discover -s tests -v
python scripts/check_repair_control_v09.py --out /path/fresh-repair-control
python scripts/evaluate_v09.py --dataset-root /path/samples \
  --out /path/fresh-evaluation --jobs 2 --timeout 60
python scripts/evaluate_matching_v09.py --help
python scripts/build_distribution.py --out /path/c2rust_verifier.py
```

The dataset root contains `chorus-c2rust-samples` and `rust-ortho_samples`, each containing project directories with `c/` and `rust/`. The synthetic repair control deliberately contains a bug; its acceptance validates the workflow and does not count as a natural repository defect. GitHub Actions in the private repository supports a full 11-project run via workflow dispatch; branch pushes run regression and repair controls. Raw corpus evidence retains the exact runtime used; later diagnosis refinements are stored separately without rewriting proofs.
