# C2Rust Verifier

Version 0.7.0

**Done by Luqman Arshad**

Automated correspondence discovery and scoped equivalence checking for original C source trees and translated Rust library crates. Matching is independent of the transpiler; all proposed matches remain hypotheses. The verifier checks supported input, return-value and observable-memory contracts and retains UNKNOWN when the required conclusion cannot be established.

See the [technical and evaluation report (PDF)](docs/Verifier-Report.pdf), [report source](docs/Verifier-Report.md) and [recorded validation evidence](evidence/README.md).

## Setup

Tested environment: macOS arm64, Python 3.12, Apple Clang 21, Rust/Cargo 1.98.1 and cvc5 1.3.1. Use Python 3.11+ and a 64-bit little-endian host. Linux was not executed for this release; linked C builds there require a compiler-compatible llvm-link.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install cvc5==1.3.1
.venv/bin/python c2rust_verifier.py --self-test --out fresh-tests
```

The Python file embeds implementation, tests and examples. Use a fresh output folder outside both source trees. Cargo builds offline; populate its dependency cache first.

## Automatic verification after any transpiler

```sh
.venv/bin/python c2rust_verifier.py --project my-project \
  --c-root /path/to/original-c --rust-root /path/to/complete-rust-crate \
  --out fresh-results --memory-max-elements 3 --loop-bound 16 \
  --max-functions 100 --max-checks 500 --timeout 60
```

Provide Cargo.toml, modules and local dependencies together. Select the manifest, package, profile and features through --cargo-manifest, --cargo-package, --cargo-profile and repeated --cargo-feature. --no-default-features is supported. Binary-only crates remain unresolved. The copied build has a module-local bridge, cdylib emission, one codegen unit and vectorization disabled for the restricted IR checker; these instrumentation choices are recorded.

Matching uses no supplied function pairs. Candidate retrieval includes parameter multiplicity, return types, normalized constants/operations and cached call-neighborhood summaries. Candidate/posting/depth caps are reported. These are source analysis hints; compiler validation and equivalence checks remain separate. A proof cannot establish that the selected candidate is the intended translation.

## Logical record state

One C struct pointer can be related to one Rust reference to a separately declared record, plus scalar arguments. One to eight named integer fields are supported: signed/unsigned 8/16/32/64-bit types. Field names, order and ABI layout may differ. Width/signedness-preserving field bijections are proposed automatically and checked; all field and scalar bit patterns are quantified. The adapter constructs each original record through typed named fields and compares the return and every final logical field.

The source declarations and bodies are rebound before verification. Partial field maps, representation/padding observations and escaping record addresses are refused. Nested records, field arrays, field pointers, unions, bitfields, packed/aligned layouts and broader ownership transformations remain UNKNOWN. Caller validity of the borrowed record remains an external obligation. --no-records disables this inference.

```sh
.venv/bin/python c2rust_verifier.py --project records \
  --c-root examples/record-context/c \
  --rust-root examples/record-context/rust --timeout 60 --out fresh-records
```

Repeat with --cargo-feature changed and a different output directory to replay the final-state defect.

## Typed memory and local stack

Up to four disjoint initialized nonnull regions can be related across C integer pointers and Rust slices, references or raw pointers. The base alignment is 16 bytes. Final bytes and return values are observed. Integer elements are 8/16/32/64 bits; additional scalars and void-return updates are supported.

The default maximum extent is 3, checking 0..3 elements separately. References denote one element. The maximum configurable extent is 16, with at most 256 Cartesian extent combinations. All element/scalar values are quantified within each recorded extent. This is not arbitrary-length verification or proof that callers satisfy the contract.

The IR backend also models internal stack allocations up to 256 bytes each and a 4096-byte modeled-memory budget, with path-local initializedness, liveness, alignment and bounds. Local stack contents are excluded from external observations. Dynamic/heap allocation and pointer escape remain unsupported. Integer switch cases, checked-overflow aggregates, constant vector stores and checked truncation flags are supported. Dynamic vectors and unsupported IR stay UNKNOWN.

--loop-bound defaults to 16 block repeats. Every declared input must terminate within the selected bound; truncating an unexplored path is never success. Default scalar contracts now record this bounded execution policy. Explicit legacy contracts declaring an acyclic body retain that restriction. Arithmetic/assumption safety is required for every declared input, conservatively rejecting even some harmless deferred poison.

## C build context and separate source files

```sh
.venv/bin/python c2rust_verifier.py --project linked \
  --c-root examples/linked-context/c \
  --rust-root examples/linked-context/rust \
  --compile-commands examples/linked-context/c/compile_commands.json \
  --timeout 60 --out fresh-linked
```

Supported compilation-database flags are retained per translation unit. Under --c-link-mode auto, supplying a compilation database selects a linked build of its supported C units. Files are compiled separately and their LLVM modules linked; static names in different files retain separate identities. On macOS the merge uses libLTO from the selected Clang installation. The native artifact and proof IR derive from the selected merged module. Reachable unresolved externals and conflicting/missing configurations remain UNKNOWN.

--c-link-mode single selects the included original source only. --c-link-mode all without a database selects non-test C source files under the root with the supplied global flags; that selected configuration must be reviewed as build context. Add --c-flag=VALUE for global flags. This is a closed selected-unit build; original executable startup, dynamic symbol interposition, arbitrary external libraries and every original build system are not verified.

## Explicit scalar domains

--contract accepts the documented scalar integer-range JSON schema (schema_version 2, inputs.policy integer_ranges, ranges with C arg_index/min/max; observations [return], memory.policy no_observable_access, termination acyclic_compiled_body). Invalid ranges are rejected. Unlisted scalars retain their complete domains. Supplied contracts disable automatic memory/record inference. The source includes the legacy and bounded scalar schemas in automatch/contracts.py.

Example range-contract.json:

```json
{"schema_version":2,"inputs":{"policy":"integer_ranges","ranges":[{"arg_index":0,"min":-100,"max":100}]},"observations":["return"],"memory":{"policy":"no_observable_access"},"termination":"acyclic_compiled_body"}
```

## Integration and evidence

Run the standalone command after translation, check run_status, then inspect verification/results.json, verification/verification-coverage.json, verification/function-coverage.csv and verification/diagnoses.json. Exit zero means execution completed. Keep observation_contract, source/build hashes, extent/field relations, safety/equivalence SMT queries and native replay evidence.

The source API automatch.integration.post_translation_verify accepts complete roots, build/Cargo options, memory_max_elements, loop_bound, c_link_mode and record_contracts. Its can_accept_verified remains False because candidate proofs do not certify an entire translation phase.

Type-incompatible relations are retained as preflight rejections and no longer consume compiler/solver checks. Functions without a proof remain in the inventory denominator. Logical-record proofs, final-memory proofs, restricted scalars and other families are reported separately. Test coverage is not inferred from verification coverage. Candidate differences may reflect a wrong match, field/argument relation or translation defect; diagnose them before attribution.

## Reproduce release evaluation

```sh
PYTHONPATH=. .venv/bin/python scripts/evaluate_v07.py \
  --verifier c2rust_verifier.py --out fresh-evaluation \
  --dataset-root /path/to/dataset-parent
```

The optional dataset parent contains chorus-c2rust-samples and rust-ortho_samples. Omit --dataset-root for the included fixtures and mutations. No labels are passed into the verifier. Optional --llm assistance still treats proposals as hypotheses; no live provider trial was performed in this release.

See [docs/Verifier-Report.pdf](docs/Verifier-Report.pdf) for measured results and limits. Source compiler correctness, fixed adapters, the restricted interpreter, cvc5 and the native ABI remain trusted components.

## Recorded results

The supplied MacBook evaluation passed **184/184 regression tests**, without failures, errors or skips, and all seven automation checks. The memory/scalar fixture produced 13/14 scoped candidate proofs and the logical-record fixture 3/3; deliberate mutations produced replayed differences. In the budgeted 11-project evaluation, **2/337 extracted C definitions (0.59%)** had scoped candidate proofs and 335 remained unresolved. Inventory completeness is unestablished. These results do not establish repository equivalence. See [RELEASE_METRICS.json](RELEASE_METRICS.json) and the report for contracts, budgets and diagnoses.

## Repository layout and source development

| Path | Contents |
|---|---|
| `c2rust_verifier.py` | Self-contained verifier with embedded implementation, tests and examples |
| `automatch/` | Matching, contracts, C/Cargo build adapters, restricted IR/SMT workers, diagnoses and integration API |
| `tests/` | Regression tests including negative cases and native/model agreement |
| `examples/` | C/Rust fixture crates, selected build settings and mutation features |
| `scripts/` | Evaluation and focused buffer trial commands |
| `tools/build_standalone.py` | Deterministic standalone builder and source/bundle consistency check |
| `distribution_cli.py`, `selftest_*.py` | Readable standalone launcher template and self-test helpers |
| `docs/` | Standalone PDF report and its Markdown source |
| `evidence/` | Recorded MacBook results, coverage, diagnoses and selected logical proof artifacts |
| `MANIFEST.json` | SHA256 checksums of the submitted repository files |

Install the source package and run its tests:

```sh
.venv/bin/python -m pip install -e '.[solver]'
.venv/bin/python -m unittest discover -s tests -v
.venv/bin/python tools/build_standalone.py --check
```

Rebuild the standalone distribution after changing source:

```sh
.venv/bin/python tools/build_standalone.py --out /path/to/c2rust_verifier.py
```

The reports and saved evidence describe the tested executable identified in `RELEASE_METRICS.json`; they are not automatically revalidated by rebuilding. For reproducible checks, record toolchain versions, build configuration and the new executable hash, then rerun the self-test and evaluations.

For local source inspection and source-package integration, see [docs/Architecture.md](docs/Architecture.md). The external repository datasets and third-party research PDFs are not bundled; provide the dataset directory to reproduce the corpus trial. Generated binaries, caches, credentials and historical scratch runs are excluded.
