# C-to-Rust Equivalence Verifier
## Technical and Evaluation Report

Version 0.7.0 | 26 October 2026

Done by Luqman Arshad

## Purpose and verification claim

The verifier automatically identifies candidate correspondences between original C functions and translated Rust functions, then checks explicit input, output and memory-state contracts. It accepts source trees independently of the transpiler that produced the Rust code. Transpiler metadata and manually supplied function pairs are not required.

The principal result is a scoped candidate proof: the selected compiled functions agree on the declared observations for every input in the recorded contract. Matching confidence alone is never proof. Candidate identity, caller satisfaction of the contract and repository equivalence remain separate obligations.

Test-coverage records can prioritize uncovered C regions. Verification coverage measures functions proved under explicit contracts and is reported separately from test coverage. A function proof does not automatically discharge an uncovered caller or certify a whole repository.

## Method

| Stage | Operation and evidence |
|---|---|
| Source inventory | Snapshot and hash both source trees. Extract C definitions using Clang and Rust definitions using a conservative source scanner. Report extraction limitations. |
| Candidate discovery | Retrieve and rank hypotheses using types, parameter multiplicity, return types, normalized operations/constants and bounded helper-call neighborhoods. Report retrieval caps and ambiguity. |
| Contract construction | Propose typed argument relations, bounded region relations or complete logical-field bijections. Reject unsupported or incomplete relations before compiler/solver checks. |
| Original-context compilation | Build fixed typed adapters around original functions. Compile Rust in its selected complete library crate. Preserve supported C per-unit settings and link selected translation units when configured. |
| Symbolic verification | Translate supported LLVM instructions into SMT constraints. Require operation/memory safety and termination throughout the declared domain, then compare return values and all declared final state. |
| Evidence validation | Replay saved SMT queries and compare formula results with native compiled execution. Accept differences only after native replay. Retain logs, contracts and hashes. |

Optional LLM assistance can propose correspondences, subject to validation. No live model provider was used in the reported evaluation. Source-level call graphs are retrieval hints, with unresolved calls and truncation retained.

## Supported function and state contracts

| Contract family | Supported scope |
|---|---|
| Scalar functions | Fixed-width integer/boolean returns, checked scalar argument relations, optional explicit integer input ranges and supported floating-point inputs. Floating-point return observations are unsupported. |
| Logical records | One borrowed C/Rust record argument, 1-8 flat signed/unsigned integer fields, scalar arguments, return values and every final logical field. Type names, field names, field order and ABI layouts may differ. |
| Typed memory regions | Up to four disjoint initialized integer regions, C pointers and Rust slices/references/raw pointers, scalar arguments, void-return updates, return equality and final-byte equality. |
| Internal stack memory | Bounded temporary allocations with path-local initializedness, liveness, alignment and bounds. Internal stack contents are excluded from caller-visible observations. |
| Control flow and arithmetic | Supported branches, integer switches, bounded loops, integer operations, overflow aggregates, selected bit intrinsics, constant vector stores and checked compiler flags/assumptions. Unsupported forms remain unresolved. |
| Repository build context | Complete selected Cargo library crate with modules, dependencies and features; supported compilation-database settings and separately compiled, linked C units. |

Record adapters construct the C and Rust objects independently through typed named fields. A complete field bijection preserves integer width and signedness. Source declarations and function bodies are rebound before verification. Padding/representation observations, incomplete field relations and escaping record addresses are refused.

## Exact proof domain and bounds

Integer elements and record fields may be signed or unsigned, with widths 8, 16, 32 or 64 bits. All supported field, element and scalar bit patterns are quantified within the declared contract; native validation samples do not supply the all-values proof.

Buffer regions are live, initialized, nonnull, 16-byte-aligned and pairwise disjoint. The default extent bound is three, checking lengths 0-3. Reference contracts denote one element. The selectable maximum extent is 16, with at most 256 Cartesian extent combinations. Caller validity, lifetime and aliasing assumptions must be established separately.

Local stack allocations are limited to 256 bytes each, with a 4096-byte modeled-memory budget. Constant vector stores are limited to 128 bytes and integer switches to 256 unique cases. Dynamic allocation and general aliasing are unsupported.

The default exploration bound permits 16 block repeats. Every declared input must satisfy executed-operation safety and terminate within the recorded bound. Reaching an exploration limit is not success. Explicit acyclic contracts retain their restriction. Unsafe or unsupported inputs are not silently removed from the declared domain; the result remains UNKNOWN.

## Results and interpretation

| Result | Meaning |
|---|---|
| PROVED_SCOPED | Safety/termination and observation equality were established for the recorded candidate contract, with required replay validation. |
| DIFFERENT | A solver-generated difference was confirmed by native replay. The candidate, argument/field relation and translation must be diagnosed before attributing a defect. |
| UNKNOWN | Build context, unsupported behavior, safety, termination, resource limits or evidence validity prevented the required conclusion. |

A successful process exit means the run completed. The integration hook retains can_accept_verified=False because candidate results do not certify an entire translation phase.

## Validation on the MacBook

Environment: macOS 27.0.1 arm64, Python 3.12.14, Apple Clang 21, Rust 1.98.1 and cvc5 1.3.1. The final standalone executable passed 184 regression tests with zero failures, errors or skips. All seven automation acceptance checks passed. Six fixture/mutation runs and 11 repository runs completed with source integrity established.

| Validation case | Recorded result |
|---|---|
| Memory and scalar fixture | 13/14 functions with scoped candidate proofs; allocation remains UNKNOWN. The defect variant yields 12 proofs, one function with replayed differences and one UNKNOWN. |
| Logical-record fixture | 3/3 functions proved with different C/Rust type and field names and field declaration order. Mutation, readonly observation and void reset are covered. The defect variant yields two proofs and one confirmed final-state difference. |
| Linked C fixture | Both intended entry/helper candidates proved across separate translation units with colliding private static names and a per-file macro. Two unrelated static functions have no matching Rust interface. A changed helper yields replayed differences for the helper and its caller. |
| Native/model agreement | Stack-array checks across 133 vectors, switches across all 256 byte values, six checked-overflow forms across 600 boundary cases, independent integer oracles and constant-vector byte-layout checks. |
| Negative cases | UNKNOWN retained for uninitialized reads, expired stack lifetimes, incomplete exploration, invalid bounds/alignment, unsafe arithmetic, malformed switches, poison/undef lanes, unsupported record features, stale/fabricated inventories and escaped addresses. |

Saved safety and equivalence queries are reparsed and replayed. Compiled native samples validate agreement with the symbolic model; SMT establishes the quantified claim within the recorded domain.

## Independent retrieval evaluation

A synthetic inventory contained 10,007 Rust definitions and six authored intended correspondences, including renamed helpers, differing arities and a deliberately buggy translation. All six intended candidates ranked first in this local run. Retrieval was capped at 32 candidates and 1,024 posting visits per query. Labels were used only for evaluation.

Index construction took approximately 0.92 seconds and the six queries approximately 0.010 seconds on the test machine. This is a bounded retrieval experiment, not a measurement of real-repository matching accuracy, semantic identity or proof scalability. Broader labelled repository data remains necessary.

## Repository verification coverage

Each of the 11 supplied projects used at most 10 selected C functions, 60 compiler/solver checks, an initial top-three candidate set, two search rounds, 30 seconds per check and a memory extent bound of two. Unproved and budget-excluded functions remain in the denominator. Extraction completeness is unestablished.

| Project | C definitions | Functions attempted | Checks | Functions proved |
|---|---:|---:|---:|---:|
| bzip2 | 43 | 1 | 6 | 1 |
| onetrueawk | 61 | 1 | 3 | 0 |
| xxhash | 88 | 9 | 60 | 1 |
| chtrie | 4 | 0 | 0 | 0 |
| csyncmers | 5 | 1 | 1 | 0 |
| kd3 | 26 | 0 | 0 | 0 |
| lib2bit | 22 | 0 | 0 | 0 |
| libvcd | 8 | 0 | 0 | 0 |
| quadtree | 29 | 0 | 0 | 0 |
| rect_pack_h | 12 | 0 | 0 | 0 |
| rubiksolver | 39 | 0 | 0 | 0 |
| Total | 337 | 12 | 70 | 2 |

The Rust inventory contains 1,398 functions. Retrieval considered 96 C functions; 12 reached compiler/solver verification after typed preflight. There were 460 preflight declines, retained as unresolved hypotheses. Two of the 337 extracted C definitions have scoped candidate proofs: 0.59%. The remaining 335 are unresolved. No logical-record or final-memory proof was established in this standard repository run.

| Candidate-attempt diagnosis | Count |
|---|---:|
| Scoped proof | 7 |
| Build or configuration failure | 53 |
| Unsupported feature or contract | 7 |
| Unclassified parser failure | 1 |
| Replayed candidate difference | 2 |

Counts refer to candidate attempts. Multiple proofs for one C function do not increase function coverage. Test coverage is not inferred from these results. The repository-level semantic-equivalence result remains UNKNOWN.

## Failure diagnosis

For onetrueawk pgetc candidates, C native linking reports unresolved project symbols. The standard run has a single-unit C scope without a complete compilation database. This is a build-context failure; no semantic conclusion is established.

In xxHash, XSUM_clockSpan reaches the system clock, whose behavior is outside the present return/memory contract. A XSUM_findMaxMem candidate reaches an unmodeled nonnull pointer-attribute spelling in a Rust lifetime intrinsic. Both remain UNKNOWN.

C XSUM_findMaxMem was also tried against Rust hash avalanche helpers. Native replay confirmed differences, but the memory-capacity routine and hash helpers are poor identity hypotheses. For input 895788891, C returned 939524096 while XXH3_avalanche returned 16783254334390915686 on the compiled host. This diagnoses a candidate mismatch; it does not establish a transpiler defect. The intended Rust memory-capacity function requires a supported allocation/state model.

Pointer-rich structures, nested records, field arrays and floating-point state prevent many structured-data functions from reaching a supported contract. Their preflight declines and budget exclusions are retained in the coverage evidence.

## Project integration and reproduction

Requirements: Python 3.11+ (3.12 tested), Clang, Rust/Cargo and cvc5 1.3.1. The memory backend requires a 64-bit little-endian host. Cargo builds offline, so populate its dependency cache before verification. Linux was not executed in this evaluation; linked C builds there require compatible llvm-link.

Create the environment and run the automatic checks:

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install cvc5==1.3.1
.venv/bin/python c2rust_verifier.py --self-test --out fresh-tests
```

After translation, provide the original C tree and complete Rust library crate:

```sh
.venv/bin/python c2rust_verifier.py --project my-project \
  --c-root /path/to/c --rust-root /path/to/rust-crate \
  --out fresh-results --memory-max-elements 3 \
  --loop-bound 16 --timeout 60
```

For recorded C settings, add --compile-commands /path/to/compile_commands.json. Auto mode links supported database units. --c-link-mode single or all selects another explicit build scope. Supported per-unit flags and private static symbol identities are retained. On macOS, merging uses libLTO from the selected Clang installation. Native replay and proof IR derive from the selected merged module.

Provide Cargo.toml, modules and local dependencies together. Select the manifest, package, profile and features using --cargo-manifest, --cargo-package, --cargo-profile and repeated --cargo-feature; --no-default-features is supported. Build instrumentation includes a module-local bridge, cdylib emission, one codegen unit and disabled vectorization for the restricted IR checker. The selected configuration is recorded.

Output must be fresh and outside both source trees. Inspect run_status, then verification/results.json, verification/verification-coverage.json, verification/function-coverage.csv and verification/diagnoses.json. Retain observation_contract, field/argument relations, source/build hashes, SMT queries, extent results and native replay evidence.

For source-package integration, call automatch.integration.post_translation_verify after the transpiler finishes. It accepts source roots, Cargo/build options, memory_max_elements, loop_bound, c_link_mode and record_contracts. The returned run status and saved candidate evidence must be inspected; whole-phase acceptance remains disabled.

## Limitations and trusted components

Nested records, field arrays/pointers, unions, bitfields, packed/aligned records, ownership transformations, heap allocation, general aliasing, globals, I/O and unsupported instructions remain unresolved. Caller satisfaction of inferred contracts is not proved. Arbitrary lengths and general loop invariants are unsupported.

Linked C proofs concern a closed selected set of translation units. Original executable startup, arbitrary external libraries, dynamic symbol interposition and all build-system configurations are outside the claim. Rust verification currently requires a selected library crate; binary-only crates remain unsupported.

Source compiler correctness and assumptions, fixed adapters, the restricted LLVM interpreter, cvc5 and the native ABI remain trusted. Independent proof certificates are not supplied. The evidence supports scoped function contracts; complete repository equivalence has not been established.

## References and artifact identity

The underlying mechanisms are documented in the official [LLVM Language Reference](https://llvm.org/docs/LangRef.html) and [LLVM LTO C Interface](https://llvm.org/doxygen/group__LLVMCLTO.html). These references do not certify this implementation.

Tested executable SHA256: ad12a873932c4bce30637383b7953dfcf4fc5bc3af1187ac9be3eebccc48aa0e
