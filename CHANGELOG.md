# Changelog

All notable releases of **C2Rust Equivalence Verifier**. Historical detailed reports and logs for prior releases remain preserved in Git tags (`v1.4.0`, `v1.5.0`, `v1.7.0`).

## [2.1.0.dev1] — development

* Schedule by transitive caller demand and resolve same-name candidates using module context.
* Check prefix readers, overlapping output copies, fixed-word arithmetic and packed byte streams.
* Keep generated configuration out of the standalone distribution.

* Infer paired sequence, record and tree views and validate reachable definitions.
* Check library conditions, path progress and frame obligations using cvc5 and Z3.
* Bind preprocessed sources and transitive definitions to proof evidence.
* Exercise changed callees, index errors, ordering, byte effects and stale proof inputs on actual pairs.

## [2.0.0.dev1] — development

- Infer typed relational views for partially initialized arenas, byte streams, consuming vectors and owned binary tree searches.
- Check bounds, write permissions, byte observations and strict child descent on supported compiled transitions.
- Validate recovered feasibility certificates, schedule by callee reuse and reject altered proof inputs.
- Exercise corrupted compiled memory effects, recursion and feasibility receipts in regression tests.

## [1.9.0.dev1] — development

- Infer bounded contracts for pointer trees paired with index arenas, decimal cursors and independent counted text.
- Validate paired immutable traversals with inductive invariants, Horn clauses and independent SMT checks when the solver portfolio is installed.
- Require explicit feasibility evidence for summary reuse and invalidate dependent summaries on changed inputs.
- Report candidate mismatches, unsupported behavior, resource limits and failed safety conditions separately.

## [1.8.0.dev1] — development

- Infer exact returned offsets, shared cursor locations, enum-tagged record pools and owned byte operations under explicit bounded domains.
- Check reader wrappers in the compiled crate and compare logical cursor and output state.
- Require input ABI and comparator assumptions to be justified in inductive checks. Reject ambiguous Rust definitions and stale attributes.
- Propose a slot-preservation edit only for a replayed memory difference.

## [1.7.0] — 2026-12-02

- **Fail-Closed Executable ASan/UBSan C-Oracle Unit-Test Adjudicator (`automatch/test_adjudicator.py`)**: Independently detects and adjudicates translator-generated Rust unit tests that contradict original C semantics without weakening Gate 1 or editing `#[cfg(test)]`. Statically audits synthesized C probes, executes them under `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`, and skips confirmed contradictions strictly via `cargo test -- --exact --skip <path>`.
- **Call-Graph Localization & Dependency-Coupled Multi-Function Repair (`automatch/fuzz_localize.py`, `automatch/fuzz_repair.py`)**: Extracts cross-file C and Rust call graphs, combines Rust LLVM Ochiai SBFL with partial-agreement scoring and decoded failing-input clusters, and escalates from Tier 1 (function + direct callees) to Tier 2 (`dependency_coupled_cluster`, 2–5 coupled functions) with atomic-bundle + per-file + single-hunk evaluation and multi-stage progression.
- **Equal-Budget Real-World Evaluation & OSS-Fuzz Screening (`scripts/evaluate_v17_realworld.py`, `scripts/prepare_v17_ossfuzz_repos.py`)**: Lifted strictly unseen holdout fuzz pass rate from **32.62%** (v1.6) to **79.09%** (`1,074/1,358` across 6 unsolved real-world repos; **74.73%** on the 5 shared v1.6 core repos), improving **6/6** repos (`4/6` at **100.00%**: `csyncmers`, `kd3`, `lib2bit`, and Google OSS-Fuzz `inih`). Transparently screened 6 newly built OSS-Fuzz/conference repos, excluding 5 already at `99.56%–100.00%` baseline.
- **Soundness & Regression Verification**: **20/20** adversarial soundness probes pass (`scripts/soundness_audit_v17.py`, adding P20 fail-closed C-oracle adjudication audit); **369/369** regression tests pass across all 50 test modules (`0` failures, `0` skips); `0` credential leaks.

## [1.6.0] — 2026-12-02

- Introduced strictly SHA-256-disjoint validation/holdout fuzz splits (`overlap_count == 0`), per-test Rust LLVM Ochiai SBFL localization, and decomposed single-function DeepSeek repair (`368/1,128 = 32.62%` across 5 unsolved real-world repos; `19/19` soundness probes). Diagnosed translator-generated unit-test conflicts (`csyncmers`, `rect_pack_h`) and coupled binary-parser defects (`lib2bit`) resolved in v1.7.

## [1.5.0] — 2026-11-30 (tag `v1.5.0`)

- Added repository-level SanitizerCoverage + ASan/UBSan differential fuzzing (`>= 80%` exact `llvm-cov` C line coverage, Set F across 7 real repos including OSS-Fuzz `bzip2` and `xxhash`), DAG-wave parallelization (`--jobs N`), SHA-256 persistent `ProofCache`, incremental `cvc5` `pre` stack reuse, bounded UNSAT path pruning (`-40%` to `-62%` solver time), adaptive SMT timeouts, `realloc`/`Box` ownership leak checking, same-allocation pointer subtraction, deterministic `Cursor` stream I/O (Set G), and OpenAI-compatible DeepSeek client integration (`18/18` soundness probes, `358/358` tests).

## [1.4.0] — 2026-11-30 (tag `v1.4.0`)

- Added bounded C-string / `&str` / `&[u8]` contracts, safety-gated Tier-1 property-based testing pre-filter, unbounded `QF_ABV` array-loop induction, Verus obligation scaffold export, and counterexample-guided iterative repair (`14/14` soundness probes, `346/346` tests).

## [1.3.0] — 2026-11-25

- Added memory-aware compositional function summaries with transitive effect/source invalidation, bounded heap-graph reasoning (linked lists, aliasing, nullability, shared tails), and soundness hardening (`10/10` soundness probes, `332/332` tests).

## [1.2.0] — 2026-11-23

- Added compositional call verification, advanced memory/pointer reasoning, and controlled 5-way evaluation (`318/318` tests).

## [1.1.0] — 2026-11-23

- Added Cargo workspace/custom crate root support, nested record field bijections, nullable pointer presence contracts, and paired repair comparison harness.
