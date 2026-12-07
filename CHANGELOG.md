# Changelog

All notable releases of **C2Rust Equivalence Verifier**. Historical detailed reports and logs for prior releases remain preserved in Git tags (`v1.4.0`, `v1.5.0`, `v1.7.0`).

### [1.7.0] Generalization, Ablation & Independent Audit Addendum — 2026-12-07

- **Frozen v1.7 Baseline Unchanged**: Core verifier implementation (`automatch/`, `tests/`, `c2rust_verifier.py`) remains strictly frozen at `v1.7.0` (`ba2f48f`).
- **17-Repository Unseen Generalization Study (`docs/v1.7-Generalization-and-Ablation-Study.{md,pdf}`, `evidence/v1.7-generalization/`)**: Screened `54` unseen real-world C repositories and evaluated `17` qualifying repositories (`>= 80%` `llvm-cov` C line coverage, ASan/UBSan clean, `3,266` fresh sealed holdout tests). Frozen v1.7 achieved **`79.73%`** micro (`80.24%` macro, `+5.08%`, `0` regressions, `1,653,056` tokens) vs. Baseline `74.65%`, Offline `74.65%`, Direct LLM `74.62%` (`2` regressions), and Fluorine-Style Fuzz-Feedback LLM `75.87%`.
- **Independent C-Oracle Audit & 10-Repository Component Ablation**: Standalone ASan/UBSan C drivers confirmed **`6/6` (`100.0%`)** adjudicated unit-test contradictions (`3` original + `3` unseen). Controlled 10-repo ablations (`1,746` fresh sealed tests) quantified positive marginal contributions for dependency-coupled clusters (`+12.20%`), SBFL + call-graph localization (`+9.74%`, `-33.2%` tokens), and C-oracle adjudication (`+9.68%`), beating Fluorine-Style by `+11.86%` with `46.9%` fewer tokens.
- **Re-Verified Regression & Soundness**: Confirmed `369/369` regression tests (`801.16s`) and `20/20` adversarial soundness probes (`P01`–`P20`) on untouched `v1.7.0`.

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
