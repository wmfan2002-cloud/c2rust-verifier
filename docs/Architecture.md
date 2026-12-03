# Architecture and Project Integration (v1.7)

C2Rust Equivalence Verifier operates directly on original C and translated Rust source trees without requiring transpiler provenance or pre-matched function pairs. It combines **repository-level differential fuzzing**, **call-graph-aware fault localization**, **fail-closed executable C-oracle unit-test adjudication**, **dependency-coupled multi-function repair**, and **bounded/compositional `cvc5` SMT verification**.

![C2Rust Equivalence Verifier v1.7 Architecture and Usage Guide](architecture-diagram.svg)

## End-to-End v1.7 Pipeline

1. **Disjoint Differential Fuzzing (`automatch/diff_fuzz.py`, `automatch/fuzz_corpus.py`, `automatch/vendor/sancov_fuzzer.c`)**:
   - Compiles the unmodified C repository with SanitizerCoverage (`-fsanitize-coverage=trace-pc-guard`) + ASan/UBSan as the behavioral oracle.
   - Generates two strictly SHA-256-disjoint corpora (`repair_val_corpus` and sealed `eval_holdout_corpus`, verified `overlap_count == 0`) with exact target-filtered `llvm-cov` C line and branch coverage (`>= 80%`).
   - Evaluates the transpiled Rust crate inside a `std::panic::catch_unwind` `staticlib` bridge; all fuzz-validated outcomes strictly carry `formally_proved: false`.
2. **Call-Graph & Ochiai SBFL Fault Localization (`automatch/fuzz_localize.py`)**:
   - Collects per-test Rust LLVM coverage (`-C instrument-coverage`) over failing and passing validation inputs, extracts cross-file C and Rust call graphs, clusters failing inputs with decoded excerpts, and computes partial-agreement scores alongside function/line Ochiai rankings.
   - Builds **Tier 1** focused contexts (top suspect + up to 3 direct callees + paired C callees) and **Tier 2** `dependency_coupled_cluster` contexts (2–5 coupled functions across files along failing call paths).
3. **Fail-Closed Executable ASan/UBSan C-Oracle Unit-Test Adjudication (`automatch/test_adjudicator.py`)**:
   - Triggered only *after* Gate 2 confirms strict differential-fuzzing improvement on a candidate patch and never on compile errors.
   - Extracts failing Rust `#[test]` functions verbatim, synthesizes standalone C probes calling the real C repository symbol (statically rejecting symbol redefinition, `#define` overrides, hardcoded `C_ACTUAL`, and dangerous syscalls), and runs them under `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`.
   - Confirms a translator test contradiction only if execution is ASan/UBSan clean, `C_ACTUAL != RUST_TEST_EXPECTED`, and `C_ACTUAL == PATCHED_RUST_ACTUAL`, then re-validates via `cargo test -- --exact --skip <exact_path>` without editing `#[cfg(test)]`.
4. **Monotonic Multi-Stage & Coupled Repair (`automatch/fuzz_repair.py`)**:
   - Runs strictly in isolated sandbox copies (`original_sources_unchanged: true`), evaluating `atomic_bundle`, per-file, and single-hunk patch groups.
   - Supports fine-grained multi-stage progression (via strict partial-agreement or new-function execution gains) while keeping `best_committed_rust` strictly monotonic on validation `passed_tests`.
5. **Parallel, Cached SMT Formal Verification (`automatch/pipeline.py`, `automatch/vendor/`)**:
   - Proposes typed C/Rust function and contract hypotheses, verifies them via LLVM IR symbolic execution + `cvc5` with DAG-wave parallelization (`--jobs N`), SHA-256 persistent `ProofCache`, incremental `pre` stack reuse, bounded UNSAT path pruning, and adaptive timeouts.

## Module Map

| Module | Responsibility |
| :--- | :--- |
| `automatch/pipeline.py` | End-to-end orchestration, snapshots, inventories, DAG-wave scheduling (`--jobs N`), optional fuzzing stage, and proof caching |
| `automatch/diff_fuzz.py`, `fuzz_corpus.py` | ASan/UBSan C-oracle differential fuzzing, SHA-256 disjoint corpus freezing (`overlap_count == 0`), and exact `llvm-cov` coverage |
| `automatch/fuzz_localize.py` | Per-test Rust LLVM Ochiai SBFL, cross-file C/Rust call graphs, failing-input clustering, partial-agreement scoring, Tier 1 & Tier 2 cluster context builders |
| `automatch/test_adjudicator.py` | Fail-closed executable ASan/UBSan C-oracle unit-test adjudicator with static anti-cheating guards and exact-path `--exact --skip` verification |
| `automatch/fuzz_repair.py` | Offline deterministic repair, equal-budget Direct LLM baseline, and v1.7 coupled/multi-stage verifier-assisted repair |
| `automatch/llm.py`, `deepseek.py`, `semantic_agent.py` | OpenAI-compatible HTTPS client, token/cost budget accounting, streaming reasoning support, and isolated agent helpers |
| `automatch/extract.py`, `correspondence.py` | Clang C extraction, conservative Rust scanning, and typed correspondence retrieval |
| `automatch/contracts.py`, `string_contracts.py`, `ownership_contracts.py`, `io_contracts.py` | Scalar, C-string/byte-slice, bounded `Box`/heap ownership (`check_no_heap_leak=True`), and deterministic `Cursor` stream-I/O contracts |
| `automatch/memory.py`, `buffer.py`, `records.py`, `heap_graph.py` | Typed region relations, logical-record bijections, aliasing/nullability, and bounded heap-graph reasoning |
| `automatch/compositional.py`, `unbounded_proof.py` | Memory-aware verified function summaries, transitive invalidation, `QF_ABV` unbounded loop induction, and Verus scaffold export |
| `automatch/parallel.py`, `proof_cache.py`, `adaptive_timeout.py` | Call-graph DAG-wave parallelization, SHA-256 content-addressed proof cache, and adaptive SMT timeouts |
| `automatch/cbuild.py`, `link_c.py`, `crate.py`, `verify.py` | Compilation databases, linked C units, Cargo crate contexts with locked shared `CARGO_TARGET_DIR`, isolated workers, and evidence validation |
| `automatch/vendor/` | Restricted LLVM IR interpreter + `cvc5` backend (`realloc`, same-alloc pointer subtraction, incremental `pre`, UNSAT pruning), PBT pre-filter, `sancov_fuzzer.c`, and native replay |
| `automatch/diagnostics.py`, `rustc_repair.py`, `repair.py` | Failure taxonomy, coverage accounting, span-scoped `rustc` diagnostic fixing, and counterexample-guided SMT repair |
| `distribution_cli.py` | Standalone launcher template (`c2rust_verifier.py`), environment checks, and self-test runner |

## Post-Translation Integration

Invoke either the installed package (`python -m automatch.pipeline`) or the standalone distribution (`python c2rust_verifier.py`) using the Python environment containing `cvc5==1.3.1`. Always pass an output directory outside both input source trees and inspect `formally_proved` separately from differential-fuzz pass counts.
