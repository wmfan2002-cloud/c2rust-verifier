# Adversarial Soundness Audit (v1.7 — 20/20 Probes)

Every release of C2Rust Equivalence Verifier executes an automated, fail-closed adversarial soundness audit (`scripts/soundness_audit_v17.py`). All **20/20 probes pass** on v1.7.0 (`evidence/v1.7/soundness_audit_v17.json`).

## Non-Negotiable Soundness Invariants

1. **Strict Fuzz / Formal-Proof Separation**: Every differential-fuzz evaluation and fuzz-validated repair sets `formally_proved: false` and `formal_equivalence_claimed: false`.
2. **Strict Data Hygiene**: Validation (`repair_val_corpus`) and evaluation (`eval_holdout_corpus`) corpora are generated with independent RNG seeds and verified SHA-256 disjoint (`overlap_count == 0`).
3. **Source & Unit-Test Immutability**: Original frozen C and Rust trees (including all `#[cfg(test)]` blocks) are verified SHA-256 byte-identical before and after every repair run (`original_sources_unchanged: true`).
4. **Fail-Closed C-Oracle Adjudication**: Unit-test contradictions are confirmed ONLY by compiling and running a statically audited C probe invoking the real C repository symbol under `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`. Legitimate regressions fail closed and reject the candidate patch.
5. **Independent SMT Replay**: Formal `PROVED_SCOPED` artifacts are independently verified via SHA-256 manifest checks and fresh `cvc5` SMT-LIB 2.6 replay (`unsat`).

## Complete 20-Probe Audit Matrix (`evidence/v1.7/soundness_audit_v17.json`)

| Probe | Attack / Failure Mode Tested | Result |
| :--- | :--- | :---: |
| `P01_forged_summary_rejection` | Rejects non-`PROVED_SCOPED`, missing contract, un-replayed, or missing native validation summaries | **PASS** |
| `P02_transitive_effect_and_source_invalidation` | Transitively invalidates dependent caller summaries on callee effect or source tampering | **PASS** |
| `P03_disjoint_callee_aliasing_violation_rejected` | Rejects aliased pointers passed to disjoint-only callee parameters | **PASS** |
| `P04_nonnull_callee_nullability_violation_rejected` | Rejects nullable/dangling pointer passed to non-null callee parameter | **PASS** |
| `P05_compiler_heap_elision_closed_uaf_df_uninit` | Catches double-free, use-after-free, and uninitialized heap reads even under optimization | **PASS** |
| `P06_cyclic_list_cutoff_rejected` | Fails closed (`UNKNOWN`) when cyclic heap graph hits loop bound cutoff | **PASS** |
| `P07_computed_fp_store_nan_policy_fail_closed` | Fails closed on computed FP store lacking explicit NaN-payload policy | **PASS** |
| `P08_forged_arbitrary_inttoptr_rejected` | Rejects arbitrary `inttoptr` pointer forgery | **PASS** |
| `P09_shared_tail_aliasing_bug_caught` | Catches shared-tail linked-list aliasing bug (`shared_tail_3` counterexample) | **PASS** |
| `P10_independent_sha256_and_smt2_replay` | Live independent SHA-256 + `cvc5` SMT-LIB 2.6 `unsat` replay on Cargo C-string and heap-graph proofs | **PASS** |
| `P11_unterminated_cstring_and_non_ascii_fail_closed` | Fails closed on unterminated C-string OOB and non-ASCII trap paths | **PASS** |
| `P12_pbt_ub_isolation_and_deferred_poison_fail_closed` | Tier-1 PBT never hides C UAF UB or deferred `select` poison | **PASS** |
| `P13_unbounded_qfabv_induction_signed_ub_fail_closed_and_replay` | Rejects signed-overflow UB in unbounded loop induction and replays archived `QF_ABV` proofs | **PASS** |
| `P14_iterative_repair_rejects_regression_and_preserves_sources` | Rejects unit-test-regressing SMT repair candidate and preserves original sources | **PASS** |
| `P15_fuzz_pass_never_claims_formal_proof_and_c_ub_isolated` | Verifies 100% fuzz pass sets `formally_proved: false` and isolates C-oracle UB skips | **PASS** |
| `P16_proof_cache_strict_invalidation_on_1byte_bug` | Verifies `ProofCache` hits on identical input and invalidates immediately on a 1-byte bug | **PASS** |
| `P17_realloc_uaf_and_ownership_leak_fail_closed` | Fails closed on use-after-`realloc` and leaked `malloc`/`Box` heap allocations | **PASS** |
| `P18_fuzz_deepseek_repair_rejects_tamper_regression_and_unproved_gate` | Rejects `Cargo.toml` tamper, `#[cfg(test)]` tamper, and failed SMT formal gate | **PASS** |
| `P19_v16_disjoint_splits_and_decomposed_repair_soundness` | Verifies `overlap_count == 0`, Gate 1 regression blocking, source immutability, and `formally_proved: false` | **PASS** |
| `P20_v17_executable_test_adjudicator_fail_closed_soundness` | Rejects hardcoded `C_ACTUAL`, symbol redefinition, UB probes, and false contradiction claims on legitimate regressions; confirms genuine ASan/UBSan-clean C-oracle conflict with exact `--exact --skip` preserving sibling tests and unmodified `#[cfg(test)]` | **PASS** |

## Reproduce

```sh
.venv/bin/python scripts/soundness_audit_v17.py
```
