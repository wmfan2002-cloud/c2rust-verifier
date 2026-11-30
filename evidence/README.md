Personal paths replaced by portable placeholders (`<WORK_ROOT>`). Original raw artifact hashes refer to raw artifacts on the test machine, not the redacted exports. The release manifest (`MANIFEST.json`) hashes the actual distributed files. Complete logical evidence for record and C linking examples is included; reproduce native binaries with the supplied sources/toolchains. Development/failing iterations are excluded from release claims.

## v1.4 Evaluation Evidence (`evidence/v1.4/`)

Recorded on 30 November 2026 (`macOS-27.2.1-arm64`, Apple Clang 21.0.0, `rustc 1.98.1`, Python 3.12.14, `cvc5 1.3.1`):

- [`evaluation_summary_v14.json`](v1.4/evaluation_summary_v14.json): Controlled head-to-head evaluation (`v1.0`, `v1.2`, `v1.3`, `v1.4`, plus `v1.4_nopbt` Tier-1 PBT ablation on Set E) across Set A (52 real C fns), Set B (188 real C fns), Set C (23 frozen synthetic v1.2 fns), Set D (27 frozen synthetic v1.3 fns), and Set E (26 new cross-paper RustAssure + VERT fns).
- [`set_a_real3_comparison.csv`](v1.4/set_a_real3_comparison.csv), [`set_b_real9_comparison.csv`](v1.4/set_b_real9_comparison.csv), [`set_c_synth_v12_comparison.csv`](v1.4/set_c_synth_v12_comparison.csv), [`set_d_synth_v13_comparison.csv`](v1.4/set_d_synth_v13_comparison.csv), [`set_e_crosspaper_v14_comparison.csv`](v1.4/set_e_crosspaper_v14_comparison.csv): Per-set comparison tables (real and synthetic strictly separated).
- [`repair_benchmark_v14.json`](v1.4/repair_benchmark_v14.json): Controlled comparison of `v1.3` single-round repair (`0` accepted) vs. `v1.4` iterative counterexample-guided repair (`3` fully validated repairs, `0` regressions) plus the `5/5` real `rustc` diagnostic auto-repair micro-benchmark (VERT Figs. 4–6).
- [`soundness_audit_v14.json`](v1.4/soundness_audit_v14.json): 14-probe executable adversarial soundness audit (`14/14 PASS`, zero false proofs, independent SHA-256 + fresh `cvc5` SMT-LIB 2.6 replay including Set E `QF_ABV` induction queries and live Cargo C-string proof).
- [`unknown_breakdown_v14.json`](v1.4/unknown_breakdown_v14.json): Exact cause breakdown for all `UNKNOWN` functions across Sets A–E.
- [`regression-final.log`](v1.4/regression-final.log): Complete 346-test regression suite execution log (`Ran 346 tests in 838.223s`, `OK`).
- [`generate_v14_pdf.py`](v1.4/generate_v14_pdf.py): Portable script that reproduces `docs/Verifier-Report.pdf` directly from `evidence/v1.4/`.

## v1.3 Evaluation Evidence (`evidence/v1.3/`)

Recorded on 25 November 2026 (`macOS-27.2.1-arm64`, Apple Clang 21.0.0, `rustc 1.98.1`, Python 3.12.14, `cvc5 1.3.1`), report archived under `docs/v1.3/`:

- [`evaluation_summary_v13.json`](v1.3/evaluation_summary_v13.json): Controlled head-to-head evaluation (`v1.0`, `v1.2`, `v1.3`) across Set A (52 real C fns), Set B (188 real C fns), Set C (23 frozen synthetic v1.2 fns), and Set D (27 new synthetic v1.3 fns).
- [`set_a_real3_comparison.csv`](v1.3/set_a_real3_comparison.csv), [`set_b_real9_comparison.csv`](v1.3/set_b_real9_comparison.csv), [`set_c_synth_v12_comparison.csv`](v1.3/set_c_synth_v12_comparison.csv), [`set_d_synth_v13_comparison.csv`](v1.3/set_d_synth_v13_comparison.csv): Per-set comparison tables (real and synthetic strictly separated).
- [`soundness_audit_v13.json`](v1.3/soundness_audit_v13.json): 10-probe executable adversarial soundness audit (`10/10 PASS`, zero false proofs, independent SHA-256 + fresh `cvc5` SMT-LIB 2.6 replay).
- [`unknown_breakdown_v13.json`](v1.3/unknown_breakdown_v13.json): Exact cause breakdown for all `UNKNOWN` functions across Sets A–D (`0` `unclassified_failure` in `v1.3`).
- [`memory_summary_scaling.json`](v1.3/memory_summary_scaling.json): Pointer-mutating `smt_memory_template` scaling microbenchmark ($N \in \{1, 2, 4, 8\}$, `1.40x` speedup and `1,804 -> 60` term folding at $N=8$).
- [`regression-final.log`](v1.3/regression-final.log): Complete 332-test regression suite execution log (`Ran 332 tests in 705.725s`, `OK`).
- [`generate_v13_pdf.py`](v1.3/generate_v13_pdf.py): Portable script that reproduces `docs/Verifier-Report.pdf` directly from `evidence/v1.3/`.

## v1.2 Evaluation Evidence (`evidence/v1.2/`)

Recorded on 23 November 2026 (`macOS-27.2.1-arm64`, Apple Clang 21.0.0, `rustc 1.98.1`, Python 3.12.14, `cvc5 1.3.1`), report archived under `docs/v1.2/`:

- [`evaluation_summary.json`](v1.2/evaluation_summary.json): Complete 5-way ablation (`v1.1`, `v1.2-base`, `v1.2-compositional`, `v1.2-memory`, `v1.2-full`) across Set A (52 C fns), Set B (188 C fns), and Set C (23 ground-truth C fns).
- [`set_a_comparison.csv`](v1.2/set_a_comparison.csv), [`set_b_comparison.csv`](v1.2/set_b_comparison.csv), [`set_c_comparison.csv`](v1.2/set_c_comparison.csv): Per-set ablation summary tables.
- [`unknown_breakdown.json`](v1.2/unknown_breakdown.json): Exact cause breakdown for all remaining `UNKNOWN` functions across Sets A, B, and C.
- [`summary_reuse_timing.json`](v1.2/summary_reuse_timing.json): 5-trial compositional summary-reuse vs. CFG inlining solver scaling microbenchmark ($k \in \{2, 4, 6, 8\}$).
- [`regression-final.log`](v1.2/regression-final.log): Complete 318-test regression suite execution log (`Ran 318 tests in 470.187s`, `OK`).
- [`generate_v12_pdf.py`](v1.2/generate_v12_pdf.py): Script that generated `docs/v1.2/Verifier-Report.pdf` directly from the JSON artifacts above.

## Historical Evidence (v0.7)

An additional [publication validation](publication-check/README.md) records the 27 October 2026 self-test rerun from the prepared Git checkout. The original v0.7 release evaluation and report are dated 26 October 2026 and archived under `docs/v0.7/`.
