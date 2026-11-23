Personal paths replaced by portable placeholders. Original raw artifact hashes refer to raw artifacts on the test machine, not the redacted exports. The release manifest hashes the actual distributed files. Complete logical evidence for record and C linking examples is included; reproduce native binaries with the supplied sources/toolchains. Development/failing iterations are excluded from release claims.

## v1.2 Evaluation Evidence (`evidence/v1.2/`)

Recorded on 23 November 2026 (`macOS-27.2.1-arm64`, Apple Clang 21.0.0, `rustc 1.98.1`, Python 3.12.14, `cvc5 1.3.1`):

- [`evaluation_summary.json`](v1.2/evaluation_summary.json): Complete 5-way ablation (`v1.1`, `v1.2-base`, `v1.2-compositional`, `v1.2-memory`, `v1.2-full`) across Set A (52 C fns), Set B (188 C fns), and Set C (23 ground-truth C fns).
- [`set_a_comparison.csv`](v1.2/set_a_comparison.csv), [`set_b_comparison.csv`](v1.2/set_b_comparison.csv), [`set_c_comparison.csv`](v1.2/set_c_comparison.csv): Per-set ablation summary tables.
- [`unknown_breakdown.json`](v1.2/unknown_breakdown.json): Exact cause breakdown for all remaining `UNKNOWN` functions across Sets A, B, and C.
- [`summary_reuse_timing.json`](v1.2/summary_reuse_timing.json): 5-trial compositional summary-reuse vs. CFG inlining solver scaling microbenchmark ($k \in \{2, 4, 6, 8\}$).
- [`regression-final.log`](v1.2/regression-final.log): Complete 318-test regression suite execution log (`Ran 318 tests in 470.187s`, `OK`).
- [`generate_v12_pdf.py`](v1.2/generate_v12_pdf.py): Script that generated `docs/Verifier-Report.pdf` directly from the JSON artifacts above.

## Historical Evidence (v0.7)

An additional [publication validation](publication-check/README.md) records the 27 October 2026 self-test rerun from the prepared Git checkout. The original v0.7 release evaluation and report are dated 26 October 2026 and archived under `docs/v0.7/`.
