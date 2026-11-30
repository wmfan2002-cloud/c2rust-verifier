# Archived Verification & Evaluation Evidence

All evaluation evidence in this repository is organized by release version. Real-repository benchmarks and synthetic suites are strictly separated, and personal host paths have been replaced with `<WORK_ROOT>`, `<HOME>`, and `<TMPDIR>` placeholders.

## v1.5 Evaluation Evidence (`evidence/v1.5/`)

Recorded on 30 November 2026 (`macOS-27.2.1-arm64`, 10 cores, Apple Clang 21.0.0, `rustc 1.98.1`, Python 3.12.14, `cvc5 1.3.1`), report published at [`docs/Verifier-Report.md`](../docs/Verifier-Report.md) and [`docs/Verifier-Report.pdf`](../docs/Verifier-Report.pdf):

- [`diff_fuzz_benchmark_v15.json`](v1.5/diff_fuzz_benchmark_v15.json) & [`set_f_real_diff_fuzz_v15.csv`](v1.5/set_f_real_diff_fuzz_v15.csv): Set F real-world differential fuzzing across 7 frozen repositories (`bzip2`, `xxhash`, `quadtree`, `kd3`, `rect_pack_h`, `chtrie`, `lib2bit`) — `7/7 >= 80%` exact `llvm-cov` C line coverage (`92.13%` aggregate over 4,602 C lines, `73.92%` branch coverage), 1,785 deduplicated held-out tests, 498 real semantic mismatches caught on 100%-Cargo-test-passing LLM-transpiled crates, `+90` tests recovered via offline gated repair (`0` Cargo test regressions), and `3/3` controlled injected-defect trials.
- [`evaluation_summary_v15.json`](v1.5/evaluation_summary_v15.json), [`perf_ablation_v15.json`](v1.5/perf_ablation_v15.json), & [`v14_vs_v15_comparison.csv`](v1.5/v14_vs_v15_comparison.csv): Controlled `v1.4` vs. `v1.5` cold parallel (`--jobs 4`) and warm cached (`--proof-cache`) formal SMT evaluation across Real Sets A–B (`3.50x–4.00x` cold, `41.2x` warm, `-40.3%` to `-42.9%` SMT solver time), Frozen Synthetic Sets C–E (`2.52x–4.06x` cold, `163x–531x` warm, `-50.3%` to `-62.1%` SMT solver time), and new Synthetic Set G (`v1.4: 2/18 -> v1.5: 11/18` proved, `18/18` exact ground truth, `0` false proofs).
- [`soundness_audit_v15.json`](v1.5/soundness_audit_v15.json): 18-probe executable adversarial soundness audit (`18/18 PASS`, including v1.5 probes P15–P18 for fuzz/proof separation, `ProofCache` 1-byte invalidation, `realloc` UAF / `Box` leak rejection, and DeepSeek 3-gate rejection).
- [`regression-final.log`](v1.5/regression-final.log): Complete 358-test regression suite execution log (`Ran 358 tests in 760.788s`, `OK`).
- [`generate_v15_pdf.py`](v1.5/generate_v15_pdf.py): Portable script reproducing `docs/Verifier-Report.pdf` directly from `evidence/v1.5/`.

## Historical Version Evidence

- **`evidence/v1.4/`** (archived report in `docs/v1.4/`): Controlled `v1.0`–`v1.4` evaluation across Sets A–E, Tier-1 PBT ablation (`-45.1%` Set E solver time), `v1.3` vs. `v1.4` iterative repair (`0 -> 3` accepted) + `5/5` `rustc` diagnostic repair, `14/14` soundness audit, and `346/346` regression log.
- **`evidence/v1.3/`** (archived report in `docs/v1.3/`): Controlled `v1.0`–`v1.3` evaluation across Sets A–D, `smt_memory_template` scaling microbenchmark, `10/10` soundness audit, and `332/332` regression log.
- **`evidence/v1.2/`** (archived report in `docs/v1.2/`): 5-way compositional/memory ablation across Sets A–C, summary-reuse timing microbenchmark, and `318/318` regression log.
