# Archived Verification & Evaluation Evidence

All evaluation artifacts in this repository are machine-readable, strictly separate real-world and synthetic benchmarks, and sanitize host paths with `<WORK_ROOT>`, `<HOME>`, and `<TMPDIR>` placeholders. Prior historical logs and intermediate reports from `v1.2`–`v1.4` remain preserved in Git history and release tags (`v1.4.0`, `v1.5.0`).

## v1.7 Equal-Budget Real-World Evaluation (`evidence/v1.7/`)

Published report: [`docs/Verifier-Report.md`](../docs/Verifier-Report.md) and [`docs/Verifier-Report.pdf`](../docs/Verifier-Report.pdf) (reproducible via `python3 scripts/generate_v17_pdf.py`).

- [`v17_realworld_fuzz_repair_final.json`](v1.7/v17_realworld_fuzz_repair_final.json) & [`v17_realworld_fuzz_repair_final.csv`](v1.7/v17_realworld_fuzz_repair_final.csv): Equal-budget 4-way evaluation across 6 unsolved real-world repositories (`csyncmers`, `kd3`, `lib2bit`, Google OSS-Fuzz `inih`, `rect_pack_h`, `libvcd`) on fresh, sealed, SHA-256-disjoint holdout corpora (`overlap_count == 0`, `1,358` unseen tests, `95.84%` mean exact `llvm-cov` C line coverage) — **79.09% (`1,074/1,358`)** overall (**74.73%** on the 5 shared v1.6 core repos), `+594` vs. Baseline, `+582` vs. Offline Verifier, `+511` vs. Equal-Budget Direct LLM, `3` ASan/UBSan-confirmed C-oracle unit-test conflicts, and transparent screening of 6 OSS-Fuzz/conference repositories.
- [`soundness_audit_v17.json`](v1.7/soundness_audit_v17.json): 20-probe executable adversarial soundness audit (`20/20 PASS`, including P20 fail-closed C-oracle adjudication probe).
- [`regression_v17_summary.json`](v1.7/regression_v17_summary.json): Complete 50-module regression suite summary (`369/369 PASS`, `0` failures, `0` errors, `0` skips).
- [`credential_scan_v17.json`](v1.7/credential_scan_v17.json): Zero-leak credential audit across `11,968` scanned files (`0` hits).
- [`oss_fuzz_freeze.json`](v1.7/oss_fuzz_freeze.json): SHA-256 provenance manifest for all 6 screened OSS-Fuzz / security-conference C-to-Rust repositories.

## v1.6 Baseline Denominator (`evidence/v1.6/`)

- [`realworld_fuzz_repair_final.json`](v1.6/realworld_fuzz_repair_final.json) & [`realworld_fuzz_repair_final.csv`](v1.6/realworld_fuzz_repair_final.csv): 5-repository decomposed fuzz-repair baseline (`368/1,128 = 32.62%`, `+18` vs. offline) directly compared against v1.7.

## v1.5 Formal SMT & Set F Baselines (`evidence/v1.5/`)

- [`diff_fuzz_benchmark_v15.json`](v1.5/diff_fuzz_benchmark_v15.json) & [`set_f_real_diff_fuzz_v15.csv`](v1.5/set_f_real_diff_fuzz_v15.csv): Set F real-world differential fuzzing across 7 frozen repositories (`92.13%` aggregate C line coverage, `1,785` tests, `+90` offline repair, `3/3` injected defects).
- [`evaluation_summary_v15.json`](v1.5/evaluation_summary_v15.json), [`perf_ablation_v15.json`](v1.5/perf_ablation_v15.json), [`v14_vs_v15_comparison.csv`](v1.5/v14_vs_v15_comparison.csv), & [`soundness_audit_v15.json`](v1.5/soundness_audit_v15.json): Controlled `v1.4` vs. `v1.5` cold parallel (`--jobs 4`) and warm cached (`--proof-cache`) formal SMT evaluation across Sets A–E & G (`3.50x–4.06x` cold, `41x–1,125x` warm, `0` false proofs, `18/18` soundness probes).
