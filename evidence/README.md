# Archived Verification & Evaluation Evidence

All evaluation evidence in this repository is organized by release version. Real-repository benchmarks and synthetic suites are strictly separated, and personal host paths have been replaced with `<WORK_ROOT>`, `<HOME>`, and `<TMPDIR>` placeholders.

## v1.7 Evaluation Evidence (`evidence/v1.7/`)

Recorded on 2 December 2026 (`macOS-27.2.1-arm64`, Apple Clang 21.0.0, `rustc 1.98.1`, Python 3.12.14, `cvc5 1.3.1`, `DeepSeek-Flash`), report published at [`docs/Verifier-Report.md`](../docs/Verifier-Report.md) and [`docs/Verifier-Report.pdf`](../docs/Verifier-Report.pdf):

- [`v17_realworld_fuzz_repair_final.json`](v1.7/v17_realworld_fuzz_repair_final.json) & [`v17_realworld_fuzz_repair_final.csv`](v1.7/v17_realworld_fuzz_repair_final.csv): Equal-budget 4-way evaluation across 6 unsolved real-world repositories (`csyncmers`, `kd3`, `lib2bit`, Google OSS-Fuzz `inih`, `rect_pack_h`, `libvcd`) on fresh, sealed, SHA-256-disjoint held-out fuzz corpora (`overlap_count == 0`, `1,358` unseen holdout tests, `95.84%` mean exact `llvm-cov` C line coverage) — **79.09% (`1,074/1,358`)** overall pass rate (**74.73%** on the 5 shared v1.6 core repos, up from **32.62%** in v1.6), `+594` vs. Baseline, `+582` vs. Offline Verifier, `+511` vs. Equal-Budget Direct LLM, `3` independently ASan/UBSan-confirmed C-oracle unit-test conflicts, and transparent screening log of 6 newly built OSS-Fuzz/conference repositories.
- [`soundness_audit_v17.json`](v1.7/soundness_audit_v17.json): 20-probe executable adversarial soundness audit (`20/20 PASS`, including new P20 fail-closed executable C-oracle unit-test adjudicator probe).
- [`regression_v17_summary.json`](v1.7/regression_v17_summary.json): Complete 50-module regression suite results (`369/369 PASS`, `0` failures, `0` errors, `0` skips).
- [`credential_scan_v17.json`](v1.7/credential_scan_v17.json): Zero-leak credential audit across `11,968` scanned files (`0` hits).
- [`oss_fuzz_freeze.json`](v1.7/oss_fuzz_freeze.json): SHA-256 provenance manifest for all 6 newly screened OSS-Fuzz / security-conference C-to-Rust repositories.
- [`generate_v17_pdf.py`](v1.7/generate_v17_pdf.py): Portable script reproducing `docs/Verifier-Report.pdf` directly from `evidence/v1.7/`.

## v1.6 Baseline Evidence (`evidence/v1.6/`)

Archived report in [`docs/v1.6/`](../docs/v1.6/):

- [`realworld_fuzz_repair_final.json`](v1.6/realworld_fuzz_repair_final.json), [`realworld_fuzz_repair_final.csv`](v1.6/realworld_fuzz_repair_final.csv), & [`soundness_audit_v16.json`](v1.6/soundness_audit_v16.json): 5-repository decomposed fuzz-repair baseline (`368/1,128 = 32.62%`, `+18` vs. offline, `19/19` soundness probes) that motivated the v1.7 C-oracle adjudicator and dependency-coupled cluster repair upgrades.

## v1.5 Evaluation Evidence (`evidence/v1.5/`)

Archived report in [`docs/v1.5/`](../docs/v1.5/):

- [`diff_fuzz_benchmark_v15.json`](v1.5/diff_fuzz_benchmark_v15.json) & [`set_f_real_diff_fuzz_v15.csv`](v1.5/set_f_real_diff_fuzz_v15.csv): Set F real-world differential fuzzing across 7 frozen repositories (`92.13%` aggregate C line coverage, `1,785` tests, `+90` offline repair, `3/3` injected defects).
- [`evaluation_summary_v15.json`](v1.5/evaluation_summary_v15.json), [`perf_ablation_v15.json`](v1.5/perf_ablation_v15.json), & [`v14_vs_v15_comparison.csv`](v1.5/v14_vs_v15_comparison.csv): Controlled `v1.4` vs. `v1.5` cold parallel (`--jobs 4`) and warm cached (`--proof-cache`) formal SMT evaluation across Sets A–E & G (`3.50x–4.06x` cold, `41x–1,125x` warm, `0` false proofs).
- [`soundness_audit_v15.json`](v1.5/soundness_audit_v15.json) & [`regression-final.log`](v1.5/regression-final.log): `18/18` soundness probes and `358/358` tests.

## Historical Version Evidence

- **`evidence/v1.4/`** (archived report in `docs/v1.4/`): Controlled `v1.0`–`v1.4` evaluation across Sets A–E, Tier-1 PBT ablation, `14/14` soundness audit, and `346/346` regression log.
- **`evidence/v1.3/`** (archived report in `docs/v1.3/`): Controlled `v1.0`–`v1.3` evaluation across Sets A–D, `10/10` soundness audit, and `332/332` regression log.
- **`evidence/v1.2/`** (archived report in `docs/v1.2/`): 5-way compositional/memory ablation across Sets A–C and `318/318` regression log.
