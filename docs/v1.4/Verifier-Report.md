# C-to-Rust Verifier v1.4 — Complete Research & Quantitative Evaluation Report

**Version:** `1.4.0`
**Date:** 2026-11-30
**Toolchain:** macOS-27.2.1-arm64 · Python 3.12.14 · `cvc5 1.3.1` · Apple Clang 21.0.0 · `rustc 1.98.1` · `cargo 1.98.1`
**Standalone Distribution:** `c2rust_verifier_v1_4.py` (`162` embedded files, `1,846,192` bytes, SHA-256 `90da92d7e5272225f4f41a891168f1ebfcb40510f8c33c56539891312241732b`)

---

## 1. Master Quantitative Benchmark Comparison (`v1.0` vs. `v1.2` vs. `v1.3` vs. `v1.4`)

Real-repository benchmarks (Sets A & B) are strictly separated from synthetic benchmarks (Sets C, D, & E). Denominators are frozen across all versions. Source data: `outputs/v14/evaluation_summary_v14.json`.

| Benchmark Set | Type | Denominator | `v1.0` | `v1.2` | `v1.3` | **`v1.4`** | False Proofs (`v1.0`/`v1.2`/`v1.3`/`v1.4`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Set A (Real 3-Repo)** | Real | 52 C fns | `7/52` (`13.46%`) | `11/52` (`21.15%`) | `11/52` (`21.15%`) | **`11/52` (`21.15%`)** | `0 / 0 / 0 / 0` |
| **Set B (Real 9-Repo)** | Real | 188 C fns | `12/188` (`6.38%`) | `22/188` (`11.70%`) | `26/188` (`13.83%`) | **`26/188` (`13.83%`)** | `0 / 0 / 0 / 0` |
| **Set C (Synth v1.2)** | Synth | 23 C fns | `7/23` (`30.43%`) | `15/23` (`65.22%`) | `15/23` (`65.22%`) | **`15/23` (`65.22%`)** | **`2 / 0 / 0 / 0`** |
| **Set D (Synth v1.3)** | Synth | 27 C fns | `1/27` (`3.70%`) | `6/27` (`22.22%`) | `17/27` (`62.96%`) | **`17/27` (`62.96%`)** | **`1 / 1 / 0 / 0`** |
| **Set E (Cross-Paper)** | Synth | 26 C fns | `5/26` (`19.23%`) | `5/26` (`19.23%`) | `7/26` (`26.92%`) | **`17/26` (`65.38%`)** | `0 / 0 / 0 / 0` |
| **Combined Synth (C+D+E)** | Synth | 76 C fns | `13/76` (`17.11%`) | `26/76` (`34.21%`) | `39/76` (`51.32%`) | **`49/76` (`64.47%`)** | **`3 / 1 / 0 / 0`** |

## 2. Set E Cross-Paper Breakdown & Controlled PBT Ablation

Set E comprises **26 ground-truth functions** derived directly from **RustAssure** (13 functions: `u8fold`, `u8next`, `cstr_len`, `cstr_ends_gz`, `csv_set_blk_size`, `csv_set_delim`, `csv_write2`, `scan_decimal` and bug variants) and **VERT** (13 functions: `avl_minvalue`, `avl_rotate_left`, `brotli_parse_int`, `buffer_new`, `ht_hashkey`, `libcsv_get_opts`, `libtree_is_sorted`, `unique_paths`, `unbounded_xor`, `collatz_cutoff_unknown` and bug variants).

| Configuration | Proved | Diff Caught | Unknown | Exact GT | String Proofs | Unbounded `QF_ABV` | PBT Hits | Verus Export | Solver Time | Wall Time | False Proofs |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `v1.0` | `5/26` | `1/8` | `20` | `7/26` | `0` | `0` | `0` | `0` | — | `119.1s` | `0` |
| `v1.2` | `5/26` | `2/8` | `19` | `8/26` | `0` | `0` | `0` | `0` | `3.233s` | `118.6s` | `0` |
| `v1.3` | `7/26` | `2/8` | `17` | `10/26` | `0` | `0` | `0` | `0` | `8.134s` | `218.4s` | `0` |
| `v1.4_nopbt` (Ablation) | `17/26` | `8/8` | `1` | `26/26` | `6` | `3` | `0` | `1` | `43.401s` | `487.3s` | `0` |
| **`v1.4` (Full)** | **`17/26`** | **`8/8`** | **`1`** | **`26/26`** | **`6`** | **`3`** | **`30`** | **`1`** | **`23.837s`** | **`461.6s`** | **`0`** |

- **Tier-1 PBT Speedup**: **-45.1% SMT solver time** (`43.401s → 23.837s`, **1.82×** faster overall; **2.06×** faster on `vert_pointer_suite`, `39.000s → 18.948s`) with **0 verdict changes** and **30** `query-witness.smt2` counterexamples independently confirmed `sat` in `cvc5`.
- **Unbounded `QF_ABV` Proofs**: `ht_hashkey_ok` (`max_slice_elements = 9,223,372,036,854,775,807`), `libtree_is_sorted_ok` (`1,152,921,504,606,846,975`), and `unbounded_xor_ok` (`1,152,921,504,606,846,975`), each discharging `induction-base.smt2`, `induction-step.smt2`, and `induction-post.smt2` (`unsat`) with independent replay and native validation on lengths `0..64`.

## 3. Iterative Repair & `rustc` Diagnostic Repair Benchmark

Source data: `outputs/v14/repair_benchmark_v14.json`.

- **Real `rustc` Diagnostic Auto-Repair Micro-Benchmark (VERT Figs. 4–6)**: **`5/5` (`100%`)** repaired and compiled cleanly with `rustc 1.98.1` (`vert_fig4_mismatched_delimiter`, `vert_fig6_e0384_missing_mut`, `vert_fig5_e0308_trailing_semicolon`, `vert_fig5_e0308_missing_borrow`, `vert_fig5_e0308_missing_deref`).
- **Offline End-to-End Automated Repair on Set E**:
  - `v1.3` Single-Round Baseline: `4` attempted targets, **`0` accepted repairs**, `0` regressions (`348.2s`).
  - **`v1.4` Iterative Counterexample-Guided Repair**: `13` attempted targets (`24` SMT counterexamples collected), **`3` fully validated accepted repairs** (`csv_set_blk_size_bug` via `spurious_guard_unwrap`, `csv_set_delim_bug` via `spurious_guard_unwrap`, `libtree_is_sorted_bug` via `operator`), **`0` regressions**, `original_sources_modified: false`.

## 4. Real-Repository Corpus Stability & Honest Limitations

Across the frozen 9-repository corpus (188 C functions), v1.4 maintains **`26/188` (`13.83%`)** with **0 regressions** and **0 false proofs** (`bzip2 1/43`, `chtrie 0/4`, `csyncmers 2/5`, `kd3 9/26`, `lib2bit 2/22`, `libvcd 0/8`, `quadtree 8/29`, `rect_pack_h 1/12`, `rubiksolver 3/39`), while reducing Set A solver time by **12.3%** (`9.611s → 8.428s`) and firing **34** Tier-1 PBT hits. The remaining 159 unresolved real-repo functions are dominated by multi-field Rust structs owning `Vec`/nested `Option<Box<T>>` behind `&mut self` methods and stateful file I/O, pointing directly to v1.5 research opportunities (method-receiver & multi-field `Vec` heap contracts).

## 5. Verification, Regression & Soundness Evidence

- **Regression Suite**: `346 / 346` tests passed (`0` failures, `0` errors, `0` skips; `outputs/v14/regression-final.log`).
- **Executable Soundness Audit**: `14 / 14` red-team probes passed (`outputs/v14/soundness_audit_v14.json`).
- **Machine-Readable Artifacts**: `evaluation_summary_v14.json`, `unknown_breakdown_v14.json`, `repair_benchmark_v14.json`, `soundness_audit_v14.json`, `set_{a,b,c,d,e}_*_comparison.csv`, `c2rust_verifier_v1_4.py`.
