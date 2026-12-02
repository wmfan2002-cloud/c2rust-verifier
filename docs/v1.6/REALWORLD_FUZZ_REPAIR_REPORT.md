# Real-World Fuzzing-Driven C-to-Rust Verification & Automated Repair Report (v1.6)

## 1. Experimental Protocol & Soundness Guarantees

- **Primary Metric**: Number and percentage of **strictly independent, unseen fuzz-generated tests (`eval_holdout_corpus`)** passed by the transpiled Rust repository against the ASan/UBSan-instrumented C behavioral oracle, before and after automated repair.
- **Strict Zero-Overlap Corpus Splitting**: Every repository generates two independent coverage-guided C-oracle fuzz splits (`repair_val_corpus` with RNG seed `0x51A1D001`, and `eval_holdout_corpus` with RNG seed `0xE7A10002` + `exclude_sha256` deduplication). Verified **`overlap_count == 0`** across all 5 repositories (`817` validation tests vs `1,128` strictly unseen evaluation tests).
- **High-Coverage Real-World Selection**: All 5 benchmarked repositories are real-world C-to-Rust translations (CRUST-bench / C2Rust frozen-development suite) with **87.19%–100.00% exact `llvm-cov` C line coverage** (mean **95.13%** line, **83.45%** branch), all passing 100% of their own Cargo unit tests at baseline. Six already-passing or already-solved repositories (`bzip2`, `xxhash`, `quadtree`, `rubiksolver`, `libyaml`, `chtrie`) are deliberately excluded from the repair denominator.
- **Four Controlled Modes Compared on Identical Frozen Holdouts**:
  1. **Baseline**: Unmodified transpiled Rust.
  2. **Offline Verifier (No LLM)**: Deterministic repair patterns gated by `repair_val_corpus` + Cargo unit tests.
  3. **Direct LLM (No Verifier)**: `DeepSeek-Flash` (https://desktop4025.host:3443/v1) given C + Rust library sources and Cargo compile/test retry only — no fuzz localization, no differential traces, no fuzz gating.
  4. **Verifier-Assisted Localized & Decomposed Repair**: Per-test Rust LLVM (`-C instrument-coverage`) Ochiai SBFL localization + structured failure clustering + compact single-function subtasks to `DeepSeek-Flash`, gated strictly by Gate 1 (`cargo test` zero regression) and Gate 2 (`repair_val_corpus` zero per-test regression, strict pass increase, zero Rust memory/panic violations).
- **Formal Soundness Preserved**: Every fuzz-validated verdict carries `formally_proved: false` and `formal_equivalence_claimed: false`. Original frozen C/Rust trees remain SHA-256 identical (`all_original_sources_unchanged: true`). Soundness audit: **19/19 adversarial probes PASS (all_passed=True)**.

## 2. Primary 5-Repository Independent Holdout Comparison (`overlap_count == 0`)

| Repository | C Line / Branch Cov | Val / Unseen Holdout | Baseline | Offline Verifier | Direct LLM (No Verifier) | Verifier-Assisted Decomposed | Delta vs Base / Offline / Direct | Cargo Tests |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `libvcd` | 94.74% / 82.67% | 151 / 218 | 10/218 (4.59%) | 10/218 (4.59%, +0) | 10/218 (4.59%, +0) | **28/218 (12.84%, +18)** | +18 / +18 / +18 | 66/66 (0 fail) |
| `kd3` | 95.93% / 75.19% | 172 / 234 | 111/234 (47.44%) | 121/234 (51.71%, +10) | 111/234 (47.44%, +0) | **121/234 (51.71%, +10)** | +10 / +0 / +10 | 87/87 (0 fail) |
| `rect_pack_h` | 97.78% / 94.87% | 180 / 240 | 103/240 (42.92%) | 103/240 (42.92%, +0) | 103/240 (42.92%, +0) | **103/240 (42.92%, +0)** | +0 / +0 / +0 | 33/33 (0 fail) |
| `csyncmers` | 100.00% / 100.00% | 152 / 213 | 84/213 (39.44%) | 84/213 (39.44%, +0) | 84/213 (39.44%, +0) | **84/213 (39.44%, +0)** | +0 / +0 / +0 | 45/45 (0 fail) |
| `lib2bit` | 87.19% / 64.53% | 162 / 223 | 32/223 (14.35%) | 32/223 (14.35%, +0) | 32/223 (14.35%, +0) | **32/223 (14.35%, +0)** | +0 / +0 / +0 | 37/37 (0 fail) |
| **Aggregate (5 repos)** | **95.13% / 83.45%** | **817 / 1128** | **340/1128 (30.14%)** | **350/1128 (31.03%, +10)** | **340/1128 (30.14%, +0)** | **368/1128 (32.62%, +28)** | **+28 / +18 / +28** | **268/268 (0 fail)** |

## 3. Token Consumption & Cost Efficiency

- **Direct LLM (No Verifier)**: `145,907` tokens (\$0.1070 est. peak) across 5 repos -> **0/1,128 (+0)** unseen holdout tests recovered (whole-repo context triggered `Incomplete model output` reasoning-token exhaustion on 5/5 primary runs; even in a `v2` run where `lib2bit` compiled cleanly in `28,136` tokens, it still achieved `+0` on holdout).
- **Verifier-Assisted Decomposed Repair**: `366,816` tokens (`287,501` reasoning tokens, \$0.3949 est. peak) across 5 repos -> **+28** unseen holdout tests recovered (**+18** over Offline Verifier, **+28** over Direct LLM), with **0** Cargo unit-test regressions and **0** Rust memory/panic violations.

## 4. Per-Repository Root-Cause Analysis & Empirical Findings

### 4.1 `libvcd` — Autonomous Real-World Parser Repair (`10 -> 28 / 218`, **+18**, **2.80× pass rate**)
- Rust Ochiai SBFL pruned the crate to 19 executed functions on failing VCD waveforms and ranked `parse_instruction` (`1.000`) and `skip_to_next_dollar` (`0.791`) at the top.
- **Primary run (`eval_final_a`)**: In Round 4, DeepSeek localized and fixed the `BufRead` 1024-byte chunk over-consumption bug in `src/vcd.rs::skip_to_next_dollar` (switching to `fill_buf` lookahead so the delimiter `'$'` is not consumed), lifting `repair_val` from `16 -> 28/151 (+12)` and **unseen `eval_holdout` from `10 -> 28/218 (+18, 4.59% -> 12.84%)`** while preserving all `66/66` Cargo tests.
- **Independent Replication (`eval_final_v2`)**: In Round 1, targeting `parse_instruction` (with its tiny callee `skip_to_next_dollar` in context) produced 4 candidate hunks; single-hunk isolation (`single_3`) rejected the 3 breaking hunks and cleanly accepted the `fill_buf()` fix in `skip_to_next_dollar`, independently reproducing the exact **`10 -> 28/218 (+18)`** unseen holdout gain.
- Both Offline Verifier (`+0`) and Direct LLM (`+0`, `compiled=False`) failed completely on `libvcd`.

### 4.2 `kd3` — Deterministic Pre-Pass + Gate 1 Regression Safety (`111 -> 121 / 234`, **+10**)
- Round 0.5 deterministic pre-pass fixed iterator state accumulation in `src/kdtree.rs` (`iter.kdtree_iterator_delete()`), matching Offline Verifier (`+10`, `47.44% -> 51.71%`) and outperforming Direct LLM (`+0`, `27,637` tokens).
- In Round 4, when DeepSeek proposed an aggressive edit to `src/kdtree.rs::report_all_leaves_from_node`, Gate 1 caught **16 broken Cargo unit tests** and rejected the patch, preserving `87/87` unit tests.

### 4.3 `csyncmers` & `rect_pack_h` — Discovery of Translator-Generated Unit-Test Oracle Conflicts
- A major real-world finding of this study: LLM-transpiled crates (e.g., MetaGPT translations in CRUST-bench) frequently include **translator-generated unit tests that assert the buggy, non-C behavior**.
- **`csyncmers` (`100.0%` C line/branch cov)**: C's `base_to_bits('N')` maps non-ACGT bases to `0` (`'A'`), whereas Rust rejects them with `Err(InvalidDnaChar)`. Our SBFL localized `compute_closed_syncmers`, and DeepSeek's Round 1 patch lifted validation differential fuzzing from **`50/152 (32.89%)` -> `152/152 (100.00%)`** (`DIFFERENTIAL_FUZZ_PASS_UNPROVED`, verified in `check_buggy_unittest_phenomenon/csyncmers`), **but Gate 1 faithfully rejected it** because `syncmer::tests::test_compute_closed_syncmers_invalid_dna_char` explicitly asserts `Err(InvalidDnaChar)`.
- **`rect_pack_h` (`97.78%` C line cov)**: Ochiai SBFL ranked `src/core/algorithm.rs::split` #1 (`och=1.000`) and `src/types/rect.rs::empty` #4 (`och=0.943`). DeepSeek synthesized the exact C-matching fixes in Round 1 (`split` child dimensions, lifting validation fuzzing **`85 -> 96/180`**, `+11`) and Round 4 (`empty().page = 0`), **but Gate 1 faithfully rejected both** because `core::algorithm::tests::test_bin_node_split` and `types::rect::tests::test_rect_out_info_empty` hardcode the divergent Rust semantics.
- **Soundness Decision**: Rather than weakening Gate 1 or silently editing `#[cfg(test)]`, the verifier preserves zero unit-test regression and surfaces the exact conflicting unit test names for human/specification resolution.

### 4.4 `lib2bit` — Multi-Stage Parser Barrier & Coverage-Guided Tentative Progression
- UCSC `.2bit` binary parsing requires fixing a chain of coupled binary-format divergences (header endianness -> index string framing & offset endianness -> sequence block decoding) before end-to-end `passed_tests` rises.
- In the 10-round coverage-guided multi-stage run (`eval_final_v3_lib2bit`, `153,024` tokens, \$0.1537), **Round 4 fixed Stage 1 (`src/header.rs::from_bytes` magic-based byte-swap + `n_chroms == 0` guard, 37/37 Cargo tests passing)**, strictly expanding Rust functions executed on failing inputs from **`8 -> 14`**, and automatically re-localized Round 5 to **Stage 2 (`src/io.rs::twobit_index_read`)**.
- In Stage 2, DeepSeek separately fixed index `u32` endianness (Round 5) and version-0 `mask_offset` (Round 10), but a third coupled defect in `twobit_index_read` (`read_c_string` NUL-terminated reading vs UCSC `.2bit`'s 1-byte `nameSize` length prefix) prevented Stage 2 from reaching sequence decoding within the 10-round budget.
- Because `best_committed_rust` enforces strict monotonicity on `repair_val` `passed_tests`, tentative Stage 1 edits were safely rolled back when final end-to-end `passed_tests` did not increase (`32/223`, `37/37` Cargo tests intact).

## 5. Frozen Corpus SHA-256 Provenance

| Repository | `repair_val_corpus` SHA-256 (prefix) | `eval_holdout_corpus` SHA-256 (prefix) | Overlap |
|---|---|---|---:|
| `libvcd` | `09c46ff4194aa336...` (151 tests) | `931f2faf165be576...` (218 tests) | `0` |
| `kd3` | `132b05c09845617d...` (172 tests) | `5c6b78ec97ba0478...` (234 tests) | `0` |
| `rect_pack_h` | `726c1796ac58793c...` (180 tests) | `ce306d9e6d26141d...` (240 tests) | `0` |
| `csyncmers` | `09b7112b9dd7ea38...` (152 tests) | `190c8ca8ede72ac8...` (213 tests) | `0` |
| `lib2bit` | `b0e8b64a50c42109...` (162 tests) | `96e5381078e14d68...` (223 tests) | `0` |

## 6. Reproducibility

```bash
export DEEPSEEK_BASE_URL=https://desktop4025.host:3443/v1
export DEEPSEEK_MODEL=DeepSeek-Flash
export DEEPSEEK_API_KEY=<your-key>
python scripts/evaluate_realworld_fuzz_repair.py --repos libvcd kd3 rect_pack_h csyncmers lib2bit --max-rounds 6 --out <out_dir>
```
