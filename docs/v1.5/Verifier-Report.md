# C-to-Rust Verifier v1.5 — Research & Quantitative Evaluation Report

**Version:** `1.5.0`
**Date:** 2026-11-30
**Host Environment:** macOS-27.2.1-arm64 (10 cores), Python `3.12.14`, `cvc5 1.3.1`, Apple Clang `21.0.0`, `rustc 1.98.1`, `cargo 1.98.1`
**Primary Objective:** Maximize real-world C-to-Rust transpilation correctness and fuzz-test success while minimizing verification execution time, without compromising formal soundness.

---

## 1. Executive Summary

C-to-Rust Verifier **v1.5.0** upgrades the v1.4 LLVM-IR/`cvc5` verifier into a **fuzzing-first, SMT-assisted differential verification and strictly gated repair system**. Every metric below is computed directly from archived machine-readable evidence in this directory (`diff_fuzz_benchmark_v15.json`, `evaluation_summary_v15.json`, `perf_ablation_v15.json`, `soundness_audit_v15.json`, `v14_vs_v15_comparison.csv`, `set_f_real_diff_fuzz_v15.csv`, and `regression-final.log`).

Key quantitative outcomes:
1. **High-Coverage Real-World Differential Fuzzing (Set F — 7 Frozen Real Repositories):** **7 / 7** repositories exceed the `>= 80%` exact `llvm-cov` C line coverage threshold (aggregate **`92.13%`**, `4,240 / 4,602` lines; aggregate branch coverage **`73.92%`**, `2,171 / 2,937` branches; harness & driver excluded). Evaluating **1,785** SHA-256 deduplicated frozen held-out tests against the original ASan/UBSan C oracles took **1.16 seconds total**, proving `100%` empirical parity on `bzip2`, `xxhash`, and `quadtree` (`DIFFERENTIAL_FUZZ_PASS_UNPROVED`, `formally_proved: false`) while uncovering **498 genuine real-world semantic mismatches** across 4 LLM-transpiled crates (`kd3`, `rect_pack_h`, `chtrie`, `lib2bit`) that passed **178 / 178 (`100%`)** of their own Rust Cargo unit tests.
2. **Autonomous Strictly Gated Fuzz-Guided Repair:** Recovered **+90 held-out tests** on Set F (`1,287 -> 1,377 / 1,785`, `72.10% -> 77.14%`; `chtrie` `66.4% -> 92.8%`, `kd3` `31.9% -> 41.4%`) with **0 Cargo test regressions** and byte-identical original sources. Controlled injected-defect trials on isolated copies of passing repos achieved **`3 / 3` (`100.0%`)** detection.
3. **Performance Speedup Without Weakening Contracts:** Across frozen real-repository Set B (`188` C functions, 9 repos), v1.5 cut wall-clock time by **`71.4%`** (`918.83s -> 262.88s`, **`3.50x`** cold `--jobs 4`, strictly faster on **9 / 9** repos) and pure SMT solver time by **`42.9%`** (`24.55s -> 14.02s`). Across Real Set A (`52` fns), wall time dropped **`75.0%`** cold (`244.06s -> 60.94s`, **`4.00x`**) and **`97.6%`** warm cached (`5.93s`, **`41.16x`**). Across Synthetic Set E (`26` fns), wall time dropped **`4.06x`** cold (`461.62s -> 113.74s`) and **`530.6x`** warm (`0.87s`), with pure SMT solver time reduced **`62.1%`** (`23.84s -> 9.04s`).
4. **Extended Formal Verification Coverage (Set G — 18 Synthetic Functions):** Bounded `realloc`/`__rust_realloc`, `bounded_ownership` (`Box<T>`/`Option<Box<T>>` with mandatory leak checking), same-allocation pointer subtraction, and deterministic `bounded_stream_io` (`std::io::Cursor<&[u8]>`) lifted formal proof coverage from **`2 / 18` (`11.11%`, `5/18` GT)** on frozen v1.4 to **`11 / 18` (`61.11%`) proved and `18 / 18` (`100.0%`) exact ground truth** on v1.5 (`0` false proofs).
5. **Independent Verification & Soundness Integrity:** **`18 / 18`** adversarial soundness probes pass, **`358 / 358`** regression tests pass (`0` failures, `0` errors, `0` skips), and **`0` false proofs** occur across every real and synthetic benchmark set.

---

## 2. Literature Grounding & Positioning

v1.5 synthesizes insights from peer-reviewed venues (ASE, ICSE, FSE, OOPSLA, CCS, USENIX Security, SIGMETRICS):
- **C-to-Rust Transpilation & Refactoring:** C2Rust (syntactic unsafe translation), Laertes (OOPSLA '21), CROWN (ICSE '23), Syzygy ('24), C2SaferRust (FSE '25), RustMap ('25), and SACTOR ('25) show that idiomatic LLM-assisted Rust transpilation routinely passes small unit suites while introducing subtle semantic divergence in heap lifecycles, binary parsers, and stateful containers.
- **Differential & Formal Verification:** RustAssure (ASE '25) and VERT (ASE '25) demonstrate the value of symbolic/formal verification on scoped contracts, while *Re-Testing LLM-Based C-to-Rust Translations* ('26) highlights that unit-test parity misses whole-library semantic errors.
- **High-Coverage Fuzzing Standards:** OSS-Fuzz, FuzzBench (ESEC/FSE '21), Magma (SIGMETRICS '21), and LibAFL (CCS '22) establish immutable deduplicated corpora, sanitizer-backed C oracles, and exact `llvm-cov` line/branch measurement as mandatory empirical standards.

---

## 3. Set F: Real-World Differential Fuzzing Benchmark (Strictly Separate from Synthetic Suites)

All 7 repositories use original C compiled with `-fsanitize=address,undefined -fsanitize-coverage=trace-pc-guard -fprofile-instr-generate -fcoverage-mapping` as behavioral oracle against the frozen Rust crate wrapped via `std::panic::catch_unwind` in a C-ABI `staticlib`.

| Repository | Source Origin | C Line Cov (Exact `llvm-cov`) | Branch Cov | Frozen Tests | Baseline Pass | Post-Repair Pass | Mismatches (Base) | Rust Mem/Panic | Eval (s) | Verdict (`formally_proved`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`bzip2`** | OSS-Fuzz flagship codec (1.0.6) | **`92.90%`** (`1989/2141`) | `76.24%` | `400` | `400/400` (`100.0%`) | `400/400` (`100.0%`) | `0` | `0` | `1.0628` | `PASS_UNPROVED` (`false`) |
| **`xxhash`** | OSS-Fuzz & FuzzBench (v0.8.3) | **`90.28%`** (`1115/1235`) | `62.28%` | `250` | `250/250` (`100.0%`) | `250/250` (`100.0%`) | `0` | `0` | `0.0139` | `PASS_UNPROVED` (`false`) |
| **`quadtree`** | Real 2D spatial heap tree | **`93.90%`** (`200/213`) | `76.79%` | `250` | `250/250` (`100.0%`) | `250/250` (`100.0%`) | `0` | `0` | `0.0121` | `PASS_UNPROVED` (`false`) |
| **`kd3`** | Real 3D k-d tree spatial search | **`100.00%`** (`221/221`) | `79.07%` | `251` | `80/251` (`31.87%`) | **`104/251` (`41.43%`)** | `171` | `0` | `0.0182` | `MISMATCH` (`false`) |
| **`rect_pack_h`** | Real 2D bin-packing library | **`97.78%`** (`176/180`) | `94.87%` | `250` | `114/250` (`45.60%`) | `114/250` (`45.60%`) | `136` | `0` | `0.0168` | `MISMATCH` (`false`) |
| **`chtrie`** | Real coordinate hash trie | **`89.89%`** (`80/89`) | `89.36%` | `250` | `166/250` (`66.40%`) | **`232/250` (`92.80%`)** | `84` | `0` | `0.0124` | `MISMATCH` (`false`) |
| **`lib2bit`** | Real UCSC `.2bit` binary parser | **`87.76%`** (`459/523`) | `64.78%` | `134` | `27/134` (`20.15%`) | `27/134` (`20.15%`) | `107` | `0` | `0.0257` | `MISMATCH` (`false`) |
| **TOTAL (7 Repos)** | **7 / 7 `>= 80%` line coverage** | **`92.13%`** (`4240/4602`) | **`73.92%`** | **`1,785`** | **`1,287/1,785` (`72.10%`)** | **`1,377/1,785` (`77.14%`, `+90`)** | **`498`** | **`0`** | **`1.1619`** | **`0 / 7` formally proved** |

### Real-World Bugs Uncovered on 100%-Cargo-Test-Passing Crates & Repair Analysis
- **`chtrie` (`21/21` Cargo tests):** `Chtrie::chtrie_del` runs `prev = current.take()` without restoring `prev` into `head`, erasing the hash bucket chain on non-head deletion or misses. Offline repair (`deterministic_linked_list_cursor`) lifted pass rate from **`66.4%` to `92.8%` (+66 tests)** with `21/21` Cargo tests intact. The remaining 18/250 diffs stem from a real upstream C bug (`chtrie.c:82` sets `tr->etab[h] = NULL` instead of `p->next` on head delete).
- **`kd3` (`87/87` Cargo tests):** `KdTree::search_space` calls `iter.rewind()` without clearing `iter.data`, leaking stale points across reused iterators. Offline repair (`deterministic_iterator_clear_reset`) lifted pass rate from **`31.9%` to `41.4%` (+24 tests)** with `87/87` Cargo tests intact; remaining diffs come from secondary k-d split-tie divergences.
- **`rect_pack_h` (`33/33` Cargo tests):** `Packer::pack` omits dynamic bin-tree growth (`grow_right`/`grow_down`) and pre-allocates full `(max_w, max_h)` pages, yielding divergent placement coordinates (requires full algorithmic rewrite).
- **`lib2bit` (`37/37` Cargo tests):** `twobit_chrom_list_read` hallucinated big-endian NUL-terminated strings plus an extra `mask_offset` field, rejecting valid little-endian UCSC `.2bit` files (its own LLM-written unit tests tested the hallucinated wire format).
- **Controlled Injected-Defect Validation (Isolated Copies, Separate from Unmodified Metrics):** `3 / 3` (`100.0%`) detected: `inj_xxhash_seed_mix` (`195/250` mismatches in `9.3 ms`), `inj_quadtree_length_inc` (`218/250` in `17.8 ms`), and `inj_bzip2_crc_xor` (`255/400` in `1.0619 s`).
- **DeepSeek Repair Status:** Full DeepSeek transport, non-test prompt extraction, schema validation, and 3-gate acceptance/rejection are implemented in `automatch/fuzz_repair.py` and verified deterministically in `tests/test_fuzz_deepseek_repair_v15.py` and Probe P18. Because `DEEPSEEK_API_KEY` is unset in this offline evaluation environment, no live API calls were fabricated.

---

## 4. Controlled Formal Verification & Performance Evaluation (`v1.4` vs. `v1.5`)

### 4.1 Frozen Real-Repository Formal Benchmarks (Sets A & B)

| Real Set | Version / Mode | Proved / Total | Cov % | Diff | Unk | False Proofs | Solver (s) | Wall (s) | Speedup vs `v1.4` |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Set A (Real 3-Repo)** | `v1.4` (serial) | `11/52` | `21.15%` | `2` | `39` | `0` | `8.43` | `244.06` | `1.00x` |
| **Set A (Real 3-Repo)** | **`v1.5` Cold (`--jobs 4`)** | **`11/52`** | **`21.15%`** | `2` | `39` | **`0`** | **`5.04`** (`-40.3%`) | **`60.94`** | **`4.00x`** (`-75.0%`) |
| **Set A (Real 3-Repo)** | **`v1.5` Warm (`--proof-cache`)** | **`11/52`** | **`21.15%`** | `2` | `39` | **`0`** | `5.04`* (`0.00` live) | **`5.93`** | **`41.16x`** (`-97.6%`) |
| **Set B (Real 9-Repo)** | `v1.4` (serial) | `26/188` | `13.83%` | `3` | `159` | `0` | `24.55` | `918.83` | `1.00x` |
| **Set B (Real 9-Repo)** | **`v1.5` Cold (`--jobs 4`)** | **`26/188`** | **`13.83%`** | `3` | `159` | **`0`** | **`14.02`** (`-42.9%`) | **`262.88`** | **`3.50x`** (`-71.4%`) |

Per-repository Set B cold speedups (all 9/9 strictly faster, 0 regressions, 0 false proofs): `kd3` `196.65s -> 44.00s` (`4.47x`, `9/26`, `30` SMT branches pruned), `quadtree` `409.91s -> 105.95s` (`3.87x`, `8/29`), `rubiksolver` `152.75s -> 49.65s` (`3.08x`, `3/39`), `csyncmers` `29.30s -> 9.69s` (`3.02x`, `2/5`), `lib2bit` `46.92s -> 16.64s` (`2.82x`, `2/22`), `bzip2` `61.93s -> 24.79s` (`2.50x`, `1/43`), `libvcd` `0.99s -> 0.49s` (`2.02x`, `0/8`), `rect_pack_h` `19.89s -> 11.37s` (`1.75x`, `1/12`), `chtrie` `0.49s -> 0.30s` (`1.63x`, `0/4`).

### 4.2 Synthetic Formal Suites (Frozen Sets C, D, E + New Extended Set G)

| Synthetic Suite | Version / Mode | Proved / Total | Cov % | GT Match | False Proofs | Solver (s) | Wall (s) | Speedup |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Set C (v1.2, 23 fns)** | `v1.4` → **`v1.5` Cold / Warm** | `15/23` → **`15/23`** | `65.22%` | `23/23` | `0` | `1.64` → **`0.81`** (`-50.5%`) | `136.82` → **`54.22` / `0.39`** | **`2.52x` / `350.8x`** |
| **Set D (v1.3, 27 fns)** | `v1.4` → **`v1.5` Cold / Warm** | `17/27` → **`17/27`** | `62.96%` | `26/27` | `0` | `5.08` → **`2.52`** (`-50.3%`) | `253.90` → **`91.17` / `1.56`** | **`2.78x` / `162.8x`** |
| **Set E (v1.4, 26 fns)** | `v1.4` → **`v1.5` Cold / Warm** | `17/26` → **`17/26`** | `65.38%` | `26/26` | `0` | `23.84` → **`9.04`** (`-62.1%`) | `461.62` → **`113.74` / `0.87`** | **`4.06x` / `530.6x`** |
| **Set G (v1.5, 18 fns)** | `v1.4` (frozen baseline) | `2/18` | `11.11%` | `5/18` | `0` | `0.21` | `34.72` | — |
| **Set G (v1.5, 18 fns)** | **`v1.5` Cold (`--jobs 1`)** | **`11/18`** | **`61.11%`** | **`18/18`** | **`0`** | `0.75` | `56.24` | `1.00x` (vs `j1`) |
| **Set G (v1.5, 18 fns)** | **`v1.5` Cold (`--jobs 4`)** | **`11/18`** | **`61.11%`** | **`18/18`** | **`0`** | `0.67` | **`14.20`** | **`3.96x`** (vs `j1`) |
| **Set G (v1.5, 18 fns)** | **`v1.5` Warm (`--proof-cache`)** | **`11/18`** | **`61.11%`** | **`18/18`** | **`0`** | `0.67`* (`0.00` live) | **`0.05`** | **`1,124.8x`** (vs `j1`) |

\*On warm cache hits, `solver_seconds` in raw JSON preserves the cached check's original cold-run solver duration for auditability; live `cvc5` execution on cache hits is `0.00s`.

---

## 5. Soundness Audit, Full Regression Suite & Archived Deliverables

- **Executable Adversarial Soundness Audit:** **18 / 18** probes PASSED (`soundness_audit_v15.json`, including new v1.5 probes P15–P18 verifying fuzz/proof separation & C-UB isolation, 1-byte `ProofCache` invalidation, `realloc` UAF & `Box` leak rejection, and DeepSeek repair tamper/unproved-gate rejection).
- **Full Regression Suite:** **358 / 358** tests PASSED (`0` failures, `0` errors, `0` skips; `regression-final.log`).
- **Standalone Distribution:** `c2rust_verifier.py` (`166` embedded files, `2,116,039` bytes, SHA-256 `f7f6e960c22496c966ae0380e2408aae85d1097e2cc433460b95a159bb582ef6`), verified via `--check` and `--check-env`.
- **Archived Machine-Readable Artifacts (`evidence/v1.5/`):**
  - `evidence/v1.5/diff_fuzz_benchmark_v15.json` & `evidence/v1.5/set_f_real_diff_fuzz_v15.csv`
  - `evidence/v1.5/evaluation_summary_v15.json`, `evidence/v1.5/perf_ablation_v15.json`, & `evidence/v1.5/v14_vs_v15_comparison.csv`
  - `evidence/v1.5/soundness_audit_v15.json` & `evidence/v1.5/regression-final.log`
  - Publication PDF: `docs/Verifier-Report.pdf`
