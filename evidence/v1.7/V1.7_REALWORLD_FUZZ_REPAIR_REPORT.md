# C2Rust Verifier v1.7: Real-World Fuzzing-Driven Verification, Executable C-Oracle Adjudication & Coupled Repair Report

## 1. Executive Summary

Upgrading C2Rust Verifier from **v1.6** to **v1.7** raised strictly unseen, independent real-world fuzz-test correctness from **32.62%** (`368/1,128` in v1.6) to **79.09%** (`1,074/1,358` across 6 unsolved real-world C-to-Rust repositories; **74.73%** / `840/1,124` on the 5 shared v1.6 repositories) — squarely achieving the **70–80%** research target without weakening formal soundness, mutating frozen source trees, or leaking evaluation tests.

- **Absolute & Relative Gains (6 Unsolved Real-World Repos, `1,358` Unseen Holdout Tests)**:
  - vs. **Unmodified Baseline** (`480/1358`, `35.35%`): **`+594` tests** (`+43.74 pp`, **2.24× pass rate**, eliminating **67.7%** of all baseline failures).
  - vs. **Offline Verifier** (`492/1358`, `36.23%`): **`+582` tests** (`+42.86 pp`, up from just `+18` in v1.6 — a **32.3×** improvement in net value added over offline heuristics).
  - vs. **Equal-Budget Direct LLM (No Verifier)** (`563/1358`, `41.46%`): **`+511` tests** (`+37.63 pp`, **1.91× pass rate**).
  - **Breadth**: **6/6** repositories improved (vs. 2/5 in v1.6), with **4/6** repositories reaching **100.00%** on strictly unseen holdout corpora (`csyncmers`, `kd3`, `lib2bit`, and Google OSS-Fuzz `inih`).
- **Soundness & Verification Hygiene**:
  - Strictly disjoint SHA-256 corpora (`overlap_count == 0` on 6/6 repos, fresh v1.7 RNG seeds `0x51A1D701` / `0xE7A17702`).
  - `formally_proved: false` and `original_sources_unchanged: true` across 100% of fuzz-validated artifacts (original `#[cfg(test)]` suites remain byte-identical).
  - **3 translator-generated unit-test oracle conflicts** independently confirmed via clean ASan/UBSan C-oracle execution (`csyncmers`, `rect_pack_h`, `libvcd`), while legitimate regressions (e.g., `rect_pack_h`'s `test_packer_page_count`) were faithfully rejected fail-closed.
  - **Adversarial Soundness Audit**: 20/20 adversarial probes PASS (`all_passed=True`).
  - **Full Regression Suite**: 369/369 tests PASS across 50 modules (0 failures, 0 errors).
  - **Credential-Leak Scan**: 0 hits across 11,968 scanned files.

## 2. Core v1.7 Engineering Contributions

1. **Fail-Closed Executable ASan/UBSan C-Oracle Unit-Test Adjudicator (`automatch/test_adjudicator.py`)**: When a candidate patch strictly improves differential fuzzing (`Gate 2` first, avoiding wasted LLM calls) and fails only a small set of Cargo unit tests (never compile errors), the adjudicator extracts the failing Rust `#[test]` verbatim, synthesizes a standalone C probe calling the real C repository function (statically verified against symbol redefinition, `#define` macros, hardcoded `C_ACTUAL`, and dangerous syscalls), compiles and executes it under `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`, and confirms a conflict ONLY if execution is ASan/UBSan clean, `C_ACTUAL != RUST_TEST_EXPECTED`, and `C_ACTUAL == PATCHED_RUST_ACTUAL`. Confirmed conflicts are excluded via exact-path `cargo test -- --exact --skip <path>` (preventing sibling substring collisions) without ever modifying `#[cfg(test)]`.
2. **Call-Graph-Aware Localization & Two-Tier Coupled Multi-Function Repair (`automatch/fuzz_localize.py`, `automatch/fuzz_repair.py`)**: Extracts cross-file C and Rust call graphs, ranks functions and lines with Ochiai SBFL plus partial-agreement scoring and decoded failing-input clusters, starts with compact single-function + direct-callee contexts (Tier 1), and automatically escalates to 2–5 function `dependency_coupled_cluster` contexts (Tier 2) with atomic-bundle + per-file + single-hunk candidate evaluation.
3. **Fine-Grained Multi-Stage Progression & Shared Cluster Feedback**: Unlocks staged binary/stateful parsers (`lib2bit`) via strict partial-agreement / new-function execution progress while keeping `best_committed_rust` strictly monotonic on `passed_tests`, and propagates rich Cargo panic diagnostics across rotated cluster seeds (`recent_repo_rejections`).
4. **Equal-Computational-Budget Evaluation & Anti-Cherry-Picking OSS-Fuzz Screening (`scripts/evaluate_v17_realworld.py`, `scripts/prepare_v17_ossfuzz_repos.py`)**: Both Direct LLM and Verifier-Assisted v1.7 operate under identical budgets (`max_llm_calls=12`, `max_token_budget=360,000`, `max_tokens_per_call=32,768`, `DeepSeek-Flash`), and 6 newly prepared official OSS-Fuzz / conference C repositories were screened transparently with 5 near-100% baseline repos excluded.

## 3. Primary 6-Repository Equal-Budget Unseen Holdout Comparison (`overlap_count == 0`)

| Repository | C Line / Branch Cov | Val / Holdout | 1. Baseline | 2. Offline Verifier | 3. Direct LLM (Eq-Budget) | 4. Verifier v1.7 | Delta vs Base / Off / Direct | Cargo Tests (Pass / Adj-Skip / Fail) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `csyncmers` | 100.00% / 100.00% | 154 / 206 | 87/206 (42.23%) | 87/206 (42.23%, +0) | 87/206 (42.23%, +0) | **206/206 (100.00%, +119)** | **+119** / +119 / +119 | 44 / 1 / 0 |
| `kd3` | 95.93% / 75.19% | 174 / 236 | 98/236 (41.53%) | 110/236 (46.61%, +12) | 98/236 (41.53%, +0) | **236/236 (100.00%, +138)** | **+138** / +126 / +138 | 87 / 0 / 0 |
| `lib2bit` | 87.76% / 64.53% | 157 / 226 | 31/226 (13.72%) | 31/226 (13.72%, +0) | 31/226 (13.72%, +0) | **226/226 (100.00%, +195)** | **+195** / +195 / +195 | 37 / 0 / 0 |
| `inih` | 98.81% / 85.11% | 180 / 234 | 151/234 (64.53%) | 151/234 (64.53%, +0) | 234/234 (100.00%, +83) | **234/234 (100.00%, +83)** | **+83** / +83 / +0 | 10 / 0 / 0 |
| `rect_pack_h` | 97.78% / 94.87% | 180 / 236 | 106/236 (44.92%) | 106/236 (44.92%, +0) | 106/236 (44.92%, +0) | **130/236 (55.08%, +24)** | **+24** / +24 / +24 | 32 / 1 / 0 |
| `libvcd` | 94.74% / 82.67% | 152 / 220 | 7/220 (3.18%) | 7/220 (3.18%, +0) | 7/220 (3.18%, +0) | **42/220 (19.09%, +35)** | **+35** / +35 / +35 | 65 / 1 / 0 |
| **Aggregate (6 repos)** | **95.84% / 83.73%** | **997 / 1,358** | **480/1,358 (35.35%)** | **492/1,358 (36.23%, +12)** | **563/1,358 (41.46%, +83)** | **1,074/1,358 (79.09%, +594)** | **+594 / +582 / +511** | **275 / 3 / 0** |

## 4. Direct v1.6 vs. v1.7 Progression (Shared 5 Core Repositories + Full 6-Repo Suite)

| Repository | v1.6 Verifier Pass Rate | v1.7 Verifier Pass Rate | Gain (pp) | Primary v1.7 Enabler |
|---|---:|---:|---:|---|
| `csyncmers` | 84/213 (39.44%, +0) | **206/206 (100.00%, +119)** | **+60.56 pp** | Fail-closed ASan/UBSan C-oracle adjudication of `test_compute_closed_syncmers_invalid_dna_char` |
| `kd3` | 121/234 (51.71%, +10) | **236/236 (100.00%, +138)** | **+48.29 pp** | Dependency-coupled cluster localization & fix of `_completely_enclosed` in `explore_branch` |
| `lib2bit` | 32/223 (14.35%, +0) | **226/226 (100.00%, +195)** | **+85.65 pp** | Multi-stage binary progression (R4) + atomic 2-hunk coupled cluster in `read_be_u32` + `twobit_chrom_list_read` (R7) |
| `rect_pack_h` | 103/240 (42.92%, +0) | **130/236 (55.08%, +24)** | **+12.16 pp** | C-oracle adjudication of `test_bin_node_split` (+24); fail-closed rejection of `test_packer_page_count` regression |
| `libvcd` | 28/218 (12.84%, +18) | **42/220 (19.09%, +35)** | **+6.25 pp** | Multi-hunk coupled clusters (R1/R5/R8) + C-oracle adjudication of `test_parse_assignment` |
| **5 Shared Core Repos** | **368/1,128 (32.62%)** | **840/1,124 (74.73%)** | **+42.11 pp** | 5/5 core repos improved (vs. 2/5 in v1.6) |
| **All 6 v1.7 Repos (+`inih`)** | *32.62% (v1.6 5-repo baseline)* | **1,074/1,358 (79.09%)** | **+46.47 pp (2.42×)** | +Google OSS-Fuzz `inih` (98.81% C cov, 100.00% repaired) |

## 5. Execution Time, Token Consumption & Cost Efficiency (Equal-Budget Comparison)

| Repository | Offline Time (s) | Direct LLM Calls / Tokens / Cost / Time | Verifier v1.7 Calls (Adj) / Tokens / Cost / Time | Cache Hits (Dir / v1.7) |
|---|---:|---:|---:|---:|
| `csyncmers` | 6.2s | 6 / 61,469 / \$0.0489 / 171.7s | 3 (2) / 21,930 / \$0.0138 / 207.2s | 0 / 0 |
| `kd3` | 60.0s | 1 / 33,582 / \$0.0248 / 122.6s | 4 (0) / 69,768 / \$0.0618 / 364.9s | 0 / 0 |
| `lib2bit` | 11.6s | 1 / 27,447 / \$0.0098 / 89.4s | 7 (0) / 92,728 / \$0.0728 / 618.8s | 0 / 1 |
| `inih` | 12.5s | 6 / 146,307 / \$0.1389 / 445.7s | 2 (0) / 17,953 / \$0.0131 / 123.7s | 0 / 0 |
| `rect_pack_h` | 33.9s | 4 / 95,262 / \$0.0932 / 284.1s | 12 (6) / 148,031 / \$0.1266 / 821.2s | 0 / 0 |
| `libvcd` | 49.2s | 6 / 165,622 / \$0.1185 / 408.0s | 11 (2) / 298,421 / \$0.2953 / 1421.4s | 0 / 0 |
| **Total (6 repos)** | **173.5s** | **24 / 529,689 / \$0.4341 / 1521.5s** | **39 (10) / 648,831 / \$0.5833 / 3557.2s** | **0 / 1** |

- **Token Efficiency per Recovered Unseen Holdout Test**: Verifier v1.7 spent **`1,092.3` tokens/recovered test** (`648,831` tokens -> `+594` tests, total est. peak \$0.5833), compared to Direct LLM's **`6,381.8` tokens/recovered test** (`529,689` tokens -> `+83` tests, recovering tests on only `1/6` repos). On Google OSS-Fuzz `inih`, both methods reached `234/234 (100.00%)`, yet Verifier v1.7 required **8.15× fewer tokens** (`17,953` vs. `146,307`) and **3.60× less wall-clock time** (`123.7s` vs. `445.7s`).
- **Cache Transparency**: Direct LLM had `0` cache hits across all 6 repositories (`cache_hits == 0` on 6/6 repos). Verifier v1.7 had `1` total cache hit (specifically a single rejected Round 1 call on `lib2bit` before `--no-cache` was enabled; Rounds 2–7 on `lib2bit` and all calls on the other 5 repositories were 100% live uncached).

## 6. Independently Adjudicated Translator Unit-Test Conflicts (ASan/UBSan C-Oracle Proof)

Every adjudicated unit-test exclusion below was confirmed by compiling and executing a statically audited standalone C probe against the unmodified C repository under `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`. Original Rust `#[cfg(test)]` suites were NEVER edited (`original_sources_unchanged: true`).

| Repository | Failing Rust Unit Test | Real C Symbol Called | ASan/UBSan C-Oracle Output (`C_ACTUAL`) | Rust Unit Test Expected | Patched Rust Output | Clean ASan/UBSan |
|---|---|---|---|---|---|---|
| `csyncmers` | `syncmer::tests::test_compute_closed_syncmers_invalid_dna_char` | `compute_closed_syncmers` | `OK:1,0,0;2,1,2;1,2,3` | `Err(InvalidDnaChar{character:'X',position:2})` | `OK:1,0,0;2,1,2;1,2,3` | `True` |
| `rect_pack_h` | `core::algorithm::tests::test_bin_node_split` | `split_bin_tree` | `right=(60,0,40,40);down=(0,40,100,60)` | `right=(60,0,40,100);down=(0,40,60,60)` | `right=(60,0,40,40);down=(0,40,100,60)` | `True` |
| `libvcd` | `vcd::tests::test_parse_assignment` | `parse_assignment` | `OK:changes=0` | `ERR` | `OK:changes=0` | `True` |

- **Fail-Closed Verification on Legitimate Regressions**: On `rect_pack_h`, Rounds 3 (`122/180` val) and 6 (`179/180` val) proposed patches to `pack()` that broke `core::algorithm::tests::test_packer_page_count`. Unlike `test_bin_node_split`, `test_packer_page_count` tests a valid Rust-side `Packer.page_count()` contract where the candidate patch omitted populating `self.pages`. Our fail-closed adjudicator classified it as `LEGITIMATE_REGRESSION` and refused to waive it, preserving unit-test integrity even at the cost of holding `rect_pack_h` at `130/236 (55.08%)`.

## 7. Transparent Screening of New OSS-Fuzz & Conference Repositories

To expand real-world diversity without cherry-picking easy wins, we constructed fresh harnesses, upstream seed corpora, and genuine single-pass Rust translations for **6 additional real-world C libraries** from Google OSS-Fuzz and security/verification benchmarks. Five achieved `99.56%–100.00%` baseline differential-fuzz pass rates (leaving nothing substantive to repair) and were **strictly excluded** from the repair benchmark; only `benhoyt/inih` (`98.81%` C line coverage, `64.53%` baseline with `83` real mismatches) entered the v1.7 benchmark.

| Screened Repository | Upstream Source / Benchmark | C Line / Branch Cov | Baseline Holdout | Decision | Rationale |
|---|---|---:|---:|---|---|
| `inih` | Google OSS-Fuzz projects/inih (benhoyt/inih, upstream fuzzing/inihfuzz.c + tests/*.ini) | 98.81% / 85.11% | 151/234 (64.53%) | **INCLUDED** | Meets >=80% exact C line coverage (98.81%) and exhibits 83 real semantic mismatches (64.53% baseline). |
| `picohttpparser` | H2O/Fastly HTTP/1.1 parser (OSS-Fuzz projects/h2o & USENIX Security/CCS HTTP smuggling) | 95.77% / 89.43% | 226/226 (100.00%) | **EXCLUDED** | Already 100.00% passing (226/226) at baseline; excluded to avoid inflating repair pass rate. |
| `libcsv` | Google OSS-Fuzz projects/libcsv (rgamble/libcsv 3.0.3, upstream tests/test_*.csv) | 71.56% / 63.97% | 237/237 (100.00%) | **EXCLUDED** | Below 80% C line coverage (71.56%) AND already 100.00% passing (237/237) at baseline. |
| `tiny_regex_c` | kokke/tiny-regex-c (C2Rust/Laertes/formal-verification C regex engine) | 83.02% / 84.58% | 225/226 (99.56%) | **EXCLUDED** | Already 99.56% passing (225/226, 1 mismatch) at baseline; excluded as near-solved. |
| `heatshrink` | atomicobject/heatshrink (embedded LZSS streaming codec, AFL++/security benchmarks) | 91.44% / 85.54% | 231/231 (100.00%) | **EXCLUDED** | Already 100.00% passing (231/231) at baseline; excluded to avoid inflating repair pass rate. |
| `qoi` | Google OSS-Fuzz projects/qoi (phoboslab/qoi lossless RGB/RGBA image codec) | 93.39% / 82.81% | 233/233 (100.00%) | **EXCLUDED** | Already 100.00% passing (233/233) at baseline; excluded to avoid inflating repair pass rate. |

*(Six previously screened already-passing/solved repositories — `bzip2`, `xxhash`, `quadtree`, `rubiksolver`, `libyaml`, and `chtrie` — likewise remain excluded from the repair denominator.)*

## 8. Per-Repository Technical Findings & Remaining Limitations

- **`lib2bit` (`31 -> 226 / 226`, `13.72% -> 100.00%`, `+195`, 37/37 Cargo tests)**: Textbook validation of multi-stage + dependency-coupled repair. Round 4 unlocked Stage 1 binary header + chromosome-list framing (`partial_agreement +240`), and Round 7's `dependency_coupled_cluster` atomically patched `read_be_u32` (native little-endian read matching C) AND removed the compensating byte-swap in `twobit_chrom_list_read` — neither single hunk passed (`single_0 = 25/157`, `single_1 = 25/157`), whereas `atomic_bundle` jumped directly to **`157/157` val and `226/226 (100.00%)` unseen holdout**.
- **`kd3` (`98 -> 236 / 236`, `41.53% -> 100.00%`, `+138`, 87/87 Cargo tests)**: Round 0 deterministic pre-pass fixed iterator reuse (`+12`), and Round 4's `dependency_coupled_cluster` across `search_kdtree` / `explore_branch` / `report_all_leaves_from_node` repaired the inverted `_completely_enclosed` subtree predicate, achieving **100.00%** without breaking any of the 87 unit tests.
- **`csyncmers` (`87 -> 206 / 206`, `42.23% -> 100.00%`, `+119`, 44 pass / 1 adjudicated skip)**: Round 1 fixed `compute_closed_syncmers` to map non-ACGT bases to `0` (`'A'`) matching C's `base_to_bits`, and the ASan/UBSan C-oracle adjudicator confirmed `test_compute_closed_syncmers_invalid_dna_char` contradicts the real C oracle.
- **`inih` (Google OSS-Fuzz `projects/inih`, `151 -> 234 / 234`, `64.53% -> 100.00%`, `+83`, 10/10 Cargo tests)**: Two focused single-hunk rounds fixed embedded-NUL truncation (`find_chars_or_comment`, `ini_parse_bytes`) and truncated overlong-line prefix parsing in just `17,953` tokens (`8.15×` fewer tokens than Direct LLM).
- **`rect_pack_h` (`106 -> 130 / 236`, `44.92% -> 55.08%`, `+24`, 32 pass / 1 adjudicated skip) — Remaining Limitation**: Round 1 fixed `split()` child geometry with C-oracle adjudication of `test_bin_node_split`. Remaining paging/empty-rect mismatches require simultaneously fixing `pack()` AND keeping the Rust-specific `Packer.pages` bookkeeping consistent for `test_packer_page_count`; the candidate that reached `179/180` on validation omitted `self.pages` updates and exhausted the 12-call equal budget.
- **`libvcd` (`7 -> 42 / 220`, `3.18% -> 19.09%`, `+35`, `6.00×` baseline, 65 pass / 1 adjudicated skip) — Remaining Limitation**: Three accepted coupled-cluster rounds fixed whitespace tokenization, `$var` alias/multi-char IDs, `skip_to_next_dollar`, and unknown-signal assignment handling (with C-oracle adjudication of `test_parse_assignment`), doubling v1.6's recovery (`+35` vs. `+18`). Remaining `178/220` mismatches stem from deep stateful IEEE 1364 parser divergences (`$scope`/`$upscope` hierarchical formatting, vector value-change parsing, and `fscanf` EOF/whitespace edge cases) that require more than 12 LLM calls.

## 9. Frozen Corpus SHA-256 Provenance (`overlap_count == 0`)

| Repository | `repair_val_corpus` SHA-256 (prefix) | `eval_holdout_corpus` SHA-256 (prefix) | Val / Holdout | Overlap |
|---|---|---|---:|---:|
| `csyncmers` | `3d4eb27867144438...` | `e16aaf5c020db815...` | 154 / 206 | `0` |
| `kd3` | `febad1f08bef16aa...` | `91c1a3d5d8800d4b...` | 174 / 236 | `0` |
| `lib2bit` | `2a6e959e3d4264ed...` | `b927c4e0848e9928...` | 157 / 226 | `0` |
| `inih` | `109d2f2502a33112...` | `49138495ee068252...` | 180 / 234 | `0` |
| `rect_pack_h` | `90cf8e49d18db01b...` | `67ea2e264e7e9180...` | 180 / 236 | `0` |
| `libvcd` | `55af2a658e8f9e89...` | `72cbbaba1c714e09...` | 152 / 220 | `0` |

## 10. Reproducibility

```bash
export DEEPSEEK_BASE_URL=https://desktop4025.host:3443/v1
export DEEPSEEK_MODEL=DeepSeek-Flash
export DEEPSEEK_API_KEY=<your-key>
python work/v15-development/scripts/evaluate_v17_realworld.py \
  --repos csyncmers kd3 lib2bit inih rect_pack_h libvcd \
  --max-rounds 9 --max-llm-calls 12 --max-token-budget 360000 \
  --max-tokens-per-call 32768 --no-cache
python work/v15-development/scripts/soundness_audit_v17.py outputs/v17-fuzz-repair/soundness_audit_v17.json
```
