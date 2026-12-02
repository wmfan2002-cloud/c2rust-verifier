# C2Rust Equivalence Verifier (v1.7)

Version 1.7 research release — **Real-World Fuzzing-Driven C-to-Rust Verification, Executable ASan/UBSan C-Oracle Unit-Test Adjudication, Dependency-Coupled Multi-Function Repair, and SMT-Assisted Formal Equivalence Checking** using SanitizerCoverage C oracles, LLVM IR, and `cvc5`.

`PROVED_SCOPED`, `DIFFERENT`, `UNKNOWN`, and `DIFFERENTIAL_FUZZ_PASS_UNPROVED` remain strictly distinct. Passing differential fuzzing **never** produces a formal equivalence proof (`formally_proved: false`). Original frozen C and Rust trees (including `#[cfg(test)]`) remain SHA-256 byte-identical (`original_sources_unchanged: true`). Optional LLM assistance remains strictly isolated behind executable C-oracle, fuzz, unit-test, and formal SMT acceptance gates and never counts as formal evidence.

## What's New in v1.7

See [V1.7.md](V1.7.md), [docs/Verifier-Report.md](docs/Verifier-Report.md), and [docs/Verifier-Report.pdf](docs/Verifier-Report.pdf) for full release notes, equal-budget evaluation results, and the 20-probe adversarial soundness audit (see [V1.5.md](V1.5.md) and [docs/v1.6/](docs/v1.6/) for prior formal SMT & v1.6 baseline releases).

1. **Fail-Closed Executable ASan/UBSan C-Oracle Unit-Test Adjudicator (`automatch/test_adjudicator.py`)**:
   - Detects and independently adjudicates translator-generated Rust unit tests that contradict the original C semantics without weakening Gate 1 or mutating `#[cfg(test)]`.
   - Synthesizes a statically verified standalone C probe calling the real C repository symbol, compiles and executes it under `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`, and skips confirmed conflicts strictly via exact-path `cargo test -- --exact --skip <path>`.
   - Independently confirmed **3 C-oracle conflicts** (`csyncmers`, `rect_pack_h`, `libvcd`) while fail-closed rejecting legitimate regressions (`rect_pack_h`'s `test_packer_page_count` even at `179/180` validation pass).
2. **Call-Graph Localization & Dependency-Coupled Multi-Function Repair (`automatch/fuzz_localize.py`, `automatch/fuzz_repair.py`)**:
   - Extracts cross-file C and Rust call graphs, ranks suspects with Rust LLVM (`-C instrument-coverage`) Ochiai SBFL + partial-agreement scoring + decoded failing-input clusters, and escalates from compact single-function + direct-callee subtasks (Tier 1) to 2–5 function `dependency_coupled_cluster` repair (Tier 2) with atomic-bundle + per-file + single-hunk evaluation and fine-grained multi-stage progression.
   - Repaired coupled multi-function defects in `lib2bit` (`31 -> 226/226 = 100.00%`, atomic 2-hunk endianness cluster) and `kd3` (`98 -> 236/236 = 100.00%`, inverted subtree predicate cluster) with zero unit-test regressions.
3. **Equal-Budget Real-World Evaluation & Transparent OSS-Fuzz Screening (`scripts/evaluate_v17_realworld.py`, `scripts/prepare_v17_ossfuzz_repos.py`)**:
   - Screened 6 newly built official OSS-Fuzz / security-conference C repositories (`inih`, `picohttpparser`, `libcsv`, `tiny_regex_c`, `heatshrink`, `qoi`); strictly excluded the 5 repos already at `99.56%–100.00%` baseline and added Google OSS-Fuzz `benhoyt/inih` (`98.81%` exact `llvm-cov` C line cov, `64.53%` baseline -> `100.00%` repaired in `8.15×` fewer tokens than Equal-Budget Direct LLM).
4. **Full Soundness & Zero-Regression Preservation**:
   - **20/20** adversarial soundness probes pass (`scripts/soundness_audit_v17.py`, adding P20 fail-closed C-oracle adjudication audit).
   - **369/369** regression tests pass across all **50 test modules** (`0` failures, `0` errors, `0` skips).
   - All v1.5 formal SMT capabilities (DAG-wave `--jobs N`, SHA-256 `ProofCache`, incremental `cvc5`, `realloc`/`Box` ownership, `Cursor` stream I/O, C-string/heap-graph contracts, unbounded QF_ABV induction) remain fully intact.

## Controlled Equal-Budget Real-World Evaluation (`v1.6` → `v1.7`)

Evaluated on fresh, sealed, SHA-256-disjoint held-out fuzz evaluation corpora (`overlap_count == 0`, RNG seeds `0x51A1D701` / `0xE7A17702`) across **6 unsolved real-world repositories** (`95.84%` mean exact `llvm-cov` C line coverage) under identical LLM budgets (`DeepSeek-Flash`, `max_llm_calls=12`, `max_token_budget=360,000`, `max_tokens_per_call=32,768`):

| Repository | C Line / Branch Cov | 1. Baseline | 2. Offline Verifier | 3. Direct LLM (Eq-Budget) | 4. Verifier v1.7 | Delta vs. Base / Off / Dir | v1.6 Pass Rate | Cargo Tests (Pass/Adj/Fail) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`csyncmers`** | `100.00% / 100.00%` | `87/206` (`42.23%`) | `87/206` (`42.23%`) | `87/206` (`42.23%`) | **`206/206` (`100.00%`)** | **`+119` / `+119` / `+119`** | `39.44%` | `44 / 1 / 0` |
| **`kd3`** | `95.93% / 75.19%` | `98/236` (`41.53%`) | `110/236` (`46.61%`) | `98/236` (`41.53%`) | **`236/236` (`100.00%`)** | **`+138` / `+126` / `+138`** | `51.71%` | `87 / 0 / 0` |
| **`lib2bit`** | `87.76% / 64.53%` | `31/226` (`13.72%`) | `31/226` (`13.72%`) | `31/226` (`13.72%`) | **`226/226` (`100.00%`)** | **`+195` / `+195` / `+195`** | `14.35%` | `37 / 0 / 0` |
| **`inih`** *(OSS-Fuzz)* | `98.81% / 85.11%` | `151/234` (`64.53%`) | `151/234` (`64.53%`) | `234/234` (`100.00%`) | **`234/234` (`100.00%`)** | **`+83` / `+83` / `+0`** | *(new)* | `10 / 0 / 0` |
| **`rect_pack_h`** | `97.78% / 94.87%` | `106/236` (`44.92%`) | `106/236` (`44.92%`) | `106/236` (`44.92%`) | **`130/236` (`55.08%`)** | **`+24` / `+24` / `+24`** | `42.92%` | `32 / 1 / 0` |
| **`libvcd`** | `94.74% / 82.67%` | `7/220` (`3.18%`) | `7/220` (`3.18%`) | `7/220` (`3.18%`) | **`42/220` (`19.09%`)** | **`+35` / `+35` / `+35`** | `12.84%` | `65 / 1 / 0` |
| **Total (6 Repos)** | **`95.84% / 83.73%`** | **`480/1,358` (`35.35%`)** | **`492/1,358` (`36.23%`)** | **`563/1,358` (`41.46%`)** | **`1,074/1,358` (`79.09%`)** | **`+594` / `+582` / `+511`** | **`32.62%` (5-core)** | **`275 / 3 / 0`** |

- **5 Shared Core v1.6 Repos**: **`32.62%` (`368/1,128`) → `74.73%` (`840/1,124`, `+42.11 pp`)**; **5/5** improved (vs. 2/5 in v1.6).
- **Token Efficiency**: Verifier v1.7 spent **`1,092.3` tokens/recovered test** (`648,831` tokens, est. \$0.5833 -> `+594` tests) vs. Direct LLM's **`6,381.8` tokens/recovered test** (`529,689` tokens, est. \$0.4341 -> `+83` tests, improving only `1/6` repos) — **5.84× more token-efficient**.

## Setup & Reproduction

Requires Python 3.11+ (3.12 tested), `cvc5==1.3.1`, Clang (with `llvm-profdata`/`llvm-cov` and ASan/UBSan), and Rust/Cargo.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install cvc5==1.3.1

# 1. Run complete regression suite (369 tests across 50 modules, 0 skips)
PYTHONPATH=.:tests .venv/bin/python -m unittest discover -s tests -v

# 2. Run 20-probe executable adversarial soundness audit (P01-P20)
.venv/bin/python scripts/soundness_audit_v17.py

# 3. Run equal-budget v1.7 real-world differential fuzzing & automated repair evaluation
export DEEPSEEK_BASE_URL=https://desktop4025.host:3443/v1
export DEEPSEEK_MODEL=DeepSeek-Flash
export DEEPSEEK_API_KEY=<your-key>
.venv/bin/python scripts/evaluate_v17_realworld.py \
  --repos csyncmers kd3 lib2bit inih rect_pack_h libvcd \
  --max-rounds 9 --max-llm-calls 12 --max-token-budget 360000 \
  --max-tokens-per-call 32768 --no-cache

# 4. Run formal SMT verification (v1.5 parallel + cache + adaptive timeout stack)
.venv/bin/python -m automatch.pipeline --project example \
  --c-root /path/to/c --rust-root /path/to/rust-crate \
  --out /path/to/fresh-results --max-checks 120 --timeout 60 \
  --jobs 4 --proof-cache --adaptive-timeout \
  --compositional --advanced-memory --pbt-prefilter \
  --unbounded-induction --export-verus

# 5. Verify standalone single-file distribution (v1.7.0)
.venv/bin/python scripts/build_distribution.py --out c2rust_verifier.py --check
.venv/bin/python c2rust_verifier.py --check-env
```
