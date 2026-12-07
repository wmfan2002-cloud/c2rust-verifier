# C2Rust Equivalence Verifier (v1.7)

Research-grade **fuzzing-driven verification, fail-closed executable C-oracle unit-test adjudication, dependency-coupled automated repair, and SMT-assisted formal equivalence checking** for real-world C-to-Rust transpilation, built on ASan/UBSan SanitizerCoverage C oracles, LLVM IR, and `cvc5`.

> **Soundness Principle**: `PROVED_SCOPED`, `DIFFERENT`, `UNKNOWN`, and `DIFFERENTIAL_FUZZ_PASS_UNPROVED` are strictly distinct. Passing differential fuzzing **never** claims formal equivalence (`formally_proved: false`). Original frozen C and Rust trees (including `#[cfg(test)]`) are never mutated (`original_sources_unchanged: true`). LLM outputs never count as formal proof and are strictly isolated behind executable C-oracle, unit-test, differential-fuzz, and SMT acceptance gates.

---

## Architecture & How to Use It

![C2Rust Equivalence Verifier v1.7 Architecture and Usage Guide](docs/architecture-diagram.svg)

*(See [`docs/Architecture.md`](docs/Architecture.md) for module-level details and [`docs/Verifier-Report.pdf`](docs/Verifier-Report.pdf) for the full 4-page evaluation report.)*

---

## Key Results (v1.7 Equal-Budget Real-World Evaluation)

Evaluated on fresh, sealed, SHA-256-disjoint held-out fuzz evaluation corpora (`overlap_count == 0`, RNG seeds `0x51A1D701` / `0xE7A17702`) across **6 unsolved real-world repositories** (`95.84%` mean exact `llvm-cov` C line coverage) under identical LLM budgets (`DeepSeek-Flash`, `12` LLM calls, `360,000` tokens/repo):

| Repository | C Line / Branch Cov | 1. Baseline | 2. Offline Verifier | 3. Direct LLM (Eq-Budget) | 4. Verifier v1.7 | Delta vs. Base / Off / Dir | v1.6 Pass Rate | Cargo Tests (Pass/Adj/Fail) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`csyncmers`** | `100.00% / 100.00%` | `87/206` (`42.23%`) | `87/206` (`42.23%`) | `87/206` (`42.23%`) | **`206/206` (`100.00%`)** | **`+119` / `+119` / `+119`** | `39.44%` | `44 / 1 / 0` |
| **`kd3`** | `95.93% / 75.19%` | `98/236` (`41.53%`) | `110/236` (`46.61%`) | `98/236` (`41.53%`) | **`236/236` (`100.00%`)** | **`+138` / `+126` / `+138`** | `51.71%` | `87 / 0 / 0` |
| **`lib2bit`** | `87.76% / 64.53%` | `31/226` (`13.72%`) | `31/226` (`13.72%`) | `31/226` (`13.72%`) | **`226/226` (`100.00%`)** | **`+195` / `+195` / `+195`** | `14.35%` | `37 / 0 / 0` |
| **`inih`** *(OSS-Fuzz)* | `98.81% / 85.11%` | `151/234` (`64.53%`) | `151/234` (`64.53%`) | `234/234` (`100.00%`) | **`234/234` (`100.00%`)** | **`+83` / `+83` / `+0`** | *(new)* | `10 / 0 / 0` |
| **`rect_pack_h`** | `97.78% / 94.87%` | `106/236` (`44.92%`) | `106/236` (`44.92%`) | `106/236` (`44.92%`) | **`130/236` (`55.08%`)** | **`+24` / `+24` / `+24`** | `42.92%` | `32 / 1 / 0` |
| **`libvcd`** | `94.74% / 82.67%` | `7/220` (`3.18%`) | `7/220` (`3.18%`) | `7/220` (`3.18%`) | **`42/220` (`19.09%`)** | **`+35` / `+35` / `+35`** | `12.84%` | `65 / 1 / 0` |
| **Total (6 Repos)** | **`95.84% / 83.73%`** | **`480/1,358` (`35.35%`)** | **`492/1,358` (`36.23%`)** | **`563/1,358` (`41.46%`)** | **`1,074/1,358` (`79.09%`)** | **`+594` / `+582` / `+511`** | **`32.62%` (5-core)** | **`275 / 3 / 0`** |

- **v1.6 → v1.7 Jump**: **`32.62%` (`368/1,128`) → `79.09%` (`1,074/1,358`, `+46.47 pp`, `2.42×`)** across all 6 repos (**`74.73%`** / `840/1,124` on the 5 shared v1.6 core repos); **6/6** repos improved and **4/6** reached **100.00%**.
- **Token Efficiency**: Verifier v1.7 spent **`1,092.3` tokens/recovered test** (`648,831` tokens, est. \$0.5833 → `+594` tests) vs. Direct LLM's **`6,381.8` tokens/recovered test** (`529,689` tokens, est. \$0.4341 → `+83` tests, improving only `1/6` repos) — **5.84× more token-efficient**.
- **Verification & Hygiene**: **20/20** adversarial soundness probes pass (`docs/Soundness-Audit.md`), **369/369** regression tests pass across **50 modules** (`0` failures, `0` skips), **0** Rust memory/panic violations, and **0** credential leaks.

---

## Generalization, Ablation & Independent Audit Study (Frozen v1.7 Baseline)

To evaluate whether v1.7 generalizes to genuinely unseen real-world C codebases and isolate each verifier mechanism's causal contribution, **Frozen v1.7 (`ba2f48f`)** was evaluated untouched across six pillars on fresh, SHA-256-disjoint corpora (`overlap_count == 0`, `--no-cache`, `>= 80%` `llvm-cov` C line coverage, `formally_proved: false`). Full report: [`docs/v1.7-Generalization-and-Ablation-Study.md`](docs/v1.7-Generalization-and-Ablation-Study.md) | [`docs/v1.7-Generalization-and-Ablation-Study.pdf`](docs/v1.7-Generalization-and-Ablation-Study.pdf) | [`evidence/v1.7-generalization/`](evidence/v1.7-generalization/evidence_sha256_manifest.json).

- **17 Genuinely Unseen Real-World Repositories (`54` Screened, `3,266` Sealed Holdout Tests, Matched `8`-Call / `240k`-Token / `480s` Budget)**:
  - **Frozen Verifier v1.7**: **`79.73%`** micro / **`80.24%`** macro (`2,604/3,266`, `+5.08%`, `20.05%` of baseline failures repaired, `3/17` solved, `7/17` improved, **`0` regressions**, **`1,653,056` tokens** — `10.0%` fewer tokens than Direct LLM).
  - **Matched-Budget Baselines**: Baseline `74.65%` (`2,438/3,266`), Offline Verifier `74.65%`, Direct LLM `74.62%` (`2` regressions, `1,835,830` tokens), Fluorine-Style Fuzz-Feedback LLM `75.87%` (`2,478/3,266`, `1,832,959` tokens — v1.7 repaired `4.15x` more unseen failures).
- **Independent ASan+UBSan C-Oracle Audit (`6/6`, `100.0%` Precision)**: Standalone C oracle drivers confirmed all `3` original v1.7 adjudicated unit tests (`csyncmers`, `rect_pack_h`, `libvcd`) plus `3` newly discovered conflicts on unseen repositories (`rbtree_c`, `expr_c`) with `0` false positives.
- **Controlled 10-Repository Ablation (`1,746` Fresh Sealed Holdout Tests)**: Full v1.7 (`72.34%`, `781.5k` tokens, `3,329.1s`) outperformed `-Cpl` (`60.14%`, `-12.20%`), `-SBFL` (`62.60%`, `-9.74%`, `+49.7%` tokens), `-Adj` (`62.66%`, `-9.68%`), and Fluorine-Style (`60.48%`, `-11.86%`, `+88.4%` tokens, `+31.3%` time).
- **Residual Failure Prototype (`G1+G2+G3`, Kept Isolated from Frozen v1.7)**: Lifted `rect_pack_h` from `63.22%` to `98.35%` (`+35.12%`) and `mjson` from `92.82%` to `93.78%`, while regressing `libvcd` (`23.61%` to `14.35%`) via blanket non-failing callee-cap dilution — documenting why G1+G3 should be paired with coverage-gated context expansion rather than uniform widening.

---

## Core Capabilities

1. **Fail-Closed Executable ASan/UBSan C-Oracle Unit-Test Adjudicator** (`automatch/test_adjudicator.py`): Synthesizes statically audited C probes calling the real C repository symbol, executes them under `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all`, confirms genuine C-oracle contradictions (`C_ACTUAL != RUST_TEST_EXPECTED` and `C_ACTUAL == PATCHED_RUST_ACTUAL`), and excludes confirmed conflicts solely via `cargo test -- --exact --skip <path>` without mutating `#[cfg(test)]`.
2. **Call-Graph Localization & Dependency-Coupled Repair** (`automatch/fuzz_localize.py`, `automatch/fuzz_repair.py`): Combines per-test Rust LLVM Ochiai SBFL, partial-agreement scoring, failing-input clustering, and cross-file C/Rust call graphs to escalate from Tier 1 (function + direct callees) to Tier 2 (`dependency_coupled_cluster`, 2–5 functions) with atomic-bundle + per-file + single-hunk evaluation and multi-stage progression.
3. **Repository-Level Differential Fuzzing** (`automatch/diff_fuzz.py`, `automatch/fuzz_corpus.py`, `automatch/vendor/sancov_fuzzer.c`): Portable SanitizerCoverage + ASan/UBSan C-oracle fuzzer with SHA-256 disjoint validation/holdout splits (`overlap_count == 0`) and exact target-filtered `llvm-cov` line & branch coverage (`>= 80%`).
4. **Parallel, Cached, SMT-Assisted Formal Verification** (`automatch/pipeline.py`, `automatch/vendor/`): Call-graph DAG-wave parallelization (`--jobs N`), SHA-256 persistent `ProofCache`, incremental `cvc5` `pre` stack, bounded UNSAT path pruning, adaptive timeouts, C-string/byte-slice contracts, bounded heap-graph & `realloc`/`Box` ownership checks, deterministic `Cursor` stream I/O, and unbounded `QF_ABV` array-loop induction.

---

## Repository Structure

| Path | Purpose |
| :--- | :--- |
| [`automatch/`](automatch/README.md) | Core verifier package (differential fuzzing, SBFL localization, C-oracle adjudicator, coupled repair, SMT backend) |
| [`benchmarks/`](benchmarks/v15-fuzz-repos/manifest.json) | Real-world fuzzing harnesses & upstream seed corpora (`v15-fuzz-repos/`) plus formal SMT benchmark suites (`v12`–`v15`) |
| [`docs/`](docs/Verifier-Report.md) | Current v1.7 [Evaluation Report (MD)](docs/Verifier-Report.md), [Publication Report (PDF)](docs/Verifier-Report.pdf), [Generalization & Ablation Study (MD)](docs/v1.7-Generalization-and-Ablation-Study.md) / [(PDF)](docs/v1.7-Generalization-and-Ablation-Study.pdf), [v1.0 → v1.7 Upgrade Report](docs/v1.7-Upgrade-and-Verification-Report.md), [Architecture](docs/Architecture.md), and [Soundness Audit](docs/Soundness-Audit.md) |
| [`evidence/`](evidence/README.md) | Curated, path-sanitized machine-readable evaluation JSON/CSV artifacts (`v1.7-generalization/`, `v1.7/`, `v1.6/`, `v1.5/`) |
| [`examples/`](examples/) | Minimal self-contained C/Rust fixtures for integration and CLI self-tests |
| [`scripts/`](scripts/) | Reproducible evaluation, soundness audit (`P01–P20`), OSS-Fuzz prep, report consolidation, PDF generation, and distribution build scripts |
| [`tests/`](tests/) | Complete 50-module regression & soundness unit test suite (`369` tests) |
| [`c2rust_verifier.py`](c2rust_verifier.py) | Standalone single-file distribution built verbatim from source via `scripts/build_distribution.py` |
| [`CHANGELOG.md`](CHANGELOG.md) | Version history from `v1.1.0` through `v1.7.0` |

---

## Setup & Reproduction

Requires Python 3.11+ (3.12 tested), `cvc5==1.3.1`, Clang (with `llvm-profdata`/`llvm-cov` and ASan/UBSan), and Rust/Cargo.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install cvc5==1.3.1

# 1. Run complete 50-module regression suite (369 tests, 0 skips)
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

# 4. Run formal SMT verification (parallel + proof cache + adaptive timeout stack)
.venv/bin/python -m automatch.pipeline --project example \
  --c-root /path/to/c --rust-root /path/to/rust-crate \
  --out /path/to/fresh-results --max-checks 120 --timeout 60 \
  --jobs 4 --proof-cache --adaptive-timeout \
  --compositional --advanced-memory --pbt-prefilter \
  --unbounded-induction --export-verus

# 5. Verify standalone distribution & reproduce publication PDF from archived evidence
.venv/bin/python scripts/build_distribution.py --out c2rust_verifier.py --check
python3 scripts/generate_v17_pdf.py docs/Verifier-Report.pdf
```
