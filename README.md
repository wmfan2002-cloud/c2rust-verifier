# C2Rust Verifier (v1.5)

Version 1.5 research release — **Fuzzing-First, SMT-Assisted Differential Verification and Gated Repair for Real-World C-to-Rust Transpilation** using ASan/UBSan SanitizerCoverage C oracles, LLVM IR, and `cvc5`.

`PROVED_SCOPED`, `DIFFERENT`, `UNKNOWN`, and `DIFFERENTIAL_FUZZ_PASS_UNPROVED` remain strictly distinct. Passing differential fuzzing **never** produces a formal equivalence proof (`formally_proved: false`). Individual function proofs do not establish whole-repository equivalence. Optional DeepSeek assistance remains strictly isolated behind formal, fuzz, and regression acceptance gates and never counts as formal evidence.

## What's New in v1.5

See [V1.5.md](V1.5.md), [V1.5_TECHNICAL_DESIGN.md](V1.5_TECHNICAL_DESIGN.md), and [V1.5_SOUNDNESS_AUDIT.md](V1.5_SOUNDNESS_AUDIT.md) for full release notes, technical architecture, and the 18-probe adversarial soundness audit.

1. **Repository-Level Differential Fuzzing (`>= 80%` Exact C Line Coverage, Set F)**:
   - Portable SanitizerCoverage (`trace-pc-guard`) + ASan/UBSan mutational fuzzer and 4-way differential evaluator (`automatch/vendor/sancov_fuzzer.c`, `automatch/fuzz_corpus.py`, `automatch/diff_fuzz.py`) using the original C implementation as behavioral oracle against a `std::panic::catch_unwind`-wrapped Rust `staticlib`.
   - Evaluates SHA-256 deduplicated, immutable held-out corpora with exact target-filtered `llvm-cov` line & branch coverage (`92.13%` aggregate C line coverage across 7 real repositories including OSS-Fuzz/FuzzBench `bzip2` and `xxhash`, exposing **498 genuine semantic mismatches** across 4 LLM-transpiled crates passing **178/178** Cargo unit tests).
2. **High-Performance Verification Stack (`3.5x–4.06x` Cold Speedup, `41x–1,125x` Warm Cached)**:
   - Call-graph DAG-wave parallelization (`--jobs N`) preserving deterministic order and strict callee-before-caller summary registration barriers.
   - SHA-256 content-addressed persistent proof cache (`--proof-cache`, `--proof-cache-dir`) keyed on C/Rust source trees, contracts, flags, callee `summary_id`s, checker digests, and tool versions; preserves compositional summaries across warm runs and invalidates on any 1-byte change.
   - Per-project locked shared `CARGO_TARGET_DIR`, incremental `cvc5` `pre` stack reuse, sound 25 ms bounded UNSAT path pruning (`-40%` to `-62%` pure SMT solver time), and complexity-aware adaptive SMT timeouts (`--adaptive-timeout`).
3. **Extended Heap, Ownership, Pointer-Difference & Deterministic Stream-I/O Verification (Set G)**:
   - Sound bounded `realloc` / `__rust_realloc` with explicit use-after-realloc detection (`use_after_free`) and fail-closed `realloc(p, 0)`.
   - `bounded_ownership` (`Box<T>`, `Option<Box<T>>`, internal `malloc`/`calloc`/`realloc`/`free` lifecycles) enforcing `check_no_heap_leak=True`.
   - Same-allocation pointer subtraction (`sub (ptrtoint p2), (ptrtoint p1)` strictly within a single allocation; cross-allocation fails closed).
   - `bounded_stream_io` (`std::io::Cursor<&[u8]>` and `(&[u8], &mut usize)` with optional mutable output slice) proving return code, cursor position, EOF, and written bytes across symbolic inputs and initial positions.
4. **Fuzzing-First, SMT-Assisted & DeepSeek-Ready Gated Repair (`automatch/fuzz_repair.py`)**:
   - Runs strictly on isolated sandbox copies (never mutating original C or Rust trees); rejects patches outside non-test library source; enforces `cargo test --offline` zero-regression, frozen held-out differential fuzz zero-regression with strict pass-count gain, and formal SMT `PROVED_SCOPED` whenever a formal contract applies.
   - Autonomous offline repair recovered **+90 held-out tests** on Set F (`chtrie` `66.4% -> 92.8%`, `kd3` `31.9% -> 41.4%`) with zero Cargo test regressions.

## Setup and Usage

Requires Python 3.11+ (3.12 tested), `cvc5==1.3.1`, Clang (with `llvm-profdata`/`llvm-cov` for differential fuzzing), and Rust/Cargo.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install cvc5==1.3.1

# Formal SMT verification with v1.5 parallel + cache + adaptive timeout stack
.venv/bin/python -m automatch.pipeline --project example \
  --c-root /path/to/c --rust-root /path/to/rust-crate \
  --out /path/to/fresh-results --max-checks 120 --timeout 60 \
  --jobs 4 --proof-cache --adaptive-timeout \
  --compositional --advanced-memory --pbt-prefilter \
  --unbounded-induction --export-verus

# Optional: run fuzzing-first repository-level differential fuzzing stage first
.venv/bin/python -m automatch.pipeline --project bzip2 \
  --c-root /path/to/bzip2/c --rust-root /path/to/bzip2/rust \
  --fuzz-harness benchmarks/v15-fuzz-repos/bzip2 --fuzz-iters 4000 \
  --out /path/to/bzip2-v15-results --jobs 4 --proof-cache
```

## Controlled Quantitative Evaluation (`v1.4` vs. `v1.5`)

Real-repository benchmarks (Sets A, B, F) and synthetic suites (Sets C, D, E, G) are strictly separated and evaluated under identical frozen denominators (`k=3, rounds=1, permutations=2, timeout=60s, loop_bound=16`; `memory_max_elements=1` on Sets A–D; `3/3` on Set E; `0` false proofs everywhere):

### 1. Real-Repository Differential Fuzzing (Set F — 7 Frozen Real Repos, `>= 80%` C Line Coverage)

| Repository | C Line Cov | Branch Cov | Frozen Tests | Baseline Pass | Post-Repair Pass | Mismatches (Base) | Eval (s) | Verdict (`formally_proved`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`bzip2`** (OSS-Fuzz) | `92.90%` (`1989/2141`) | `76.24%` | `400` | `400/400` (`100.0%`) | `400/400` (`100.0%`) | `0` | `1.063` | `DIFFERENTIAL_FUZZ_PASS_UNPROVED` (`false`) |
| **`xxhash`** (OSS-Fuzz) | `90.28%` (`1115/1235`) | `62.28%` | `250` | `250/250` (`100.0%`) | `250/250` (`100.0%`) | `0` | `0.014` | `DIFFERENTIAL_FUZZ_PASS_UNPROVED` (`false`) |
| **`quadtree`** | `93.90%` (`200/213`) | `76.79%` | `250` | `250/250` (`100.0%`) | `250/250` (`100.0%`) | `0` | `0.012` | `DIFFERENTIAL_FUZZ_PASS_UNPROVED` (`false`) |
| **`kd3`** (87/87 Cargo) | `100.00%` (`221/221`) | `79.07%` | `251` | `80/251` (`31.9%`) | **`104/251` (`41.4%`, `+24`)** | `171` | `0.018` | `DIFFERENTIAL_FUZZ_MISMATCH` (`false`) |
| **`rect_pack_h`** (33/33) | `97.78%` (`176/180`) | `94.87%` | `250` | `114/250` (`45.6%`) | `114/250` (`45.6%`) | `136` | `0.017` | `DIFFERENTIAL_FUZZ_MISMATCH` (`false`) |
| **`chtrie`** (21/21 Cargo) | `89.89%` (`80/89`) | `89.36%` | `250` | `166/250` (`66.4%`) | **`232/250` (`92.8%`, `+66`)** | `84` | `0.012` | `DIFFERENTIAL_FUZZ_MISMATCH` (`false`) |
| **`lib2bit`** (37/37 Cargo) | `87.76%` (`459/523`) | `64.78%` | `134` | `27/134` (`20.2%`) | `27/134` (`20.2%`) | `107` | `0.026` | `DIFFERENTIAL_FUZZ_MISMATCH` (`false`) |
| **Total (7 Real Repos)** | **`92.13%` (`4240/4602`)** | **`73.92%`** | **`1,785`** | **`1,287/1,785` (`72.10%`)** | **`1,377/1,785` (`77.14%`, `+90`)** | **`498`** | **`1.162`** | **`0/7` Formal Proof (by design)** |

### 2. Formal SMT Verification & Performance Ablation (`v1.4` Serial vs. `v1.5` Cold `--jobs 4` vs. Warm `--proof-cache`)

| Benchmark Set | Kind | Proved (`v1.4` → `v1.5`) | False Proofs | Solver Time (`v1.4` → `v1.5`) | Wall Time `v1.4` | Wall `v1.5` Cold (`--jobs 4`) | Wall `v1.5` Warm Cache |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Set A (Real 3-Repo, 52 fns)** | Real | `11/52` → **`11/52`** | `0` | `8.43s` → **`5.04s` (`-40.3%`)** | `244.06s` | **`60.94s` (`4.00x`)** | **`5.93s` (`41.2x`)** |
| **Set B (Real 9-Repo, 188 fns)** | Real | `26/188` → **`26/188`** | `0` | `24.55s` → **`14.02s` (`-42.9%`)** | `918.83s` | **`262.88s` (`3.50x`)** | — |
| **Set C (v1.2 Suite, 23 fns)** | Synth | `15/23` → **`15/23`** (`23/23` GT) | `0` | `1.64s` → **`0.81s` (`-50.5%`)** | `136.82s` | **`54.22s` (`2.52x`)** | **`0.39s` (`350.8x`)** |
| **Set D (v1.3 Suite, 27 fns)** | Synth | `17/27` → **`17/27`** (`26/27` GT) | `0` | `5.08s` → **`2.52s` (`-50.3%`)** | `253.90s` | **`91.17s` (`2.78x`)** | **`1.56s` (`162.8x`)** |
| **Set E (v1.4 Suite, 26 fns)** | Synth | `17/26` → **`17/26`** (`26/26` GT) | `0` | `23.84s` → **`9.04s` (`-62.1%`)** | `461.62s` | **`113.74s` (`4.06x`)** | **`0.87s` (`530.6x`)** |
| **Set G (v1.5 Ext., 18 fns)** | Synth | `2/18` → **`11/18` (`18/18` GT)** | `0` | `0.21s` → `0.67s` (11 proved) | `56.24s`* (`j1`) | **`14.20s` (`3.96x`)** | **`0.05s` (`1,125x`)** |

\*Set G speedup compares `v1.5 --jobs 1` (`56.24s`) against `--jobs 4` (`14.20s`) and `--proof-cache` (`0.05s`), because frozen `v1.4` (`34.72s`) cannot verify 15 of the 18 Set G contracts.

## Reproduce Tests, Soundness Audit, Fuzz Benchmarks, and Formal Evaluation

```sh
# 1. Run complete regression & v1.5 test suite (358 tests, 0 skips)
.venv/bin/python -m unittest discover -s tests -v

# 2. Run 18-probe executable adversarial soundness audit
.venv/bin/python scripts/soundness_audit_v15.py

# 3. Run Set F real-world differential fuzzing (>=80% C line coverage) + offline repair + injected trials
.venv/bin/python scripts/benchmark_diff_fuzz_v15.py --out /path/to/fuzz-out

# 4. Run controlled v1.4 vs v1.5 formal evaluation & performance ablation (Sets A-E & G)
.venv/bin/python scripts/evaluate_v15.py --jobs 4 --out /path/to/eval-out

# 5. Verify standalone single-file distribution (v1.5.0)
.venv/bin/python scripts/build_distribution.py --out c2rust_verifier.py --check
.venv/bin/python c2rust_verifier.py --check-env
```
