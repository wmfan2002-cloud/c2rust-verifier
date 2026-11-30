# C2Rust Verifier (v1.4)

Version 1.4 research release — **Sound C-String/Byte-Slice Contracts, Tiered PBT + Unbounded `QF_ABV` Loop Induction, and Counterexample-Guided Iterative Repair** over original C and Rust sources using LLVM IR and `cvc5`.

`PROVED_SCOPED`, `DIFFERENT`, and `UNKNOWN` remain strictly distinct. Individual function proofs do not establish whole-repository equivalence. Optional DeepSeek assistance remains available for matching, diagnosis, and isolated repair, and AI suggestions never count as formal verification evidence.

## What's New in v1.4

Inspired by our comparative study of **RustAssure** (Bai & Palit, ASE 2025) and **VERT** (Yang et al., ASE 2025), v1.4 introduces four strictly sound verification and repair upgrades while preserving 100% of v1.0–v1.3 baselines. See [V1.4.md](V1.4.md), [V1.4_TECHNICAL_DESIGN.md](V1.4_TECHNICAL_DESIGN.md), and [V1.4_SOUNDNESS_AUDIT.md](V1.4_SOUNDNESS_AUDIT.md) for complete architecture, benchmark, and soundness documentation.

1. **Bounded C-String & Mutable/Nullable Byte-Slice Contracts (`bounded_c_string_slice`)**:
   - Verifies C `const char*` / `char*` / `void*` ↔ Rust `&str` / `&[u8]` / `&mut [u8]` / `Option<&mut [u8]>` / `Vec<u8>` across explicit length and nullable topologies (`len_0..max_length`, `null_byte_*`, `null_scalar_*`).
   - Supports mixed scalar out-parameters (`u8next`), `Option<T>` ↔ `-1` sentinel returns (`brotli_parse_int`), interior `const char*` offset returns ↔ `&str`/`&[u8]` subslices (`scan_decimal`), and sound bounded C `string.h` builtins (`@strlen`, `@strcmp`, `@strncmp`, `@memcmp`, `@strchr`, `@memchr`, `@tolower`, `@toupper`) plus bounded symbolic-length `memcpy`/`memmove`/`memset` and LLVM 21 `llvm.experimental.memset.pattern`.
   - Enforces NUL-termination and ASCII UTF-8 preconditions (`<= 0x7F`) in both `cvc5` SMT queries and inline self-verifying Rust adapters; unterminated strings or non-ASCII violations fail closed as `UNKNOWN`.
2. **Tiered Verification, Unbounded `QF_ABV` Loop Induction & Verus Obligation Export**:
   - **Tier-1 Safety-Gated Native PBT Pre-Filter (`--pbt-prefilter`)**: Runs ONLY AFTER `memory-safety.smt2` / `definedness.smt2` is formally proved `unsat`, so C undefined behavior (`use_after_free`, `double_free`, `uninitialized_read`, signed overflow) is never misclassified as `DIFFERENT`. Every PBT divergence writes `query-witness.smt2` and is independently confirmed `sat` in `cvc5`, cutting Set E solver time by **45.1%** (`43.40s → 23.84s`) with 100% identical verdicts.
   - **Automated Unbounded `QF_ABV` Relational Loop Induction (`--unbounded-induction`)**: Automatically upgrades read-only single-array loops (`ht_hashkey`, `libtree_is_sorted`, `unbounded_xor`) from bounded extents to unbounded 64-bit array lengths (up to `9.22 × 10^18` bytes / `1.15 × 10^18` `i64` elements) via 3 independently replayed `unsat` `cvc5` `QF_ABV` queries (`induction-base.smt2`, `induction-step.smt2`, `induction-post.smt2`) + native ctypes validation on lengths `0..64`, failing closed on signed overflow UB (`add nsw`).
   - **Automatic Verus Proof-Obligation Export (`--export-verus`)**: Emits `verus_obligation.rs` + `verus-obligation.json` explicitly tagged `UNVERIFIED_PROOF_OBLIGATION_SCAFFOLD` (`changes_verdict: false`) whenever a function hits `loop_bound_cutoff`.
3. **Counterexample-Guided Iterative Repair & Deterministic `rustc` Diagnostic Repair**:
   - Multi-round counterexample-guided repair (`--repair-rounds`, default 3) accumulating SMT counterexamples across rounds, promoting strictly improving partial patches, and adding deterministic `spurious_guard_unwrap` and `paired_operator_flip` patch families alongside strict fixed-contract proof + frozen C-oracle + `cargo test` + full `repository_recheck` acceptance gates.
   - Span-scoped `rustc` diagnostic repair (`automatch/rustc_repair.py`) parsing modern `rustc` multiline `help:` diffs for mismatched delimiters, `E0384` missing `mut`, and `E0308` trailing semicolon / borrow / deref / cast mismatches (**5/5** real `rustc` cases auto-repaired and compiled cleanly).
4. **LLVM 21 Sound IR Hardening**:
   - Exact LLVM LangRef deferred-poison dataflow through `select` and `phi` (proving Clang 21 speculative `add nuw nsw` discarded by `select`, e.g. `u8fold`, while failing closed whenever poison reaches `ret`, `br`, `switch`, `store`, `load`, `div`, or `call`).
   - Sound diverging panic-`invoke` block handling (treating `invoke ... to label %U unwind label %T` where both targets end in `unreachable` as safety obligations proved infeasible in `memory-safety.smt2`), `freeze` under guaranteed non-poison, and 2D/1D fixed-array GEPs.

## Setup and Offline Verification

Requires Python 3.11+ (3.12 tested), `cvc5==1.3.1`, Clang, and Rust/Cargo. Populate Cargo's dependency cache before offline builds.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install cvc5==1.3.1
.venv/bin/python -m automatch.pipeline --project example \
  --c-root /path/to/c --rust-root /path/to/rust-crate \
  --out /path/to/fresh-results --max-checks 120 --timeout 60 \
  --compositional --advanced-memory --pbt-prefilter \
  --unbounded-induction --export-verus
```

Use `--no-pbt-prefilter`, `--no-unbounded-induction`, `--no-export-verus`, `--no-compositional`, or `--no-advanced-memory` to run controlled ablations. Use a new output directory outside both input trees.

## Controlled Quantitative Evaluation (`v1.0` vs. `v1.2` vs. `v1.3` vs. `v1.4`)

Real-repository and synthetic benchmarks are strictly separated and evaluated under identical per-set budgets (`k=3, rounds=1, permutations=2, timeout=60s, loop_bound=16`; `memory_max_elements=1` on frozen Sets A–D; `memory_max_elements=3, buffer_max_length=3` on Set E):

| Benchmark Set | Denominator | `v1.0` | `v1.2` | `v1.3` | **`v1.4`** | False Proofs (`v1.0` / `v1.2` / `v1.3` / `v1.4`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Set A (Real 3-Repo)** (`chtrie`, `kd3`, `lib2bit`) | 52 C fns | `7/52` (`13.5%`) | `11/52` (`21.2%`) | `11/52` (`21.2%`) | **`11/52` (`21.2%`)** (`-12.3%` solver time) | `0 / 0 / 0 / 0` |
| **Set B (Real 9-Repo Corpus)** | 188 C fns | `12/188` (`6.4%`) | `22/188` (`11.7%`) | `26/188` (`13.8%`) | **`26/188` (`13.8%`)** (`0` reg., `34` PBT hits) | `0 / 0 / 0 / 0` |
| **Set C (Synthetic Frozen v1.2 Suite)** | 23 C fns | `7/23`* (`30.4%`) | `15/23` (`65.2%`) | `15/23` (`65.2%`) | **`15/23` (`65.2%`)** (`23/23` exact GT) | **`2 / 0 / 0 / 0`** |
| **Set D (Synthetic Frozen v1.3 Suite)** | 27 C fns | `1/27`* (`3.7%`) | `6/27`* (`22.2%`) | `17/27` (`63.0%`) | **`17/27` (`63.0%`)** (`26/27` GT) | **`1 / 1 / 0 / 0`** |
| **Set E (Cross-Paper RustAssure + VERT)** | 26 C fns | `5/26` (`19.2%`) | `5/26` (`19.2%`) | `7/26` (`26.9%`) | **`17/26` (`65.4%`; `26/26` exact GT)** | `0 / 0 / 0 / 0` |

## Reproduce Tests, Benchmarks, and Soundness Audit

```sh
# Run complete regression and v1.4 test suite (346 tests)
.venv/bin/python -m unittest discover -s tests -v

# Run 14-probe executable adversarial soundness audit
.venv/bin/python scripts/soundness_audit_v14.py

# Run controlled v1.0 vs v1.2 vs v1.3 vs v1.4 benchmark evaluation + PBT ablation
.venv/bin/python scripts/evaluate_v14.py --sets set_e set_d set_c set_b --pbt-ablation

# Run v1.3 vs v1.4 iterative repair and rustc diagnostic repair benchmark
.venv/bin/python scripts/benchmark_repair_v14.py

# Verify standalone single-file distribution (v1.4.0)
.venv/bin/python scripts/build_distribution.py --out c2rust_verifier.py --check
.venv/bin/python c2rust_verifier.py --check-env
```
