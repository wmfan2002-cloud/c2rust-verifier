# C-to-Rust Equivalence Verifier (v1.2)

Version 1.2.0

**Done by Luqman Arshad**

Automated correspondence discovery, compositional verification, and advanced memory/pointer equivalence checking for original C source trees and translated Rust library crates using LLVM IR and `cvc5`. Matching is independent of the transpiler; all proposed matches remain hypotheses. `PROVED_SCOPED`, `DIFFERENT`, and `UNKNOWN` remain strictly distinct, and individual function proofs do not establish whole-repository equivalence.

See the [v1.2 technical and evaluation report (PDF)](docs/Verifier-Report.pdf), [report source](docs/Verifier-Report.md), [v1.2 release notes](V1.2.md), [technical design](V1.2_TECHNICAL_DESIGN.md), [implementation plan](V1.2_IMPLEMENTATION_PLAN.md), [benchmark design](V1.2_BENCHMARK_DESIGN.md), and [recorded validation evidence](evidence/README.md).

## What's New in v1.2

1. **Compositional Verification**:
   - Call-graph construction for C and Rust with Tarjan SCC recursion detection and bottom-up topological scheduling (`call-graphs.json`).
   - Formal `FunctionSummary` generation strictly from `PROVED_SCOPED` pairs (`function-summaries.json`) with transitive invalidation when callee code or contracts change.
   - Call-site SMT summary template substitution in `MemoryEngine`, enforcing callee preconditions (`input_ranges`, `enum_domains`, `nonnull_pointers`) and eliminating exponential $O(3^k)$ CFG path explosion (up to **231×** solver speedup at $k=6$ and proving $k=8$ in `5.9 ms` where inlining exhausts the path budget).
   - Unverified callee dependencies conservatively fail closed as `UNKNOWN`.
2. **Advanced Memory and Pointer Verification**:
   - Multi-branch and nullable `Pointer` semantics (`NULL`, `NonNull::dangling()`, cross-allocation `icmp eq/ne ptr`, cross-allocation/nullable `select`/`phi ptr`, `store/load ptr`).
   - Explicit **aliased (`a == b`) vs. disjoint (`a != b`)** and **nullable (`p == NULL`)** pointer topologies in SMT and native replay (`Option<&T>`, `Option<&mut T>`, `*const T`, `*mut T`), catching aliasing-only defects (`update_alias_bug`) and unguarded null dereferences (`unchecked_null_deref`) that disjoint/non-null-only contracts falsely proved in v1.1.
   - Bounded symbolic heap lifecycle (`@malloc`, `@calloc`, `@free`, `@__rust_alloc`, `@__rust_alloc_zeroed`, `@__rust_dealloc`) tracking per-byte initializedness and liveness to reject uninitialized reads, double-free, and use-after-free.
   - Composite real-repository contracts & IEEE-754 `double`: `Option<Box<T>>` / `Option<Box<dyn Any>>` presence sentinels, `#![forbid(unsafe_code)]`-safe bounded `Vec<T>` headers, and heap-allocated record returns (`heap_record_return`).

## Controlled 5-Way Quantitative Evaluation (v1.1 vs. v1.2)

All three frozen benchmark denominators are kept strictly separate under matched budgets (`timeout=60s`, `loop_bound=16`; `k=3, rounds=1, permutations=2` on frozen repositories; full data in [evidence/v1.2/](evidence/v1.2/)):

| Benchmark Set | Denominator | `v1.1` Baseline | `v1.2-base` | `v1.2-comp` | `v1.2-mem` | **`v1.2-full`** | Gain vs. `v1.1` | False Proofs (`v1.2-full`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Set A: Frozen 3-Repo Baseline** (`chtrie`, `kd3`, `lib2bit`) | 52 C fns | `8 / 52` (`15.4%`) | `8 / 52` (`15.4%`) | `8 / 52` (`15.4%`) | `11 / 52` (`21.2%`) | **`11 / 52` (`21.2%`)** | **`+3` fns (`+37.5%`)** | **`0`** |
| **Set B: Frozen 9-Repo Corpus** (`bzip2`..`rubiksolver`) | 188 C fns | `14 / 188` (`7.4%`) | `14 / 188` (`7.4%`) | `14 / 188` (`7.4%`) | `22 / 188` (`11.7%`) | **`22 / 188` (`11.7%`)** | **`+8` fns (`+57.1%`)** | **`0`** |
| **Set C: Dedicated v1.2 Suite** (`comp_suite` + `mem_suite`) | 23 C fns | `7 / 23`* *(2 false)* | `10 / 23`* *(2 false)* | `14 / 23`* *(2 false)* | `11 / 23` *(0 false)* | **`15 / 23` (`65.2%`)** | **`+10` sound (`+200%`)** | **`0`** *(vs. 2)* |

- **Real-Repository Unlocks (0 Regressions)**: Unlocks two previously 0%-proved repositories (`quadtree`: `0 → 4/29` at `k=3`, `5/29` at `k=5`; `rect_pack_h`: `0 → 1/12` with `#![forbid(unsafe_code)]`) and advances `kd3` (`6 → 9/26` with `#![forbid(unsafe_code)]`).
- **Regression Suite**: All **`318`** unit and integration tests (`306` v1.1 + `12` v1.2 compositional & pointer/memory tests) pass in `470.187s` with `0` failures and `0` skips ([regression-final.log](evidence/v1.2/regression-final.log)).

## Setup and Usage

Requires Python 3.11+ (3.12 tested), `cvc5==1.3.1`, Clang, and Rust/Cargo.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install cvc5==1.3.1

# Run full pipeline (compositional + advanced memory enabled by default)
.venv/bin/python -m automatch.pipeline --project example \
  --c-root /path/to/c --rust-root /path/to/rust-crate \
  --out /path/to/fresh-results --max-checks 120 --timeout 60 \
  --compositional --advanced-memory

# Standalone single-file verifier
.venv/bin/python c2rust_verifier.py --check-env
.venv/bin/python c2rust_verifier.py --c-root /path/to/c --rust-root /path/to/rust-crate --out /path/to/fresh-results
```

Use `--no-compositional` and/or `--no-advanced-memory` to run controlled ablations. Always pass a fresh output directory outside both source trees.

## Reproduce Tests & Benchmarks

```sh
# Run complete 318-test regression and v1.2 suite
.venv/bin/python -m unittest discover -s tests -v

# Run compositional summary-reuse solver scaling microbenchmark
.venv/bin/python scripts/benchmark_summary_reuse.py --trials 5 --out /tmp/v12-reuse-timing.json

# Run controlled 5-way ablation benchmark
.venv/bin/python scripts/evaluate_v12.py --sets c --out /tmp/v12-eval

# Verify single-file standalone matches source tree
.venv/bin/python scripts/build_distribution.py --check --out c2rust_verifier.py
```

## Optional DeepSeek Assistance

Offline matching and formal verification are the default. Optional DeepSeek-assisted matching, diagnosis, and isolated repair (`--llm`, `--diagnose-unknown`, `--repair`, using `DEEPSEEK_API_KEY`) remain supported (see [DEEPSEEK-v1.md](DEEPSEEK-v1.md)). LLM-generated suggestions never count as formal verification evidence.
