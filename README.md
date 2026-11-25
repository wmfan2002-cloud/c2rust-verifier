# C-to-Rust Equivalence Verifier (v1.3)

Version 1.3.0

**Done by Luqman Arshad**

**Memory-Aware Compositional Verification Through Bounded Heap Graph Reasoning and Verified Interprocedural Memory Summaries** — automated correspondence discovery, compositional verification, bounded heap-graph equivalence checking, and memory-safety auditing for original C source trees and translated Rust library crates using LLVM IR and `cvc5`. Matching is independent of the transpiler; all proposed matches remain hypotheses. `PROVED_SCOPED`, `DIFFERENT`, and `UNKNOWN` remain strictly distinct, and individual function proofs do not establish whole-repository equivalence.

See the [v1.3 technical and evaluation report (PDF)](docs/Verifier-Report.pdf), [report source](docs/Verifier-Report.md), [v1.3 release notes](V1.3.md), [technical architecture](V1.3_TECHNICAL_DESIGN.md), [independent soundness audit](V1.3_SOUNDNESS_AUDIT.md), [recorded validation evidence](evidence/README.md), and archived [v1.2 report](docs/v1.2/Verifier-Report.pdf).

## What's New in v1.3

1. **Memory-Aware Compositional Verification**:
   - Schema v2 `FunctionSummary` capturing pointer parameters, explicit aliasing contracts (`single_pointer`, `disjoint_only`, `alias_aware`), IR-derived memory effects (`reads`, `writes`, `allocates`, `deallocates`, `return_pointer`), cryptographic `memory_effects_sha256`, and verified per-topology SMT memory-summary templates (`smt_memory_template`).
   - Cached SMT memory-summary instantiation across disjoint and aliased call sites (**108** `smt_memory_template` reuses in Set D) with strict call-site precondition gates (`callee_aliasing_precondition_violation`, `callee_nullability_precondition_violation`) and effect-aware transitive invalidation.
2. **Advanced Bounded Heap Graph Verification**:
   - New `bounded_heap_graph` backend (`automatch/heap_graph.py`) and nested owned-`Box<T>` contracts (`state_shapes.py`, `state_records.py`, `record_returns.py`) verifying **singly linked lists**, **doubly linked lists** (bidirectional traversal and `prev`/`next` pointer unlinking), **recursive binary trees** (sum, height, in-place mirror via canonical 7-slot depth-2 BFS observation), **nested heap structures** (`Box<T>` constructors and zero-leak `Box<T>` destructors), and **shared/aliased pointer graphs** (`aliased_roots_2`, `shared_tail_3`, `interior_alias_3`).
   - LLVM-faithful bytewise `memcpy`/`memmove` initializedness propagation (unlocking `quadtree_node_new` without hiding genuine `uninitialized_read`) and exact SSA-scoped pointer-provenance tracking for Rust `core::mem::swap`.
3. **Stronger Verification, Soundness Hardening & SMT Optimization**:
   - Closes a real compiler heap-elision soundness gap (`-fno-builtin-malloc -fno-builtin-calloc -fno-builtin-free -fno-builtin-realloc`) where default `clang -O2` erased duplicate `free()` calls before LLVM IR emission (causing false proofs in frozen `v1.0` and `v1.2` on `heap_double_free_bug`).
   - Structured safety-violation classification (`use_after_free`, `double_free`, `memory_leak`, `uninitialized_read`, `null_dereference`, `out_of_bounds`, `callee_precondition_violation`, `loop_bound_cutoff`), typed counterexample decoding, and tautological SMT constant-folding + term memoization (**1.40×** solver speedup at call-chain depth $N=8$, folding `1,804` terms down to `60` created terms).

## Controlled Quantitative Evaluation (`v1.0` vs. `v1.2` vs. `v1.3`)

Real-repository and synthetic benchmarks are strictly separated and evaluated on identical frozen snapshots under matched flags (`k=3, rounds=1, permutations=2, timeout=60s, loop_bound=16, memory_max_elements=1`; full data in [evidence/v1.3/](evidence/v1.3/)):

| Benchmark Set (Category) | Denominator | `v1.0` | `v1.2` | **`v1.3`** | `v1.3` vs. `v1.0` / `v1.2` | `v1.3` `UNKNOWN` Rate | False Proofs (`1.0 / 1.2 / 1.3`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Set A (Real 3-Repo)** (`chtrie`, `kd3`, `lib2bit`) | 52 C fns | `7 / 52` (`13.46%`) | `11 / 52` (`21.15%`) | **`11 / 52` (`21.15%`)** | `+57.1%` / `0` reg. | `75.00%` | `0 / 0 / 0` |
| **Set B (Real 9-Repo Corpus)** (`bzip2`..`rubiksolver`) | 188 C fns | `12 / 188` (`6.38%`) | `22 / 188` (`11.70%`) | **`26 / 188` (`13.83%`)** | **`+116.7%` / `+18.2%`** | `84.57%` | `0 / 0 / 0` |
| **Set C (Synthetic Frozen v1.2 Suite)** | 23 C fns | `7 / 23`* (`30.43%`) | `15 / 23` (`65.22%`) | **`15 / 23` (`65.22%`)** | `+114%` / `0` reg. | `26.09%` | **`2 / 0 / 0`** |
| **Set D (Synthetic v1.3 Suite)** | 27 C fns | `1 / 27`* (`3.70%`) | `6 / 27`* (`22.22%`) | **`17 / 27` (`62.96%`; `17/17` provable)** | **`+1600%` / `+183%`** | **`18.52%`** | **`1 / 1 / 0`** |

*\*Marked baseline totals include false proofs on buggy/memory-unsafe functions (`v1.0`: `update_alias_bug`, `unchecked_null_deref`, `heap_double_free_bug`; `v1.2`: `heap_double_free_bug`). `v1.3` achieves **0 false proofs** across all 290 benchmark functions.*

- **Real-Repository Breakthrough (`0` Regressions)**: Doubles `quadtree` coverage from `4/29` (`13.8%`) in `v1.2` to **`8/29` (`27.6%`)** (from `0/29` in `v1.0`), proving nested-heap constructors (`quadtree_bounds_new`, `quadtree_node_new`) and compositional zero-leak destructors (`quadtree_point_free` → `quadtree_bounds_free`). Candidate-check proof rate on Set B rises from `17.81%` (`13/73`) → `25.77%` (`25/97`) → **`28.44%` (`31/109`)**.
- **Soundness Audit & Diagnostics**: **`10 / 10`** adversarial red-team probes pass ([soundness_audit_v13.json](evidence/v1.3/soundness_audit_v13.json)), and opaque `unclassified_failure` drops to **`0`** across Sets A–D ([unknown_breakdown_v13.json](evidence/v1.3/unknown_breakdown_v13.json)).
- **Regression Suite**: All **`332`** unit and integration tests (`318` prior + `14` new v1.3 tests) pass in `705.725s` with `0` failures, `0` errors, and `0` skips ([regression-final.log](evidence/v1.3/regression-final.log)).

## Setup and Usage

Requires Python 3.11+ (3.12 tested), `cvc5==1.3.1`, Clang, and Rust/Cargo.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install cvc5==1.3.1

# Run full pipeline (memory-aware compositional + bounded heap graph enabled by default)
.venv/bin/python -m automatch.pipeline --project example \
  --c-root /path/to/c --rust-root /path/to/rust-crate \
  --out /path/to/fresh-results --max-checks 120 --timeout 60 \
  --compositional --advanced-memory

# Standalone single-file verifier (152 embedded files, SHA-256 verified)
.venv/bin/python c2rust_verifier.py --check-env
.venv/bin/python c2rust_verifier.py --c-root /path/to/c --rust-root /path/to/rust-crate --out /path/to/fresh-results
```

Use `--no-compositional` and/or `--no-advanced-memory` to run controlled ablations. Always pass a fresh output directory outside both source trees.

## Reproduce Tests, Benchmarks & Soundness Audit

```sh
# Run complete 332-test regression and v1.3 suite
.venv/bin/python -m unittest discover -s tests -v

# Run 10-probe executable adversarial soundness audit
.venv/bin/python scripts/soundness_audit_v13.py

# Run controlled v1.0 vs v1.2 vs v1.3 benchmark evaluation (Sets C & D standalone; Sets A & B with frozen corpus)
.venv/bin/python scripts/evaluate_v13.py --sets set_d set_c --configs v1.3

# Run pointer-mutating SMT memory-summary template scaling benchmark
.venv/bin/python scripts/benchmark_memory_summaries_v13.py

# Verify single-file standalone matches source tree
.venv/bin/python scripts/build_distribution.py --out c2rust_verifier.py --check
```

## Optional DeepSeek Assistance

Offline matching and formal verification are the default. Optional DeepSeek-assisted matching, diagnosis, and isolated repair (`--llm`, `--diagnose-unknown`, `--repair`, using `DEEPSEEK_API_KEY`) remain supported (see [DEEPSEEK-v1.md](DEEPSEEK-v1.md)). LLM-generated suggestions never count as formal verification evidence.
