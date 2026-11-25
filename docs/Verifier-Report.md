# C-to-Rust Verifier v1.3: Technical Architecture, Benchmark, Soundness, and Regression Report

**Release**: C-to-Rust Verifier `1.3.0`  
**Author**: Done by Luqman Arshad  
**Research Objective**: *Memory-Aware Compositional Verification Through Bounded Heap Graph Reasoning and Verified Interprocedural Memory Summaries*  
**Date**: 25 November 2026  
**Environment**: `macOS-27.2.1-arm64`, Apple Clang 21.0.0 (`clang-2100.4.1.1`), `rustc 1.98.1`, `cargo 1.98.1`, Python 3.12.14, `cvc5 1.3.1`  
**Baselines Preserved**: Frozen v1.0 (`outputs/C2Rust-Verifier-v1-Submission/source`), v1.1 (`work/v11-development`), and v1.2 (`work/v12-development`) remain untouched.

---

## 1. Executive Summary

Version 1.3 upgrades the C-to-Rust Verifier across three research pillars while preserving all v1.2 soundness invariants (`PROVED_SCOPED`, `DIFFERENT`, `UNKNOWN`, `cvc5` SMT-LIB 2.6 archival and independent replay, native ctypes execution validation, and SHA-256 integrity checks):

1. **Memory-Aware Compositional Verification**: Schema v2 verified function summaries capture pointer parameters, aliasing contracts (`single_pointer`, `disjoint_only`, `alias_aware`), IR-derived memory effects (`reads`, `writes`, `allocates`, `deallocates`, `return_pointer`), `memory_effects_sha256`, and cached per-topology SMT memory-summary templates (`smt_memory_template`). Call sites strictly enforce aliasing, nullability, and liveness preconditions, and effect-aware transitive invalidation purges stale caller summaries.
2. **Advanced Bounded Heap Graph Verification**: A new layout-independent `bounded_heap_graph` backend and nested owned-`Box<T>` contracts verify singly linked lists, doubly linked lists (bidirectional traversal and `prev`/`next` pointer unlinking), recursive binary trees (sum, height, in-place mirror via canonical 7-slot depth-2 BFS observation), nested heap structs (`Outer -> Box<Inner>` constructors and zero-leak destructors), and shared/aliased pointer graphs (`aliased_roots_2`, `shared_tail_3`, `interior_alias_3`).
3. **Stronger Verification & Compiler Heap-Elision Closure**: Closes a real compiler-optimization soundness loophole discovered during red-team evaluation where `clang -O2` dead-allocation elimination erased duplicate `free()` calls before emitting `c.ll` (causing false proofs in both `v1.0` and `v1.2` on `heap_double_free_bug`). Adds `-fno-builtin-{malloc,calloc,free,realloc}`, 15 structured safety-violation tags, rich typed counterexample decoding, and tautological SMT constant-folding + term memoization (**1.40x** solver speedup at call-chain depth $N=8$, folding 1,804 intermediate terms down to 60 created terms).

### Headline Quantitative Outcomes (Real & Synthetic Strictly Separated)

Evaluated sequentially on the same host under identical flags (`--k 3 --rounds 1 --permutations 2 --timeout 60 --loop-bound 16 --memory-max-elements 1`):

| Benchmark Set (Category) | Denominator | `v1.0` | `v1.2` | **`v1.3`** | `v1.3` vs. `v1.0` | `v1.3` vs. `v1.2` | `v1.3` `UNKNOWN` Rate | False Proofs (`1.0 / 1.2 / 1.3`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Set A (Real 3-Repo)** (`chtrie`, `kd3`, `lib2bit`) | 52 C fns | `7/52` (`13.46%`) | `11/52` (`21.15%`) | **`11/52` (`21.15%`)** | `+57.1%` | `0` reg. | `75.00%` | `0 / 0 / 0` |
| **Set B (Real 9-Repo Corpus)** | 188 C fns | `12/188` (`6.38%`) | `22/188` (`11.70%`) | **`26/188` (`13.83%`)** | **`+116.7%`** | **`+18.2%`** | `84.57%` | `0 / 0 / 0` |
| **Set C (Synthetic Frozen v1.2 Suite)** | 23 C fns | `7/23`* (`30.43%`) | `15/23` (`65.22%`) | **`15/23` (`65.22%`)** | `+114%` (`+200%` sound) | `0` reg. | `26.09%` | **`2 / 0 / 0`** |
| **Set D (Synthetic v1.3 Suite)** | 27 C fns | `1/27`* (`3.70%`) | `6/27`* (`22.22%`) | **`17/27` (`62.96%`; `17/17` provable)** | **`+1600%`** | **`+183%` (`+240%` sound)** | **`18.52%`** | **`1 / 1 / 0`** |

*\*Baseline counts marked with an asterisk include false proofs on buggy or memory-unsafe functions: `v1.0` falsely proved `update_alias_bug` and `unchecked_null_deref` in Set C plus `heap_double_free_bug` in Set D; `v1.2` falsely proved `heap_double_free_bug` in Set D. `v1.3` achieved **0 false proofs** across all 290 benchmark functions.*

---

## 2. Real-Repository Evaluation (Sets A & B)

### 2.1 Set B Per-Repository Breakdown (188 C Functions across 9 Frozen Real Repositories)

| Repository | C Fns | `v1.0` Proved | `v1.2` Proved | **`v1.3` Proved** | `v1.3` Checks Proved / Att. | `v1.2` Solver (s) | `v1.3` Solver (s) | `v1.3` Wall (s) | Newly Unlocked / Notes |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `bzip2` | 43 | `1/43` | `1/43` | `1/43` | `1/4` | `0.303` | **`0.240`** | `61.36` | `-20.8%` solver time; 0 regressions |
| `chtrie` | 4 | `0/4` | `0/4` | `0/4` | `0/0` | `0.000` | `0.000` | `0.60` | Unmodeled dynamic trie allocator |
| `csyncmers` | 5 | `2/5` | `2/5` | `2/5` | `2/4` | `0.752` | **`0.719`** | `27.02` | `-4.4%` solver time; 0 regressions |
| `kd3` | 26 | `5/26` | `9/26` | `9/26` | `12/28` | `7.695` | `8.623` | `189.72` | `#![forbid(unsafe_code)]` preserved |
| `lib2bit` | 22 | `2/22` | `2/22` | `2/22` | `2/6` | `0.982` | `0.988` | `52.47` | 0 regressions |
| `libvcd` | 8 | `0/8` | `0/8` | `0/8` | `0/0` | `0.000` | `0.000` | `1.01` | Streaming bit-packed parser |
| **`quadtree`** | **29** | **`0/29`** | **`4/29`** | **`8/29` (`27.6%`)** | **`9/44`** | `4.020` | `5.853` | `378.64` | **`+4`: `quadtree_point_free`, `quadtree_bounds_free`, `quadtree_bounds_new`, `quadtree_node_new`** |
| `rect_pack_h` | 12 | `0/12` | `1/12` | `1/12` | `1/3` | `0.706` | **`0.699`** | `15.14` | `-24.9%` wall time vs. v1.2 (`20.15s`) |
| `rubiksolver` | 39 | `2/39` | `3/39` | `3/39` | `4/20` | `7.092` | `7.219` | `128.21` | 0 regressions |
| **Total (Set B)** | **188** | **`12` (`6.38%`)** | **`22` (`11.70%`)** | **`26` (`13.83%`)** | **`31/109` (`28.44%`)** | **`21.55`** | **`24.34`** | **`853.37`** | **`+14` vs. v1.0 (`+116.7%`), `+4` vs. v1.2 (`+18.2%`)** |

- **Real-world compositional proofs** grew from `0` (v1.0) → `3` (v1.2) → **`5`** (v1.3): `quadtree_bounds_new` reuses `quadtree_point_new`'s summary, and `quadtree_bounds_free` reuses `quadtree_point_free`'s summary while proving zero heap leaks across all three heap objects (`bounds->nw`, `bounds->se`, `bounds`).
- **Real-world memory-related proofs** grew from `5` (v1.0) → `15` (v1.2) → **`19`** (v1.3), and **candidate-check proof rate** rose from `17.81%` (`13/73`) → `25.77%` (`25/97`) → **`28.44%` (`31/109`)**.
- Average per-check solver time stayed flat at **`0.223s/check`** (`24.34s / 109`) vs. `0.222s/check` (`21.55s / 97`) in v1.2 despite solving deeper nested-heap constructors and zero-leak destructors.

---

## 3. Synthetic Ground-Truth Benchmarks (Sets C & D) & Scaling

### 3.1 Set C (Frozen v1.2 Suite, 23 C Functions) & Set D (New v1.3 Suite, 27 C Functions)

| Suite / Version | Proved / Total | `DIFF` Caught | `UNK` (`UNK%`) | **False Proofs** | Comp. Proofs | Mem / Heap-Graph Proofs | `smt_memory_template` Reuses | Solver (s) | Wall (s) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Set C — `v1.0`** | `7/23` (`30.43%`)* | `0` | `16` (`69.57%`) | **`2`** ❌ | `0` | `7 / 0` | `0` | `n/a` | `40.41` |
| **Set C — `v1.2`** | `15/23` (`65.22%`) | `2` | `6` (`26.09%`) | `0` ✅ | `4` | `7 / 0` | `0` | `0.619` | `67.29` |
| **Set C — `v1.3`** | **`15/23` (`65.22%`)** | **`2`** | `6` (`26.09%`) | **`0`** ✅ | **`4`** | `7 / 0` | `0` | `0.654` | `91.62` |
| **Set D — `v1.0`** | `1/27` (`3.70%`)* | `1` | `25` (`92.59%`) | **`1`** ❌ | `0` | `0 / 0` | `0` | `n/a` | `35.36` |
| **Set D — `v1.2`** | `6/27` (`22.22%`)* | `2` | `19` (`70.37%`) | **`1`** ❌ | `2` | `4 / 0` | `0` | `0.619` | `72.03` |
| **Set D — `v1.3`** | **`17/27` (`62.96%`)** | **`5`** | **`5` (`18.52%`)** | **`0`** ✅ | **`2`** | **`16 / 8`** | **`108`** | **`2.991`** | `242.47` |

- On **Set D** (`17` provable functions across `heap_graph_suite` + `mem_comp_suite`), `v1.3` proves **17/17 (`100%`)** with **0 false proofs**, including:
  - Singly linked lists (`slist_sum`, `slist_inc`, buggy `slist_sum_bug` caught as `DIFFERENT`),
  - Shared-tail pointer aliasing (`slist_shared_tail_bump` proved across `aliased_roots_2` & `shared_tail_3`; `slist_shared_tail_bug` caught specifically on `shared_tail_3`),
  - Doubly linked lists (`dlist_check_sum`, `dlist_unlink_mid` verifying `prev`/`next` pointer-edge rewiring),
  - Recursive binary trees (`btree_sum`, `btree_height`, in-place `btree_mirror`, buggy `btree_sum_bug` caught as `DIFFERENT`),
  - Nested heap structures (`nested_outer_sum`, `nested_outer_new`, zero-leak `nested_outer_free_ok`, and leaky `nested_outer_free_leaky` rejected as `memory_leak`),
  - Memory-aware compositional chains (`mix_pair` → `double_mix` depth-1 → `triple_mix` depth-2 with **108** `smt_memory_template` reuses; `disjoint_only_helper` + `caller_aliased_violation` rejected via `callee_aliasing_precondition_violation`; `nonnull_read_helper` + `caller_null_violation` rejected via `callee_nullability_precondition_violation`), and
  - Explicit heap memory-safety rejection (`heap_uaf_bug` → `use_after_free`, `heap_double_free_bug` → `double_free`, `heap_uninit_memcpy_bug` → `uninitialized_read`).

### 3.2 SMT Memory-Summary Template Scaling (`evidence/v1.3/memory_summary_scaling.json`)

Sequential pointer-mutating alias-aware call chains (`N = 1, 2, 4, 8` calls to `step_mix(uint32_t *a, uint32_t *b, int32_t k)` verified across both disjoint and aliased topologies):

| Depth ($N$) | `v1.2` Direct Execution Solver (s) | `v1.3` Cached `smt_memory_template` Solver (s) | Solver Speedup | `v1.3` Terms Folded | `v1.3` Terms Created | `v1.3` Cache Hits | `v1.3` Template Reuses |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **$N = 1$** | `0.0254` | `0.0254` | `1.00x` | `432` | `32` | `44` | `4` |
| **$N = 2$** | `0.0284` | `0.0259` | `1.10x` | `626` | `36` | `48` | `8` |
| **$N = 4$** | `0.0317` | `0.0282` | `1.12x` | `1,014` | `44` | `56` | `16` |
| **$N = 8$** | `0.0450` | **`0.0321`** | **`1.40x`** | **`1,804`** | **`60`** | **`72`** | **`32`** |

---

## 4. Independent Soundness Audit & `UNKNOWN` Taxonomy

- **Executable Red-Team Audit** (`scripts/soundness_audit_v13.py` → `evidence/v1.3/soundness_audit_v13.json`; full report in `V1.3_SOUNDNESS_AUDIT.md`): **10 / 10 adversarial probes PASSED**, covering forged summary rejection, effect-aware transitive invalidation, disjoint-callee aliasing rejection, non-null callee nullability rejection, compiler heap-elision closure (`double_free`, `use_after_free`, `uninitialized_read`), cyclic linked-list `loop_bound_cutoff`, computed IEEE-754 store NaN-payload fail-closed policy, forged `inttoptr` rejection, `shared_tail_3` bug replay, and independent 21-file SHA-256 + fresh `cvc5` SMT-LIB 2.6 replay (`unsat`).
- **`UNKNOWN` Diagnostic Clarity** (`evidence/v1.3/unknown_breakdown_v13.json`): Across Sets A, B, C, and D combined, `v1.3` achieves **`0` `unclassified_failure`** (compared to `3` in `v1.0` and `2` in `v1.2`), classifying every memory defect under `memory_safety_violation` (with exact subtype & violating language) and every call-site contract mismatch under `callee_precondition_violation`.

---

## 5. Regression Test Report & Standalone Distribution Integrity

- **Full Regression Suite** (`evidence/v1.3/regression-final.log`):
  - Command: `.venv/bin/python -m unittest discover -s tests -v`
  - Result: **`Ran 332 tests in 705.725s — OK`** (`318` prior v0.7–v1.2 tests + `14` new v1.3 tests; **0 failures, 0 errors, 0 skips**).
  - Note: An initial regression run caught 1 legacy diagnostic-ordering failure (`test_v11_evaluation.NestedFieldSearch.test_heap_shape_rejection_has_field_path`), which was fixed in `automatch/state_records.py` so C-side field-path diagnostics retain priority when both C and Rust shapes fail, followed by a clean 332/332 passing run.
- **Standalone Distribution**:
  - `c2rust_verifier.py` (`1.3.0`): `152 embedded files`, `1,524,752 bytes`, SHA-256 `d2e23b0c01d557a17375e23a4541046e5572527beffde531e22fd9310a83c5d3`.
  - Verified with `scripts/build_distribution.py --out c2rust_verifier.py --check` (`exit 0`) and `c2rust_verifier.py --check-env` (`ready: true`).
