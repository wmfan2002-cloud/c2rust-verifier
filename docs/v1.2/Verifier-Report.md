# C-to-Rust Verifier v1.2: Technical Architecture and Quantitative Evaluation Report

**Date**: 23 November 2026  
**Author**: Done by Luqman Arshad  
**Baseline**: C-to-Rust Verifier v1.1 (`work/v11-development`, frozen evidence in `outputs/v11/`)  
**Candidate**: C-to-Rust Verifier v1.2 (`work/v12-development`, evidence in `outputs/v12/`)  
**Environment**: `macOS-27.2.1-arm64`, Apple Clang 21.0.0 (`clang-2100.4.1.1`), `rustc 1.98.1`, `cargo 1.98.1`, Python 3.12.14, `cvc5 1.3.1`

---

## 1. Executive Summary

Version 1.2 advances the **C-to-Rust Verifier** along two supervisor-approved formal verification research directions while strictly preserving all soundness invariants (`PROVED_SCOPED`, `DIFFERENT`, `UNKNOWN`, zero weakened contracts, zero false proofs):

1. **Compositional Verification**: Call-graph construction with Tarjan SCC recursion detection, bottom-up topological verification scheduling, formal `FunctionSummary` generation exclusively from `PROVED_SCOPED` pairs, transitive invalidation on source/contract changes, and call-site SMT summary template substitution in `MemoryEngine` with precondition enforcement.
2. **Advanced Memory and Pointer Verification**: Multi-branch and nullable `Pointer` semantics (`NULL`, Rust `NonNull::dangling()`, cross-allocation `icmp eq/ne ptr`, cross-allocation/nullable `select`/`phi ptr`), explicit **aliased (`a == b`) vs. disjoint (`a != b`)** and **nullable (`p == NULL`)** pointer topologies verified in both cvc5 and native replay, bounded symbolic heap allocation/deallocation (`@malloc`, `@calloc`, `@free`, `@__rust_alloc`, `@__rust_alloc_zeroed`, `@__rust_dealloc`), bit-exact IEEE-754 `double` memory stores and arithmetic, and composite real-repository contracts (`Option<Box<T>>` / `Option<Box<dyn Any>>`, `#![forbid(unsafe_code)]`-safe bounded `Vec<T>` headers, and `heap_record_return`).

### Key Quantitative Outcomes (Controlled 5-Way Ablation)

All three frozen benchmark denominators are kept strictly separate and evaluated under matched budgets and timeouts (`timeout=60s`, `loop_bound=16`):

| Benchmark Set | Denominator | `v1.1` Baseline | `v1.2-base` | `v1.2-comp` | `v1.2-mem` | **`v1.2-full`** | Gain vs. `v1.1` | False Proofs (`v1.2-full`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Set A: Frozen 3-Repo Baseline** (`chtrie`, `kd3`, `lib2bit`) | 52 C fns | `8 / 52` (`15.4%`) | `8 / 52` (`15.4%`) | `8 / 52` (`15.4%`) | `11 / 52` (`21.2%`) | **`11 / 52` (`21.2%`)** | **`+3` fns (`+37.5%` rel.)** | **`0`** |
| **Set B: Frozen 9-Repo Corpus** | 188 C fns | `14 / 188` (`7.4%`) | `14 / 188` (`7.4%`) | `14 / 188` (`7.4%`) | `22 / 188` (`11.7%`) | **`22 / 188` (`11.7%`)** | **`+8` fns (`+57.1%` rel.)** | **`0`** |
| **Set C: Dedicated v1.2 Suite** (`comp_suite` + `mem_suite`) | 23 C fns | `7 / 23` *(2 false!)* | `10 / 23` *(2 false!)* | `14 / 23` *(2 false!)* | `11 / 23` *(0 false)* | **`15 / 23` (`65.2%`)** | **`+10` sound fns (`+200%`)** | **`0`** *(vs. 2 in v1.1)* |

- On **Set C** (`23` ground-truth-labeled C functions: `15` provable, `2` buggy, `6` unsafe/unverified), **`v1.2-full` achieves 23/23 (100%) exact ground-truth classification**: `15/15` provable functions proved (`PROVED_SCOPED_CANDIDATE`), `2/2` defective functions refuted (`CANDIDATE_DIFFERENCES` — including an aliasing-only bug `update_alias_bug` that `v1.1` falsely proved), `6/6` unsafe/unverified functions soundly rejected (`UNKNOWN` — including an unguarded null dereference `unchecked_null_deref` that `v1.1` falsely proved), and **0 false proofs**.
- On **Set A** and **Set B** (frozen real-world C-to-Rust repositories under identical v1.1 flags `k=3, rounds=1, permutations=2`), **`v1.2-full` increases real-function proof coverage from 8/52 to 11/52 (+37.5%) on Set A and from 14/188 to 22/188 (+57.1%) on Set B**, unlocking **two previously 0%-proved repositories** (`quadtree`: `0 -> 4/29` under `k=3` and `5/29` under `k=5`; `rect_pack_h`: `0 -> 1/12`) and advancing `kd3` (`6 -> 9/26`, with `#![forbid(unsafe_code)]` preserved!) with **zero regressions** across all 9 repositories.
- On the **Compositional Summary-Reuse Microbenchmark** (5 repeated trials per fanout $k$), reusing a verified 3-branch helper summary reduces caller CFG paths from $3^k$ to $1$, yielding **2.63x** speedup at $k=2$, **12.03x** at $k=4$, **231.09x** at $k=6$ (`1.0399s` $\rightarrow$ `0.0045s`), and proving $k=8$ in **`0.0059s`** where non-compositional inlining exhausts the 10,000-step path budget (`UNKNOWN`).

---

## 2. Phase 1 Technical Assessment Summary (v1.1 Audit)

Before modifying any code, every module in `work/v11-development/automatch/` and `automatch/vendor/` was audited against actual implementation behavior:

- **What v1.1 already supported**: Independent C/Rust extraction, ranked candidate retrieval, scalar/bounded-buffer/bounded-disjoint-memory/flat-record/record-return/plain-char/finite-interface/logical-state verification via Clang + Rustc LLVM IR translation to cvc5 (`MemoryEngine`), mandatory `memory-safety.smt2` + `query.smt2` archive replay, native ctypes execution with `0xA5` canary guards, and `ptr_option` presence for `Option<Scalar>`.
- **Key limitations identified in v1.1**:
  1. **No compositional verification**: `MemoryEngine` had no `call` instruction support; any uninlined helper call (`noinline`, `#[inline(never)]`, or cross-function call graph) immediately raised `Unsupported`, forcing flat single-function proofs and causing exponential CFG path growth when helpers were inlined.
  2. **Disjoint & non-null assumptions in `bounded_memory`**: `MemoryEngine` assigned every pointer parameter a distinct non-null allocation (`Pointer(0, 0)`, `Pointer(1, 0)`). It could neither check aliased inputs (`a == b`) nor nullable inputs (`p == NULL`), causing `update_alias_bug` and `unchecked_null_deref` to pass under overly narrow disjoint/non-null contracts.
  3. **Rejected pointer operations & heap lifecycle**: Cross-allocation `icmp eq/ne ptr`, cross-allocation `select i1 ..., ptr ..., ptr ...`, `phi ptr` with `null`, `store double`, `store/load ptr`, and bounded heap `@malloc`/`@calloc`/`@free`/`@__rust_alloc`/`@__rust_dealloc` were all `Unsupported`.
  4. **Real-repository composite gaps**: `quadtree` (`Option<Box<T>>`, `Option<Box<dyn Any>>`, `quadtree_point_new`), `kd3` (`KdTreeIterator { data: Vec<usize>, current: usize }` under `#![forbid(unsafe_code)]`), and `rect_pack_h` (`bnode* create_bnode(...)` vs. `BinNode::new`) had no checked contract representation.

---

## 3. Improvement One: Compositional Verification Design and Soundness

Implemented in `automatch/compositional.py`, `automatch/pipeline.py`, `automatch/verify.py`, `automatch/diagnostics.py`, and `automatch/vendor/memory_ir.py`:

1. **Call Graph & Topological Scheduling**:
   - `CallGraph` maps internal C and Rust calls, identifies direct and mutual recursion via Tarjan SCC, and orders non-recursive leaf/helper functions (`topo_depth = 0`) strictly before callers (`topo_depth >= 1`).
   - Full call graphs are exported to `call-graphs.json`.
2. **Formal Function Summary Schema (`FunctionSummary`)**:
   - Generated **only** when `verification["status"] == "PROVED_SCOPED"`, `native_validation["all_agree"] == True`, and `query_replay["matches"] == True`. Attempting to summarize `UNKNOWN` or `DIFFERENT` raises `ValueError`.
   - Stores preconditions (`c_input_types`, `rust_argument_indices`, `input_ranges`, `enum_domains`, `nonnull_pointers`), postconditions (`output_type`, `observations`, `memory_effects`, `canonical_entry_ir`), source/body/contract SHA-256 hashes, `used_summaries`, and `composition_depth`.
   - `SummaryStore.validate_against_inventories` transitively invalidates summaries and all dependent callers whenever any callee source, body, or contract changes.
3. **Call-Site Substitution & Soundness Guarantees**:
   - At each call site in `MemoryEngine`:
     - Calls from `@automatch_entry` to the subject function under test step directly into the subject body (`_is_subject_symbol`).
     - Calls to an internal helper **must** match a verified summary in `callee_summaries`; otherwise `MemoryEngine` fails closed (`Unsupported('unverified callee dependency: @<sym>')` $\rightarrow$ `UNKNOWN`).
     - Pure scalar callee summaries compile once into a cached SMT ITE transfer template `(tmpl_vars, tmpl_out, tmpl_def)`. Caller arguments are coerced and substituted while conjoining all callee precondition clauses (`input_ranges`, `enum_domains`) into the caller's definedness obligation (`memory-safety.smt2`). If a caller can violate a callee's precondition, `memory-safety.smt2` is `sat` and the caller is rejected as `UNKNOWN`.
     - Verified pointer/memory-mutating callee summaries enforce pointer preconditions (`nonnull_pointers`), record provenance in `summary_reuses`, and execute against the caller's live symbolic memory state via `_execute_memory_callee`.
     - `SummaryStore.resolve_caller_dependencies` expands transitive `used_summaries` so multi-level (`depth >= 2`) summary composition has every nested dependency available.

---

## 4. Improvement Two: Advanced Memory and Pointer Verification

Implemented in `automatch/vendor/memory_ir.py`, `automatch/vendor/verify_ir.py`, `automatch/vendor/memory_worker.py`, `automatch/memory.py`, `automatch/state_shapes.py`, `automatch/state_records.py`, and `automatch/record_returns.py`:

1. **Multi-Branch, Nullable, and Dangling `Pointer` Semantics**:
   - `Pointer` tracks guarded target branches `(guard, aid, offset)` where `aid` is an allocation ID (`int`), `None` (`NULL`), or `('dangling', addr)` (Rust `NonNull::dangling()`).
   - Dereferencing any `NULL` or dangling branch fails `access(...)` (`memory-safety.smt2` is `sat` $\rightarrow$ `UNKNOWN`).
   - Supports cross-allocation and nullable `icmp (eq|ne|ult|ule|ugt|uge) ptr` (distinct allocations evaluate `eq -> false`, `ne -> true`; cross-allocation `<`/`>` remains `Unsupported`), cross-allocation/nullable `select i1 ..., ptr ..., ptr ...`, `phi ptr`, `store ptr`, and tracked `load ptr`.
2. **Explicit Aliasing (`a == b`) and Nullability (`p == NULL`) Topologies**:
   - `automatch/memory.py` never assumes two non-`restrict` raw pointers or shared references are disjoint. Under `--advanced-memory`, `topologies(relation, extent)` enumerates disjoint (`a != b`), aliased (`a == b`), and nullable (`p_i == NULL`) `pointer_map` obligations, and `memory_worker.py` verifies each via both cvc5 SMT and native ctypes replay (passing `(addr0, addr0)` for aliased pointers and `0` for null pointers).
   - Supports idiomatic Rust `Option<&T>` and `Option<&mut T>` in addition to `*const T` and `*mut T`.
   - Correctly merges LLVM `readonly`/`readnone` attributes when a mutable pointer aliases a `const` pointer (`readonly` applies only when *all* aliased parameters are `readonly`).
3. **Bounded Symbolic Heap Lifecycle**:
   - Models `@malloc`, `@calloc`, `@free`, `@__rust_alloc`, `@__rust_alloc_zeroed`, `@__rust_dealloc`, and Rust 1.98's no-op allocator marker `__rust_no_alloc_shim_is_unstable_v2` (1–2048 bytes per allocation, 4096-byte budget).
   - Tracks per-byte shadow initializedness (`malloc`/`__rust_alloc` uninitialized; `calloc`/`__rust_alloc_zeroed` zero-initialized) and liveness flags, rejecting uninitialized heap reads, use-after-free, double-free, invalid non-heap free, and Rust layout mismatch.
4. **Composite Real-Repository Contracts & IEEE-754 Extensions**:
   - **`Option<Box<T>>` / `Option<Box<dyn Any>>` (`ptr_option`)**: Non-dereferenceable `0x1000` sentinels on both C and Rust (any dereference fails closed as `UNKNOWN`). Unlocks `quadtree_node_isleaf`, `quadtree_node_ispointer`, `quadtree_node_isempty`.
   - **Safe Bounded `Vec<T>` Header (`vec_header`)**: Pairs C `(T *data, size_t capacity, size_t size)` with safe Rust `Vec<T>` (`0 <= len <= cap <= 3` with symbolic elements via `vec![...]; v.truncate(len)` — zero `unsafe`, 100% compliant with `#![forbid(unsafe_code)]`!). Unlocks `kd3::kdtree_iterator_rewind` and `kd3::_iterator_reset` (while catching `kd3::KdTreeIterator::iterator_reset` as `DIFFERENT` for omitting `self.data.clear()`!).
   - **Heap-Allocated Record Returns (`heap_record_return`)**: Pairs C heap struct constructors (`struct S *fn(...)`) with Rust `Self` value returns while observing all fields (`i*`, `u*`, `bool`, `f64`, `ptr_option`, `vec_header`) and verifying `free` / drop safety. Unlocks `kd3::_iterator_new`, `quadtree::quadtree_point_new`, `quadtree::quadtree_node_new`, and `rect_pack_h::create_bnode` (while soundly rejecting `rect_pack_h::create_bnode_empty` for leaving fields uninitialized after `malloc`!).

---

## 5. Comprehensive Quantitative Evaluation

### 5.1 Benchmark Set C: Dedicated Compositional & Pointer/Memory Suite (23 C Functions)

`comp_suite` contains 10 C functions (3 depth-0 leaves, 4 depth-1/2 compositional callers, 1 buggy compositional caller, 1 unbounded Collatz oracle, 1 caller of the unverified oracle). `mem_suite` contains 13 C functions (8 provable pointer/memory/heap cases, 1 aliasing-only bug `update_alias_bug`, 4 unsafe cases: `unchecked_null_deref`, `array_oob_read`, `heap_uninit_read`, `alloc_uninit_pair`).

| Configuration | `comp_suite` Proved | `mem_suite` Proved | Set C Total Proved | `DIFF` Caught | `UNK` | Indep. Proofs | Comp. Proofs | Summaries Reused (IR Sites) | Aliasing Bugs Caught | **False Proofs** | Solver Time (s) | Wall Time (s) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`v1.1`** | `0 / 10` | `7 / 13`* | `7 / 23` (`30.4%`)* | `0 / 2` | `16` | `7` | `0` | `0 (0)` | `0` | **`2`** ❌ | `0.000`* | `51.73` |
| **`v1.2-base`** | `3 / 10` | `7 / 13`* | `10 / 23` (`43.5%`)* | `0 / 2` | `13` | `10` | `0` | `0 (0)` | `0` | **`2`** ❌ | `0.446` | `48.05` |
| **`v1.2-compositional`** | **`7 / 10`** | `7 / 13`* | `14 / 23` (`60.9%`)* | `1 / 2` | `8` | `10` | **`4`** | **`4 (48)`** | `0` | **`2`** ❌ | `0.505` | `52.67` |
| **`v1.2-memory`** | `3 / 10` | **`8 / 13`** | `11 / 23` (`47.8%`) | `1 / 2` | `11` | `11` | `0` | `0 (0)` | **`1`** | **`0`** ✅ | `0.639` | `75.28` |
| **`v1.2-full`** | **`7 / 10`** | **`8 / 13`** | **`15 / 23` (`65.2%`)** | **`2 / 2`** | **`6`** | `11` | **`4`** | **`4 (48)`** | **`1`** | **`0`** ✅ | `0.702` | `81.45` |

*\*Note: Under `v1.1`, `v1.2-base`, and `v1.2-compositional`, 2 of the 7 `mem_suite` proofs (`update_alias_bug` and `unchecked_null_deref`) are unsound relative to the full C raw-pointer contract because disjoint-only/non-null-only contracts omit the aliased (`a == b`) and null (`p == NULL`) topologies. Enabling `--advanced-memory` (`v1.2-memory`, `v1.2-full`) eliminates both false proofs (`2 -> 0`) while adding 3 newly proved pointer/heap functions (`ptr_eq_branch`, `select_ptr_write`, `heap_alloc_compute_free`).*

**Timing stability (2 repeated trials on `comp_suite`)**:
- `v1.2-base`: solver `0.1872s, 0.1880s` (mean `0.1876s`), wall `19.22s, 17.66s` (mean `18.44s`)
- `v1.2-compositional`: solver `0.2465s, 0.2466s` (mean `0.2465s`), wall `24.99s, 22.24s` (mean `23.61s`)
- `v1.2-full`: solver `0.2481s, 0.2455s` (mean `0.2468s`), wall `23.76s, 22.93s` (mean `23.34s`)

### 5.2 Compositional Summary-Reuse Solver Scaling Microbenchmark (5 Trials / Point)

Measures cvc5 solver time and CFG path count when a caller invokes a 3-branch helper `branch_clamp(i32, i32, i32) -> i32` $k$ times (`scripts/benchmark_summary_reuse.py`, `outputs/v12/summary_reuse_timing.json`):

| Call Fanout ($k$) | Without Summary Reuse (Inlined CFG) | With v1.2 Summary Reuse | Solver Speedup |
| :---: | :--- | :--- | :---: |
| **$k = 2$** | `PROVED_SCOPED`, `9` paths/side, `0.0063s` | `PROVED_SCOPED`, **`1` path/side**, `4` sites, **`0.0024s`** | **`2.63x`** |
| **$k = 4$** | `PROVED_SCOPED`, `81` paths/side, `0.0373s` | `PROVED_SCOPED`, **`1` path/side**, `8` sites, **`0.0031s`** | **`12.03x`** |
| **$k = 6$** | `PROVED_SCOPED`, `729` paths/side, `1.0399s` | `PROVED_SCOPED`, **`1` path/side**, `12` sites, **`0.0045s`** | **`231.09x`** |
| **$k = 8$** | `UNKNOWN` *(path budget `10,000` exceeded, `0.5182s`)* | **`PROVED_SCOPED`**, **`1` path/side**, `16` sites, **`0.0059s`** | **Solves previously unsolvable case** |

### 5.3 Benchmark Set A: Frozen 3-Repository Development Baseline (52 C Functions)

Identical v1.1 budgets (`k=3, rounds=1, permutations=2, timeout=60s, loop_bound=16, memory_max_elements=1`) on frozen `outputs/v11/frozen-development/{chtrie,kd3,lib2bit}`:

| Configuration | `chtrie` (4) | `kd3` (26) | `lib2bit` (22) | Function Coverage | Candidate-Check Proof Rate | `DIFF` | `UNK` | Heap/Vec Proofs | Solver Time (s) | Wall Time (s) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`v1.1`** | `0 / 4` | `6 / 26` | `2 / 22` | `8 / 52` (`15.4%`) | `11 / 24` (`45.8%`) | `2` | `42` | `0` | — | `237.79` |
| **`v1.2-base`** | `0 / 4` | `6 / 26` | `2 / 22` | `8 / 52` (`15.4%`) | `9 / 17` (`52.9%`) | `2` | `42` | `0` | `5.471` | `133.28` |
| **`v1.2-compositional`** | `0 / 4` | `6 / 26` | `2 / 22` | `8 / 52` (`15.4%`) | `9 / 17` (`52.9%`) | `2` | `42` | `0` | `5.486` | `130.74` |
| **`v1.2-memory`** | `0 / 4` | **`9 / 26`** | `2 / 22` | **`11 / 52` (`21.2%`)** | `14 / 34` (`41.2%`) | `2` | `39` | **`5`** | `8.585` | `219.94` |
| **`v1.2-full`** | `0 / 4` | **`9 / 26`** | `2 / 22` | **`11 / 52` (`21.2%`)** | `14 / 34` (`41.2%`) | `2` | `39` | **`5`** | `8.558` | `218.87` |

Newly formally proved functions in `kd3` (under `#![forbid(unsafe_code)]`):
1. `kdtree_iterator_rewind` $\leftrightarrow$ `KdTreeIterator::rewind` & `KdTreeIterator::iterator_reset` (`vec_header` bounded safe `Vec<usize>`)
2. `_iterator_reset` $\leftrightarrow$ `KdTreeIterator::kdtree_iterator_delete` (`PROVED_SCOPED`, while detecting `KdTreeIterator::iterator_reset` as `DIFFERENT` because Rust's `iterator_reset` omits `self.data.clear()`!)
3. `_iterator_new` $\leftrightarrow$ `KdTreeIterator::new` & `KdTreeIterator::iterator_new` (`heap_record_return` with `malloc(sizeof(kdtree_iterator))` + `malloc(50 * sizeof(size_t))` $\leftrightarrow$ `Vec::with_capacity(50)`)

### 5.4 Benchmark Set B: Frozen 9-Repository Corpus (188 C Functions)

Identical v1.1 budgets (`k=3, rounds=1, permutations=2, timeout=60s, loop_bound=16`) across all 9 frozen repositories (`bzip2`, `chtrie`, `csyncmers`, `kd3`, `lib2bit`, `libvcd`, `quadtree`, `rect_pack_h`, `rubiksolver`):

| Configuration | `bzip2` (43) | `chtrie` (4) | `csyncmers` (5) | `kd3` (26) | `lib2bit` (22) | `libvcd` (8) | `quadtree` (29) | `rect_pack_h` (12) | `rubiksolver` (39) | **Total Function Coverage** | Check Proof Rate | Comp. Proofs | Heap/Vec Proofs | Wall Time (s) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`v1.1`** | `1` | `0` | `2` | `6` | `2` | `0` | `0` | `0` | `3` | `14 / 188` (`7.4%`) | `18 / 74` (`24.3%`) | `0` | `0` | `615.90` |
| **`v1.2-base`** | `1` | `0` | `2` | `6` | `2` | `0` | `0` | `0` | `3` | `14 / 188` (`7.4%`) | `15 / 63` (`23.8%`) | `0` | `0` | `398.26` |
| **`v1.2-compositional`** | `1` | `0` | `2` | `6` | `2` | `0` | `0` | `0` | `3` | `14 / 188` (`7.4%`) | `15 / 63` (`23.8%`) | `0` | `0` | `394.99` |
| **`v1.2-memory`** | `1` | `0` | `2` | **`9`** | `2` | `0` | **`4`** | **`1`** | `3` | **`22 / 188` (`11.7%`)** | `25 / 97` (`25.8%`) | `0` | **`7`** | `667.74` |
| **`v1.2-full`** | `1` | `0` | `2` | **`9`** | `2` | `0` | **`4`** | **`1`** | `3` | **`22 / 188` (`11.7%`)** | `25 / 97` (`25.8%`) | **`3`** | **`7`** | `660.29` |

Newly formally proved functions in Set B beyond Set A:
- **`quadtree`** (`0/29` $\rightarrow$ **`4/29`** under `k=3`; `5/29` under `k=5`):
  - `quadtree_node_isleaf` $\leftrightarrow$ `quadtree_node_isleaf` (`Option<Box<...>>` + `Option<Box<dyn Any>>` presence, depth-0 summary)
  - `quadtree_node_ispointer` $\leftrightarrow$ `quadtree_node_ispointer` (depth-1 compositional caller of `quadtree_node_isleaf`)
  - `quadtree_node_isempty` $\leftrightarrow$ `quadtree_node_isempty` (depth-1 compositional caller of `quadtree_node_isleaf`)
  - `quadtree_point_new` $\leftrightarrow$ `quadtree_point_new` (`heap_record_return` with `malloc(16)` + `f64` fields)
  - *(Note: `quadtree_node_new` $\leftrightarrow$ `Node::new` also proves `PROVED_SCOPED` under `k=5`, where `Node::new` ranks #5.)*
- **`rect_pack_h`** (`0/12` $\rightarrow$ **`1/12`**, `#![forbid(unsafe_code)]` preserved):
  - `create_bnode` $\leftrightarrow$ `BinNode::new` (`heap_record_return` with `malloc` + 7 fields including `Option<Box<BinNode>>`), while `create_bnode_empty` is soundly rejected as `UNKNOWN` because it leaves `x, y, w, h, used` uninitialized after `malloc`.

### 5.5 Breakdown of Remaining `UNKNOWN` Functions by Exact Cause (`v1.2-full`)

| `UNKNOWN` Cause Category | Set A (`39` unk / 52) | Set B (`163` unk / 188) | Set C (`6` unk / 23) | Root Cause Explanation |
| :--- | :---: | :---: | :---: | :--- |
| `unsupported_feature_or_contract` | `15` | `86` | `0` | Unbounded loops/recursion, `FILE*`/I/O, function pointers, global state, deep recursive pointer traversal |
| `relation_generation_unresolved` | `23` | `67` | `1` | Complex multi-level heap graphs (trees/linked lists/hash tables), variable-length arrays, or incompatible signatures |
| `build_or_configuration` | `1` | `7` | `0` | Missing external C translation-unit symbols (`bzip2` multi-TU references) or target crate build errors |
| `contract_safety_or_termination_unestablished` | `0` | `2` | `2` | Provably unsafe behavior caught by `memory-safety.smt2` (`unchecked_null_deref`, `array_oob_read`) |
| `unverified_callee_dependency` *(logged as `unclassified_failure` in pre-patch Set C JSON)* | `0` | `0` | `2` | Caller depends on an unverified helper (`caller_unverified_dep` $\rightarrow$ `unverified_oracle`; `heap_uninit_read` $\rightarrow$ `alloc_uninit_pair`, exact reason `unverified callee dependency: @...`) |
| `no_retrieved_candidate` | `0` | `1` | `1` | Function with no structurally compatible Rust candidate (e.g., `alloc_uninit_pair`) |

---

## 6. Soundness Verification, Regression Testing, and Limitations

- **Zero False Proofs**: Across all ground-truth negative test cases in Set C (`update_alias_bug`, `caller_buggy_combine`, `unchecked_null_deref`, `array_oob_read`, `heap_uninit_read`, `unverified_oracle`, `caller_unverified_dep`), `v1.2-full` produced **0 false proofs** (down from 2 in `v1.1`).
- **Source Integrity**: Every run across Set A, Set B, and Set C verified `source_integrity == true` (SHA-256 tree hashes unchanged before and after verification).
- **Regression Suite**: All 306 existing v1.1 tests plus 12 new v1.2 compositional and advanced memory/pointer tests (**`318` tests in `470.187s`, `OK`, `0` failures, `0` skips**) verified in `outputs/v12/regression-final.log`.
- **Standalone Distribution**: Built and verified at `outputs/v12/c2rust_verifier_v1_2.py` (`145` embedded files, `1,204,457` bytes, SHA-256 `26c692b40e2d532427a7a1620691ab19c82441959c88762635d59f3b97eb3905`, `--check` and `--check-env` verified).
- **Documented Soundness Assumptions & Remaining Limitations**:
  - `PROVED_SCOPED` remains scoped to the compiled host target (`arm64-apple-macosx`), declared contracts, bounded extents/capacities (`max_elements`, `vec_header` capacity `0..=3`), bounded heap allocations (`<= 2048` bytes, non-OOM), and `loop_bound = 16`.
  - `Option<Box<T>>` / `Option<Box<dyn Any>>` presence contracts model pointer nullity (`NULL` vs. non-dereferenceable `0x1000` sentinel); functions that dereference deeply nested recursive heap pointers (`split_node_`, `find_`, `kdtree_build`) conservatively remain `UNKNOWN`.
  - Cross-allocation relational pointer comparisons (`p < q` between distinct allocations) and arbitrary recursive call cycles remain `UNKNOWN`.
  - Whole-repository equivalence remains `UNKNOWN`; function-level proofs do not automatically establish intended translation identity.
