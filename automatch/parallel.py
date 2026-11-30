"""Deterministic parallel execution & DAG level-scheduling for C-to-Rust Verifier v1.5.

Because verification workloads are dominated by external subprocesses (`clang`,
`rustc`, `cargo`, `cvc5` SMT workers, native replay binaries), thread-pool
concurrency achieves near-linear wall-clock speedup on multi-core machines
while preserving:
  1. Exact deterministic output ordering (identical to `--jobs 1`).
  2. Strict compositional callee-before-caller DAG ordering: level L completes
     all callees and registers their verified summaries before any caller in
     level L+1 begins.
"""
from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from typing import Callable, Iterable, Sequence, TypeVar

T = TypeVar("T")
R = TypeVar("R")


def default_jobs(requested: int | None = None) -> int:
    """Resolve worker count cleanly: 0 or None -> min(4, cpu_count), >=1 -> requested."""
    if requested is None or requested <= 0:
        return max(1, min(4, os.cpu_count() or 1))
    return max(1, int(requested))


def run_parallel_map(items: Sequence[T], fn: Callable[[T], R], max_workers: int = 1) -> list[R]:
    """Apply `fn` across `items`, returning results in the exact input order."""
    n = len(items)
    if n == 0:
        return []
    workers = max(1, min(int(max_workers or 1), n))
    if workers <= 1:
        return [fn(item) for item in items]

    results: list[R | None] = [None] * n
    with ThreadPoolExecutor(max_workers=workers) as pool:
        fut_to_idx = {pool.submit(fn, item): idx for idx, item in enumerate(items)}
        for fut in as_completed(fut_to_idx):
            idx = fut_to_idx[fut]
            results[idx] = fut.result()
    return results  # type: ignore[return-value]


def compute_dag_levels(
    items: Sequence[T],
    key_fn: Callable[[T], str],
    deps_fn: Callable[[T], Iterable[str]],
) -> list[list[T]]:
    """Partition items into topological waves preserving input order within each wave.

    Every item in wave `k` has all of its in-set dependencies strictly inside
    waves `< k`. Cycles (if any) are broken deterministically in input order so
    no node is ever dropped.
    """
    key_to_item = {key_fn(x): x for x in items}
    order = [key_fn(x) for x in items]
    remaining: dict[str, set[str]] = {}
    for x in items:
        k = key_fn(x)
        deps = {d for d in deps_fn(x) if d in key_to_item and d != k}
        remaining[k] = deps

    waves: list[list[T]] = []
    done: set[str] = set()
    while len(done) < len(order):
        ready = [k for k in order if k not in done and remaining[k].issubset(done)]
        if not ready:
            # Break any SCC cycle deterministically by taking the earliest remaining node
            first = next(k for k in order if k not in done)
            ready = [first]
        waves.append([key_to_item[k] for k in ready])
        done.update(ready)
    return waves


def run_dag_parallel(
    items: Sequence[T],
    key_fn: Callable[[T], str],
    deps_fn: Callable[[T], Iterable[str]],
    fn: Callable[[T], R],
    max_workers: int = 1,
    on_wave_complete: Callable[[list[tuple[T, R]]], None] | None = None,
) -> list[R]:
    """Execute a dependency DAG wave-by-wave in parallel, preserving original item order."""
    if not items:
        return []
    waves = compute_dag_levels(items, key_fn, deps_fn)
    out_by_key: dict[str, R] = {}
    for wave in waves:
        wave_results = run_parallel_map(wave, fn, max_workers=max_workers)
        pairs = list(zip(wave, wave_results))
        for item, res in pairs:
            out_by_key[key_fn(item)] = res
        if on_wave_complete is not None:
            on_wave_complete(pairs)
    return [out_by_key[key_fn(item)] for item in items]
