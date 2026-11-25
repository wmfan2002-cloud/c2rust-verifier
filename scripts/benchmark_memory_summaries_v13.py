#!/usr/bin/env python3
"""Controlled scaling benchmark for v1.3 SMT memory-summary template reuse and solver optimizations.

Measures:
  1. Pointer-mutating alias-aware call chains of depth N in {1, 2, 4, 8}:
     - v1.2 (no SMT memory-summary template; falls back to interprocedural re-execution of callee body)
     - v1.3 (cached SMT memory-summary template instantiation + constant-folding/term-cache)
  2. Solver time, CFG paths explored, SMT terms created/folded, and cache hits.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import time


V13_ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = V13_ROOT.parents[1]
V12_ROOT = PROJECT_ROOT / "work" / "v12-development"
DEFAULT_OUT = PROJECT_ROOT / "outputs" / "v13" / "memory_summary_scaling.json"


def _make_chain_sources(n_calls: int) -> tuple[str, str]:
    c_calls = "\n".join(
        f"    acc ^= step_mix(x, y, (int32_t)((uint32_t)k + {i}u));" for i in range(n_calls)
    )
    c_src = f"""#include <stdint.h>

__attribute__((noinline))
uint32_t step_mix(uint32_t *a, uint32_t *b, int32_t k) {{
    uint32_t av = *a;
    uint32_t bv = *b;
    uint32_t ku = (uint32_t)k;
    if ((av & 1u) != 0u) {{
        *a = (av ^ bv) + ku;
    }} else {{
        *a = av + bv + ku;
    }}
    *b = (*b) + 3u;
    return (*a) + (*b);
}}

uint32_t chain_{n_calls}(uint32_t *x, uint32_t *y, int32_t k) {{
    uint32_t acc = 0u;
{c_calls}
    return acc;
}}
"""
    r_calls = "\n".join(
        f"    acc ^= step_mix(x, y, k.wrapping_add({i}));" for i in range(n_calls)
    )
    r_src = f"""#[inline(never)]
pub unsafe fn step_mix(a: *mut u32, b: *mut u32, k: i32) -> u32 {{
    let av = *a;
    let bv = *b;
    let ku = k as u32;
    if (av & 1) != 0 {{
        *a = (av ^ bv).wrapping_add(ku);
    }} else {{
        *a = av.wrapping_add(bv).wrapping_add(ku);
    }}
    *b = (*b).wrapping_add(3);
    (*a).wrapping_add(*b)
}}

pub unsafe fn chain_{n_calls}(x: *mut u32, y: *mut u32, k: i32) -> u32 {{
    let mut acc: u32 = 0;
{r_calls}
    acc
}}
"""
    return c_src, r_src


def _run_one(codebase: Path, n_calls: int) -> dict:
    import os
    import subprocess

    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_dir = t / "c"
        r_dir = t / "rust"
        out = t / "out"
        c_dir.mkdir()
        r_dir.mkdir()
        c_src, r_src = _make_chain_sources(n_calls)
        (c_dir / "chain.c").write_text(c_src)
        (r_dir / "lib.rs").write_text(r_src)

        argv = [
            sys.executable,
            "-m",
            "automatch.pipeline",
            "--project",
            f"chain_{n_calls}",
            "--c-root",
            str(c_dir),
            "--rust-root",
            str(r_dir),
            "--out",
            str(out),
            "--k",
            "1",
            "--rounds",
            "1",
            "--permutations",
            "2",
            "--memory-max-elements",
            "1",
            "--timeout",
            "60",
            "--compositional",
            "--advanced-memory",
        ]
        env = dict(os.environ)
        env["AUTOMATCH_SOLVER_PYTHON"] = sys.executable
        t0 = time.monotonic()
        proc = subprocess.run(argv, cwd=str(codebase), env=env, capture_output=True, text=True, timeout=180)
        wall = round(time.monotonic() - t0, 3)
        if proc.returncode != 0 or not (out / "results.json").is_file():
            return {"status": "ERROR", "returncode": proc.returncode, "wall_seconds": wall, "stderr": proc.stdout[-300:]}
        rows = {r["c_name"]: r for r in json.loads((out / "results.json").read_text())}
        caller = rows[f"chain_{n_calls}"]
        att = caller["attempts"][0] if caller.get("attempts") else {}
        v = att.get("verification") or {}
        solver_sec = 0.0
        max_paths = 0
        terms_created = 0
        terms_folded = 0
        cache_hits = 0
        reuse_modes = []
        att_dir = out / att["artifact_directory"] if att.get("artifact_directory") else None
        if att_dir and att_dir.is_dir():
            for sr in sorted(att_dir.glob("extent-*/solver-result.json")):
                sd = json.loads(sr.read_text())
                solver_sec += float(sd.get("seconds") or 0.0)
                max_paths = max(max_paths, int((sd.get("c") or {}).get("paths") or 0))
                ss = sd.get("solver_stats") or {}
                terms_created += int(ss.get("terms_created") or 0)
                terms_folded += int(ss.get("terms_folded") or 0)
                cache_hits += int(ss.get("cache_hits") or 0)
                for ru in sd.get("summary_reuses") or []:
                    reuse_modes.append(ru.get("reuse_mode", "direct"))
        return {
            "status": caller.get("status"),
            "wall_seconds": wall,
            "caller_solver_seconds": round(solver_sec, 4),
            "caller_max_cfg_paths": max_paths,
            "terms_created": terms_created,
            "terms_folded": terms_folded,
            "cache_hits": cache_hits,
            "reuse_modes": sorted(set(reuse_modes)),
            "reuse_count": len(reuse_modes),
        }


def main():
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_OUT
    out_path.parent.mkdir(parents=True, exist_ok=True)
    report = {"schema_version": 1, "benchmark": "memory_summary_template_scaling", "depths": []}
    for n in [1, 2, 4, 8]:
        print(f"Benchmarking pointer-mutating call chain depth N={n} ...", flush=True)
        r_v12 = _run_one(V12_ROOT, n)
        r_v13 = _run_one(V13_ROOT, n)
        speedup = (
            round(r_v12["caller_solver_seconds"] / r_v13["caller_solver_seconds"], 2)
            if r_v12.get("caller_solver_seconds") and r_v13.get("caller_solver_seconds")
            else None
        )
        entry = {"n_calls": n, "v1.2": r_v12, "v1.3": r_v13, "solver_speedup_x": speedup}
        report["depths"].append(entry)
        print(
            f"  N={n}: v1.2={r_v12['status']} ({r_v12.get('caller_solver_seconds')}s, paths={r_v12.get('caller_max_cfg_paths')}) "
            f"vs v1.3={r_v13['status']} ({r_v13.get('caller_solver_seconds')}s, paths={r_v13.get('caller_max_cfg_paths')}, modes={r_v13.get('reuse_modes')}) speedup={speedup}x",
            flush=True,
        )
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Saved scaling benchmark to {out_path}", flush=True)


if __name__ == "__main__":
    main()
