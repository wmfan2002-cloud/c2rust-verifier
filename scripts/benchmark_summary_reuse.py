#!/usr/bin/env python3
"""Controlled solver-time microbenchmark: Compositional summary reuse vs. full CFG inlining.

Measures exact CFG paths explored and cvc5 solver execution time (5 repeated trials)
when a caller invokes a 3-branch helper k times (k = 2, 4, 6, 8):
  - Without summary reuse (inlined branching CFG -> O(3^k) path explosion)
  - With v1.2 compositional summary reuse (single compiled ITE template -> O(1) caller paths)
"""
from __future__ import annotations

import json
from pathlib import Path
import statistics
import sys
import tempfile
import time

V12_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(V12_ROOT))

from automatch.vendor.memory_ir import verify_memory


def make_helper_ir(name: str = "branch_clamp") -> str:
    return f"""
define i32 @{name}(i32 %x, i32 %lo, i32 %hi) {{
entry:
  %lt = icmp slt i32 %x, %lo
  br i1 %lt, label %ret_lo, label %chk_hi
ret_lo:
  ret i32 %lo
chk_hi:
  %gt = icmp sgt i32 %x, %hi
  br i1 %gt, label %ret_hi, label %ret_x
ret_hi:
  ret i32 %hi
ret_x:
  %mix = xor i32 %x, 165
  ret i32 %mix
}}
"""


def make_inlined_caller_ir(k: int) -> str:
    """Equivalent single-function IR with k sequential 3-branch blocks (full inlining)."""
    lines = ["define i32 @automatch_entry(i32 %x, i32 %lo, i32 %hi) {", "entry:", "  br label %step0"]
    for i in range(k):
        prev = "%x" if i == 0 else f"%acc{i-1}"
        nxt = f"step{i+1}" if i + 1 < k else "done"
        lines.extend([
            f"step{i}:",
            f"  %in{i} = add i32 {prev}, {i + 1}",
            f"  %lt{i} = icmp slt i32 %in{i}, %lo",
            f"  br i1 %lt{i}, label %lo{i}, label %chk{i}",
            f"lo{i}:",
            f"  br label %merge{i}",
            f"chk{i}:",
            f"  %gt{i} = icmp sgt i32 %in{i}, %hi",
            f"  br i1 %gt{i}, label %hi{i}, label %mid{i}",
            f"hi{i}:",
            f"  br label %merge{i}",
            f"mid{i}:",
            f"  %m{i} = xor i32 %in{i}, 165",
            f"  br label %merge{i}",
            f"merge{i}:",
            f"  %val{i} = phi i32 [ %lo, %lo{i} ], [ %hi, %hi{i} ], [ %m{i}, %mid{i} ]",
            f"  %acc{i} = xor i32 {prev}, %val{i}",
            f"  br label %{nxt}",
        ])
    lines.extend(["done:", f"  ret i32 %acc{k-1}", "}"])
    return "\n".join(lines) + "\n"


def make_compositional_caller_ir(k: int, callee_name: str = "branch_clamp") -> str:
    """Caller IR that calls @branch_clamp k times via compositional summary reuse."""
    lines = [
        make_helper_ir(callee_name).strip(),
        "",
        "define i32 @automatch_entry(i32 %x, i32 %lo, i32 %hi) {",
        "entry:",
    ]
    for i in range(k):
        prev = "%x" if i == 0 else f"%acc{i-1}"
        lines.append(f"  %in{i} = add i32 {prev}, {i + 1}")
        lines.append(f"  %val{i} = call i32 @{callee_name}(i32 %in{i}, i32 %lo, i32 %hi)")
        lines.append(f"  %acc{i} = xor i32 {prev}, %val{i}")
    lines.append(f"  ret i32 %acc{k-1}")
    lines.append("}")
    return "\n".join(lines) + "\n"


def make_summary(callee_name: str = "branch_clamp") -> dict:
    entry_ir = make_helper_ir("automatch_entry")
    return {
        "summary_id": "bench_summary_branch_clamp",
        "c_name": callee_name,
        "rust_name": callee_name,
        "rust_qualified_name": callee_name,
        "relation_kind": "scalar",
        "composition_depth": 0,
        "preconditions": {
            "c_input_types": ["i32", "i32", "i32"],
            "rust_argument_indices": [0, 1, 2],
            "input_ranges": [],
            "enum_domains": [],
        },
        "postconditions": {
            "output_type": "i32",
            "canonical_entry_ir": entry_ir,
        },
    }


def main() -> int:
    out_path = V12_ROOT.parents[1] / "outputs" / "v12" / "summary_reuse_timing.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    summary = make_summary("branch_clamp")
    trials = 5
    rows = []

    with tempfile.TemporaryDirectory() as td:
        tmp = Path(td)
        for k in (2, 4, 6, 8):
            inlined_ir = make_inlined_caller_ir(k)
            comp_ir = make_compositional_caller_ir(k, "branch_clamp")

            inlined_times = []
            inlined_status = None
            inlined_paths = None
            inlined_reason = None
            for t in range(trials):
                r = verify_memory(inlined_ir, inlined_ir, "automatch_entry", [], 30000, tmp / f"inl_{k}_{t}.smt2")
                inlined_times.append(r["seconds"])
                inlined_status = r["status"]
                inlined_paths = r.get("c", {}).get("paths")
                inlined_reason = r.get("reason")

            comp_times = []
            comp_status = None
            comp_paths = None
            comp_reuses = 0
            for t in range(trials):
                r = verify_memory(
                    comp_ir, comp_ir, "automatch_entry", [], 30000, tmp / f"comp_{k}_{t}.smt2",
                    callee_summaries=[summary],
                )
                comp_times.append(r["seconds"])
                comp_status = r["status"]
                comp_paths = r.get("c", {}).get("paths")
                comp_reuses = len(r.get("summary_reuses", []))

            inl_mean = round(statistics.mean(inlined_times), 4)
            comp_mean = round(statistics.mean(comp_times), 4)
            speedup = round(inl_mean / comp_mean, 2) if (comp_mean > 0 and inlined_status == "PROVED_SCOPED") else None
            row = {
                "calls_k": k,
                "trials": trials,
                "without_reuse": {
                    "status": inlined_status,
                    "reason": inlined_reason,
                    "cfg_paths_per_side": inlined_paths,
                    "solver_seconds_trials": inlined_times,
                    "solver_seconds_mean": inl_mean,
                },
                "with_summary_reuse": {
                    "status": comp_status,
                    "cfg_paths_per_side": comp_paths,
                    "ir_call_sites_summarized": comp_reuses,
                    "solver_seconds_trials": comp_times,
                    "solver_seconds_mean": comp_mean,
                },
                "speedup_ratio": speedup,
            }
            rows.append(row)
            print(
                f"k={k}: without_reuse={inlined_status} (paths={inlined_paths}, mean={inl_mean:.4f}s) | "
                f"with_reuse={comp_status} (paths={comp_paths}, sites={comp_reuses}, mean={comp_mean:.4f}s) | "
                f"speedup={speedup}x",
                flush=True,
            )

    payload = {
        "schema_version": 1,
        "benchmark": "compositional_summary_reuse_vs_cfg_inlining",
        "helper": "3-branch clamp_mix(i32, i32, i32) -> i32",
        "trials_per_point": trials,
        "results": rows,
    }
    out_path.write_text(json.dumps(payload, indent=2) + "\n")
    print(f"Saved {out_path}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
