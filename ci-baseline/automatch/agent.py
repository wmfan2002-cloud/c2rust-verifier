"""LLM agent that refines deterministic candidates into structured mappings.

The agent sees a C function, a shortlist of Rust candidates, and the argument
lists of both. It returns a machine-checkable JSON object: either a concrete
mapping (with an argument correspondence and rationale) or an explicit
no-match / uncertain verdict. The pipeline never interprets a missing answer
as agreement.
"""

from __future__ import annotations

import json

from .extract import Function
from .llm import LLMConfig, LLMError, complete


SYSTEM = (
    "You pair C functions with their semantically equivalent Rust translations, "
    "even when names, control flow, and data structures differ. You return strict "
    "JSON only. You never claim a match you cannot justify. Prefer `status` "
    "\"matched\" only with a clear argument mapping; use \"uncertain\" or "
    "\"no_match\" otherwise."
)


def _sig(fn: Function) -> str:
    params = ", ".join(f"{p.name}: {p.type}" for p in fn.params)
    return f"{fn.name}({params}) -> {fn.return_type or '()'}"


def build_messages(c_fn: Function, candidates: list[dict], rust: dict[str, Function]) -> list[dict]:
    lines = [
        f"C function (file {c_fn.file}):",
        "```c",
        _sig(c_fn),
        (c_fn.body or "/* body unavailable */")[:1800],
        "```",
        "Candidate Rust functions:",
    ]
    for idx, cand in enumerate(candidates):
        r_fn = rust.get(cand["rust_function"])
        if r_fn is None:
            continue
        lines += [
            f"[{idx}] {cand['rust_function']} (file {r_fn.file}, rank score {cand['score']})",
            "```rust",
            _sig(r_fn),
            (r_fn.body or "// body unavailable")[:1800],
            "```",
        ]
    lines += [
        "Return JSON with exactly this shape:",
        '{"status":"matched|uncertain|no_match","match_index":<int or null>,',
        '"confidence":0.0,"argument_mapping":[{"c_arg":"...","rust_arg":"...","note":"..."}],',
        '"rationale":"one sentence"}.',
        "`match_index` refers to the [idx] above. For `no_match`, set match_index null and empty argument_mapping.",
    ]
    return [
        {"role": "system", "content": SYSTEM},
        {"role": "user", "content": "\n".join(lines)},
    ]


def _validate(result: dict) -> dict:
    status = result.get("status")
    if status not in ("matched", "uncertain", "no_match"):
        raise ValueError("invalid status")
    result["match_index"] = result.get("match_index")
    result["argument_mapping"] = result.get("argument_mapping") or []
    result["confidence"] = float(result.get("confidence", 0.0))
    result["rationale"] = str(result.get("rationale", ""))
    return result


def refine_one(
    c_fn: Function,
    candidates: list[dict],
    rust: dict[str, Function],
    config: LLMConfig,
) -> dict:
    if not candidates:
        return {
            "c_function": c_fn.name,
            "status": "no_match",
            "match_index": None,
            "confidence": 0.0,
            "argument_mapping": [],
            "rationale": "No deterministic candidate cleared the threshold.",
            "source": "deterministic",
        }
    messages = build_messages(c_fn, candidates, rust)
    try:
        raw = complete(messages, config, json_mode=True)
        result = _validate(raw)
    except (LLMError, ValueError) as exc:
        return {
            "c_function": c_fn.name,
            "status": "uncertain",
            "match_index": None,
            "confidence": 0.0,
            "argument_mapping": [],
            "rationale": f"Agent call failed: {exc}",
            "source": "error",
        }
    result["c_function"] = c_fn.name
    result["source"] = "agent"
    index = result.get("match_index")
    if result["status"] == "matched" and isinstance(index, int) and 0 <= index < len(candidates):
        result["rust_function"] = candidates[index]["rust_function"]
    else:
        result["rust_function"] = None
    return result


def refine(
    c_fns: list[Function],
    deterministic: list[dict],
    rust: dict[str, Function],
    config: LLMConfig,
) -> list[dict]:
    by_c = {row["c_function"]: row for row in deterministic}
    rust_lookup = {fn.name: fn for fn in rust.values()}
    mappings = []
    for c_fn in c_fns:
        candidates = by_c.get(c_fn.name, {}).get("candidates", [])
        mappings.append(refine_one(c_fn, candidates, rust_lookup, config))
    return mappings


def to_json(mappings: list[dict]) -> str:
    return json.dumps(mappings, indent=2)
