"""Deterministic candidate ranking for C/Rust function correspondences.

The deterministic ranker is deliberately conservative: it produces top-K
candidate pairs with a numeric score but never certifies a match. It exists so
the pipeline runs without an LLM and so the agent has a shortlist to reason
about instead of the whole cross product.
"""

from __future__ import annotations

import re
from typing import Iterable

from .extract import Function, normalize_name


def _tokens(name: str) -> set[str]:
    return set(t for t in re.split(r"[^A-Za-z0-9]+", name.lower()) if t)


def name_similarity(c_name: str, r_name: str) -> float:
    c, r = c_name.lower().lstrip("_"), r_name.lower().lstrip("_")
    if c == r:
        return 1.0
    ct, rt = _tokens(c), _tokens(r)
    if not ct or not rt:
        return 0.0
    jaccard = len(ct & rt) / len(ct | rt)
    containment = len(ct & rt) / min(len(ct), len(rt))
    prefix = 1.0 if c.startswith(r) or r.startswith(c) else 0.0
    return 0.45 * jaccard + 0.35 * containment + 0.20 * prefix


def _arity_match(c_fn: Function, r_fn: Function) -> float:
    # Methods take `self`; the stored params already omit it.
    if not c_fn.params and not r_fn.params:
        return 1.0
    if len(c_fn.params) == len(r_fn.params):
        return 1.0
    return max(0.0, 1.0 - 0.25 * abs(len(c_fn.params) - len(r_fn.params)))


def _neighbor_similarity(c_fn: Function, r_fn: Function) -> float:
    c = {normalize_name(n) for n in c_fn.callees}
    r = {normalize_name(n) for n in r_fn.callees}
    if not c or not r:
        return 0.5
    return len(c & r) / len(c | r)


def _return_compat(c_fn: Function, r_fn: Function) -> float:
    c_ret = c_fn.return_type.lower()
    r_ret = r_fn.return_type.lower()
    if not c_ret or not r_ret:
        return 0.5
    if ("void" in c_ret) == ("()" in r_ret or r_ret in ("unit", "()")):
        return 1.0
    c_num = re.search(r"\b(int|char|short|long|float|double|size_t|u?int\d+_t)\b", c_ret)
    r_num = re.search(r"\b(bool|u\d+|i\d+|usize|isize|f\d+)\b", r_ret)
    if c_num and r_num:
        return 0.8
    if ("*" in c_ret) == (r_ret.startswith("&") or "Vec" in r_ret or "Option" in r_ret or "Result" in r_ret):
        return 0.6
    return 0.3


def score(c_fn: Function, r_fn: Function) -> float:
    return (
        0.42 * name_similarity(c_fn.name, r_fn.name)
        + 0.20 * _arity_match(c_fn, r_fn)
        + 0.20 * _neighbor_similarity(c_fn, r_fn)
        + 0.18 * _return_compat(c_fn, r_fn)
    )


def rank_candidates(c_fn: Function, rust: Iterable[Function], k: int = 6) -> list[dict]:
    scored = []
    for r_fn in rust:
        s = score(c_fn, r_fn)
        if s > 0.08:
            scored.append((s, r_fn))
    scored.sort(key=lambda pair: pair[0], reverse=True)
    out = []
    for s, r_fn in scored[:k]:
        out.append(
            {
                "c_function": c_fn.name,
                "rust_function": r_fn.name,
                "rust_file": r_fn.file,
                "score": round(s, 4),
                "components": {
                    "name": round(name_similarity(c_fn.name, r_fn.name), 4),
                    "arity": round(_arity_match(c_fn, r_fn), 4),
                    "neighbors": round(_neighbor_similarity(c_fn, r_fn), 4),
                    "return": round(_return_compat(c_fn, r_fn), 4),
                },
            }
        )
    return out


def deterministic(c_fns: Iterable[Function], r_fns: Iterable[Function], k: int = 6) -> list[dict]:
    rust = list(r_fns)
    rows = []
    for c_fn in c_fns:
        rows.append(
            {
                "c_function": c_fn.name,
                "c_file": c_fn.file,
                "c_signature": f"{c_fn.return_type} {c_fn.name}("
                + ", ".join(f"{p.type} {p.name}".strip() for p in c_fn.params)
                + ")",
                "candidates": rank_candidates(c_fn, rust, k),
            }
        )
    return rows
