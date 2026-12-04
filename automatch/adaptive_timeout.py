"""Complexity-aware adaptive per-query SMT timeout scheduler (v1.5).

Allocates fast initial SMT timeouts for simple/straight-line queries so
intractable formulas fail fast instead of burning full budgets, while granting
generous budgets (and optional single-step escalation) for high-complexity
heap-graph, string, ownership, I/O, and induction queries.

SOUNDNESS: Timeouts only shorten or bound waiting time; a timeout always yields
`UNKNOWN`, never `PROVED_SCOPED` or `DIFFERENT`.
"""
from __future__ import annotations

from dataclasses import dataclass

_CONTRACT_TIER_WEIGHT = {
    "scalar": 0.35,
    "range": 0.40,
    "char_byte": 0.35,
    "finite_domain": 0.30,
    "ptr_option": 0.50,
    "record_return": 0.55,
    "state_record": 0.65,
    "bounded_buffer": 0.65,
    "bounded_pointer": 0.75,
    "bounded_string": 0.80,
    "bounded_ownership": 0.80,
    "bounded_stream_io": 0.80,
    "bounded_heap_graph": 1.00,
    "unbounded_induction": 1.00,
}


@dataclass(frozen=True)
class TimeoutPlan:
    initial_ms: int
    max_ms: int
    complexity_score: float
    tier: str
    adaptive_enabled: bool

    def escalated_ms(self, current_ms: int) -> int | None:
        """Return next escalated timeout (2.5x, capped at max_ms), or None if at cap."""
        if not self.adaptive_enabled or current_ms >= self.max_ms:
            return None
        nxt = min(self.max_ms, max(current_ms + 2000, int(current_ms * 2.5)))
        return nxt if nxt > current_ms else None

    def to_dict(self) -> dict:
        return {
            "enabled": self.adaptive_enabled,
            "tier": self.tier,
            "complexity_score": round(self.complexity_score, 3),
            "initial_timeout_ms": self.initial_ms,
            "max_timeout_ms": self.max_ms,
        }


def compute_adaptive_timeout(
    *,
    base_timeout_ms: int,
    contract_kind: str = "scalar",
    ir_lines: int = 0,
    branch_count: int = 0,
    has_loops: bool = False,
    has_heap: bool = False,
    adaptive: bool = True,
    min_timeout_ms: int = 1500,
) -> TimeoutPlan:
    """Compute a complexity-aware initial & ceiling timeout in milliseconds."""
    cap = max(min_timeout_ms, int(base_timeout_ms))
    if not adaptive:
        return TimeoutPlan(
            initial_ms=cap,
            max_ms=cap,
            complexity_score=1.0,
            tier="fixed",
            adaptive_enabled=False,
        )

    weight = _CONTRACT_TIER_WEIGHT.get(contract_kind, 0.70)
    # Add structural IR complexity factors (bounded to [0, 0.45])
    ir_factor = min(0.25, (max(0, int(ir_lines)) / 400.0) * 0.25)
    br_factor = min(0.15, (max(0, int(branch_count)) / 24.0) * 0.15)
    loop_factor = 0.20 if has_loops else 0.0
    heap_factor = 0.20 if has_heap else 0.0
    score = min(1.0, weight + ir_factor + br_factor + loop_factor + heap_factor)

    if score <= 0.45:
        tier = "fast"
    elif score <= 0.75:
        tier = "medium"
    else:
        tier = "full"

    initial = max(min_timeout_ms, min(cap, int(round(cap * score))))
    return TimeoutPlan(
        initial_ms=initial,
        max_ms=cap,
        complexity_score=score,
        tier=tier,
        adaptive_enabled=True,
    )


def estimate_ir_complexity(ir_text: str) -> dict:
    """Cheaply estimate IR instruction/branch/loop density without full parsing."""
    if not ir_text:
        return {"ir_lines": 0, "branch_count": 0, "has_loops": False, "has_heap": False}
    lines = ir_text.splitlines()
    branches = 0
    labels_seen: set[str] = set()
    has_loops = False
    has_heap = False
    for ln in lines:
        s = ln.strip()
        if s.endswith(":") and not s.startswith(";"):
            labels_seen.add(s[:-1])
        elif s.startswith("br i1 ") or s.startswith("switch "):
            branches += 1
        if ("br label %" in s or ", label %" in s) and not has_loops:
            for lbl in labels_seen:
                if f"%{lbl}" in s:
                    has_loops = True
                    break
        if not has_heap and any(tok in s for tok in ("@malloc(", "@calloc(", "@realloc(", "@free(", "__rust_alloc")):
            has_heap = True
    return {
        "ir_lines": len(lines),
        "branch_count": branches,
        "has_loops": has_loops,
        "has_heap": has_heap,
    }
