"""Independent Executable C-Oracle Adjudicator for Translator-Generated Rust Unit Tests (v1.7).

PROBLEM:
  LLM-transpiled C-to-Rust crates frequently ship translator-generated `#[cfg(test)]`
  unit tests that assert *divergent, non-C* Rust behavior (e.g., returning `Err` on `'N'`
  DNA bases when C maps `'N'` to `0`, or asserting swapped bin-tree child dimensions).
  Blindly ignoring failing unit tests compromises regression safety, while blindly
  enforcing contradictory unit tests permanently blocks sound C-equivalent repairs.

SOUNDNESS SOLUTION (FAIL-CLOSED EXECUTABLE ADJUDICATION):
  When a candidate library patch compiles cleanly and strictly improves `repair_val`
  differential fuzzing (0 regressions, 0 panics) yet fails a small set of Cargo unit
  tests F, each failing test t in F is adjudicated independently against the REAL
  compiled C repository under ASan + UBSan:
    1. Extract exact Rust unit test source and actual Cargo assertion panic output.
    2. Obtain a standalone C probe calling the real frozen C repository function(s) on
       the exact concrete inputs used by Rust test t.
    3. Statically verify the C probe:
         - Calls a real function defined in the frozen C repository (never redefines it).
         - Contains no unsafe shell/process primitives.
         - Prints `C_ACTUAL=` dynamically via a printf format specifier (never hardcoded).
    4. Compile the C probe linked against the real frozen C sources with
       `clang -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all` and run it.
    5. Verify mechanically that:
         - C oracle executed cleanly (exit code 0, zero ASan/UBSan errors).
         - `C_ACTUAL != RUST_TEST_EXPECTED` (real C oracle contradicts the Rust unit test).
         - `C_ACTUAL == PATCHED_RUST_ACTUAL` (real C oracle agrees with patched Rust).
         - `RUST_TEST_EXPECTED` / `PATCHED_RUST_ACTUAL` are grounded in the actual Cargo
           panic message or Rust unit test source.
    6. Fail-closed default: ANY failure, C UB/crash, or agreement between C and the Rust
       unit test classifies t as `LEGITIMATE_REGRESSION`, blocking the patch.

  Confirmed contradictions are recorded with full executable evidence in
  `adjudicated-test-conflicts.json` and skipped ONLY via `cargo test -- --skip <exact_path>`
  in the isolated repair sandbox; original sources and `#[cfg(test)]` are NEVER edited.
"""
from __future__ import annotations

import copy
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
from typing import Callable

from .fuzz_localize import extract_c_functions

ADJUDICATOR_SYSTEM = (
    "You are an independent C-oracle test adjudicator for a C-to-Rust equivalence verifier. "
    "A candidate Rust patch improved differential fuzzing against the original C implementation "
    "but caused a Rust unit test to fail. Your job is to determine whether the failing Rust unit "
    "test is a LEGITIMATE_REGRESSION (the C implementation agrees with the Rust unit test) OR a "
    "C_ORACLE_CONTRADICTION (the translator-generated Rust unit test contradicts the real C implementation). "
    "If and ONLY if it is a C_ORACLE_CONTRADICTION, generate a minimal, self-contained C probe program "
    "that #includes the real C header/source, calls the real C repository function(s) on the exact "
    "concrete inputs from the failing Rust unit test, and prints three lines:\n"
    "  C_ACTUAL=<dynamically formatted value computed from the C call using printf % specifiers>\n"
    "  RUST_TEST_EXPECTED=<what the Rust unit test asserted>\n"
    "  PATCHED_RUST_ACTUAL=<what the patched Rust code actually produced>\n"
    "CRITICAL FORMATTING RULE: Use the EXACT SAME compact canonical string format (e.g., `OK:1,0,0;2,1,2;1,2,3` "
    "or `x=0,y=50,w=100,h=50` or `0`) for BOTH `C_ACTUAL` (formatted dynamically via printf `%` specifiers from "
    "the C result) AND `PATCHED_RUST_ACTUAL` so exact equality `C_ACTUAL == PATCHED_RUST_ACTUAL` can be verified "
    "mechanically! Do NOT mix C struct syntax in C_ACTUAL with Rust Debug syntax in PATCHED_RUST_ACTUAL. "
    "NEVER mock or redefine C repository functions. NEVER hardcode C_ACTUAL without calling the real C function. "
    "Return strict JSON only."
)

_FORBIDDEN_C_PATTERNS = (
    r"\bsystem\s*\(",
    r"\bpopen\s*\(",
    r"\bexec[lv][pe]?\s*\(",
    r"\bfork\s*\(",
    r"\bunlink\s*\(",
    r"\bremove\s*\(",
    r"\brename\s*\(",
)


def parse_cargo_failing_tests(stdout: str, stderr: str) -> list[dict]:
    """Parse exact failing unit test paths, panic excerpts, and left/right values from `cargo test`."""
    combined = stdout + "\n" + stderr
    # Collect exact failing test names from every `failures:\n    <name>\n` summary block
    failed_names: list[str] = []
    seen: set[str] = set()
    for m in re.finditer(r"failures:\n((?:    [^\n]+\n)+)\ntest result:", combined):
        for line in m.group(1).splitlines():
            name = line.strip()
            if name and name not in seen and " " not in name:
                seen.add(name)
                failed_names.append(name)

    # Also catch `test <path> ... FAILED` lines in case summary block was truncated
    for m in re.finditer(r"^test\s+([^\s]+)\s+\.\.\.\s+FAILED\b", combined, re.M):
        name = m.group(1).strip()
        if name and name not in seen:
            seen.add(name)
            failed_names.append(name)

    # Extract per-test panic output blocks `---- <name> stdout ----\n...`
    blocks: dict[str, str] = {}
    block_re = re.compile(r"----\s+([^\s]+)\s+stdout\s+----\n(.*?)(?=\n----\s+[^\s]+\s+stdout|\nfailures:\n|\Z)", re.S)
    for bm in block_re.finditer(combined):
        tname = bm.group(1).strip()
        blocks[tname] = bm.group(2).strip()[:900]

    records: list[dict] = []
    for name in failed_names:
        excerpt = blocks.get(name, "")
        left_m = re.search(r"^\s*left:\s*(.+)$", excerpt, re.M)
        right_m = re.search(r"^\s*right:\s*(.+)$", excerpt, re.M)
        records.append({
            "test_path": name,
            "fn_name": name.split("::")[-1],
            "panic_excerpt": excerpt,
            "left": left_m.group(1).strip() if left_m else "",
            "right": right_m.group(1).strip() if right_m else "",
        })
    return records


def _find_matching_brace(text: str, open_idx: int) -> int:
    n = len(text)
    depth = 0
    i = open_idx
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if ch == "/" and nxt == "/":
            nl = text.find("\n", i + 2)
            i = n if nl == -1 else nl + 1
            continue
        if ch == "/" and nxt == "*":
            end = text.find("*/", i + 2)
            i = n if end == -1 else end + 2
            continue
        if ch == '"':
            i += 1
            while i < n:
                if text[i] == "\\":
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                i += 1
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return -1


def extract_rust_unit_test_source(rust_root: Path, test_path: str) -> dict | None:
    """Locate the exact Rust `#[test]` function source for `test_path` (e.g. `core::algorithm::tests::test_bin_node_split`)."""
    rust_root = Path(rust_root).resolve()
    fn_name = test_path.split("::")[-1]
    mod_parts = [p for p in test_path.split("::")[:-1] if p not in ("tests", "test")]
    pat = re.compile(rf"(?m)^[ \t]*#\[test\](?:[ \t]*\n[ \t]*#\[[^\]]+\])*\s+(?:pub\s+)?fn\s+{re.escape(fn_name)}\s*\(")

    candidates: list[tuple[int, dict]] = []
    for search_root in (rust_root / "src", rust_root / "tests"):
        if not search_root.is_dir():
            continue
        for rs in sorted(search_root.rglob("*.rs")):
            text = rs.read_text(encoding="utf-8", errors="ignore")
            m = pat.search(text)
            if not m:
                continue
            brace = text.find("{", m.end())
            if brace < 0:
                continue
            close = _find_matching_brace(text, brace)
            if close < 0:
                continue
            rel = rs.relative_to(rust_root).as_posix()
            # Score file path match against module path segments
            score = sum(1 for mp in mod_parts if mp in rel)
            start_line = text[:m.start()].count("\n") + 1
            end_line = text[:close].count("\n") + 1
            candidates.append((
                score,
                {
                    "file": rel,
                    "fn_name": fn_name,
                    "test_path": test_path,
                    "start_line": start_line,
                    "end_line": end_line,
                    "source": text[m.start(): close + 1][:3500],
                },
            ))
    if not candidates:
        return None
    candidates.sort(key=lambda x: -x[0])
    return candidates[0][1]


def _extract_json_obj(raw: str) -> dict | None:
    raw = raw.strip()
    if raw.startswith("```"):
        raw = re.sub(r"^```(?:json)?\s*", "", raw)
        raw = re.sub(r"\s*```$", "", raw)
    try:
        obj = json.loads(raw)
        return obj if isinstance(obj, dict) else None
    except Exception:
        pass
    # Fallback: largest balanced `{...}`
    start = raw.find("{")
    end = raw.rfind("}")
    if start >= 0 and end > start:
        try:
            obj = json.loads(raw[start: end + 1])
            return obj if isinstance(obj, dict) else None
        except Exception:
            return None
    return None


def _strip_c_comments(code: str) -> str:
    code = re.sub(r"/\*.*?\*/", " ", code, flags=re.S)
    code = re.sub(r"//[^\n]*", " ", code)
    return code


def _static_verify_c_probe(
    probe_code: str,
    called_symbol: str,
    real_c_symbols: set[str],
    header_only: bool,
) -> tuple[bool, str]:
    """Verify the untrusted C probe calls a real C repo symbol dynamically and safely."""
    if not probe_code or len(probe_code) > 25000:
        return False, "empty_or_oversized_probe"
    clean = _strip_c_comments(probe_code)
    for pat in _FORBIDDEN_C_PATTERNS:
        if re.search(pat, clean):
            return False, f"forbidden_c_call:{pat}"
    if not called_symbol or called_symbol not in real_c_symbols:
        return False, f"symbol_not_in_c_repo:{called_symbol}"
    # Must actually call the symbol
    if not re.search(rf"\b{re.escape(called_symbol)}\s*\(", clean):
        return False, f"probe_never_calls:{called_symbol}"
    # Must NOT redefine the C repository function inside the probe
    # (allow prototype ending in `;`, disallow definition with `{`)
    redef = re.search(
        rf"(?m)^[ \t]*(?:static\s+|inline\s+|extern\s+)*[A-Za-z_][\w\s\*]*\b{re.escape(called_symbol)}\s*\([^;{{}}]*\)\s*\{{",
        clean,
    )
    if redef:
        return False, f"probe_redefines_c_symbol:{called_symbol}"
    # Must NOT `#define <called_symbol>`
    if re.search(rf"(?m)^\s*#\s*define\s+{re.escape(called_symbol)}\b", clean):
        return False, f"probe_macro_overrides:{called_symbol}"
    # Must include or link real C repo code; for header-only libs, must #include a repo header
    if header_only and not re.search(r'#\s*include\s*"[^"]+"', clean):
        return False, "header_only_probe_missing_local_include"
    # `C_ACTUAL=` MUST be printed dynamically with a printf/fprintf format specifier (`%`) rather than hardcoded literal
    c_actual_prints = re.findall(r'(?:f?printf)\s*\([^;]*?"[^"]*C_ACTUAL=([^"\n]*)', clean)
    if not c_actual_prints:
        return False, "missing_C_ACTUAL_printf"
    if not any("%" in fmt for fmt in c_actual_prints):
        return False, "hardcoded_C_ACTUAL_without_format_specifier"
    return True, "ok"


def _norm_val(s: str) -> str:
    s = s.strip().strip('"').strip("'")
    s = re.sub(r"\s+", " ", s)
    return s.lower()


def _tokens_for_grounding(val: str) -> list[str]:
    """Extract informative tokens from a value literal to ground against Rust test source or panic output."""
    toks = re.findall(r"-?\d+(?:\.\d+)?|[A-Za-z_][A-Za-z0-9_]{2,}", val)
    return [t.lower() for t in toks if t.lower() not in ("the", "and", "for", "with", "true", "false") or t.lower() in ("true", "false")]


def _is_grounded(expected: str, actual: str, test_rec: dict, test_source: str) -> tuple[bool, str]:
    """Verify RUST_TEST_EXPECTED and PATCHED_RUST_ACTUAL are grounded in the real Cargo panic or Rust test source."""
    panic_l = (test_rec.get("panic_excerpt") or "").lower()
    left_l = (test_rec.get("left") or "").lower()
    right_l = (test_rec.get("right") or "").lower()
    src_l = (test_source or "").lower()
    combined_ctx = f"{panic_l}\n{left_l}\n{right_l}\n{src_l}"

    exp_toks = _tokens_for_grounding(expected)
    act_toks = _tokens_for_grounding(actual)

    # Check expected grounding: at least one concrete numeric or identifier token matches test source/panic,
    # OR expected indicates Err/error/None and the test asserts is_err/Err/is_none.
    exp_ok = False
    if any(t in combined_ctx for t in exp_toks):
        exp_ok = True
    elif any(k in expected.lower() for k in ("err", "invalid", "fail", "none", "null")) and any(
        k in combined_ctx for k in ("is_err", "err(", "is_none", "should_panic", "invalid", "error")
    ):
        exp_ok = True

    if not exp_ok:
        return False, f"expected_not_grounded_in_test_or_panic: {expected!r}"

    # If Cargo printed explicit `left:` and `right:` assertion values, verify actual or expected aligns with left/right
    if left_l and right_l:
        # Either actual matches left/right numbers, OR expected matches left/right numbers
        lr_text = f"{left_l} {right_l}"
        lr_nums = set(re.findall(r"-?\d+(?:\.\d+)?", lr_text))
        exp_nums = set(re.findall(r"-?\d+(?:\.\d+)?", expected.lower()))
        act_nums = set(re.findall(r"-?\d+(?:\.\d+)?", actual.lower()))
        if lr_nums and (exp_nums or act_nums):
            if not ((exp_nums & lr_nums) or (act_nums & lr_nums)):
                return False, f"values_disjoint_from_cargo_left_right: left={left_l!r} right={right_l!r} exp={expected!r} act={actual!r}"
        elif act_toks and not any(t in lr_text or t in combined_ctx for t in act_toks):
            # Allow structured multi-field actuals if expected was grounded in left/right
            if not any(t in lr_text for t in exp_toks):
                return False, f"neither_expected_nor_actual_in_left_right: left={left_l!r} right={right_l!r}"

    return True, "ok"


def _compile_and_run_c_probe(
    probe_code: str,
    harness_spec: dict,
    c_root: Path,
    work_dir: Path,
    timeout_s: float = 15.0,
) -> dict:
    """Compile and execute the C oracle probe linked against frozen C repository sources under ASan+UBSan."""
    work_dir.mkdir(parents=True, exist_ok=True)
    probe_c = work_dir / "adjudicate_probe.c"
    probe_bin = work_dir / "adjudicate_probe"
    probe_c.write_text(probe_code, encoding="utf-8")

    c_sources = [c_root / rel for rel in harness_spec.get("c_sources", [])]
    c_includes = [c_root / rel for rel in harness_spec.get("c_includes", ["."])] + [c_root]
    c_flags = list(harness_spec.get("c_flags", []))

    cmd = [
        "clang", "-O1", "-g",
        "-fsanitize=address,undefined", "-fno-sanitize-recover=all",
    ]
    for inc in c_includes:
        cmd.extend(["-I", str(inc)])
    cmd.extend(c_flags)
    cmd.append(str(probe_c))
    clean_probe = _strip_c_comments(probe_code)
    for src in c_sources:
        # Avoid duplicate-symbol link errors if probe directly #includes a .c file (e.g. to invoke a static C helper)
        if re.search(rf'#\s*include\s*"[^"]*\b{re.escape(src.name)}"', clean_probe):
            continue
        cmd.append(str(src))
    cmd.extend(["-lm", "-o", str(probe_bin)])

    try:
        comp = subprocess.run(cmd, capture_output=True, text=True, timeout=30.0)
    except subprocess.TimeoutExpired:
        return {"ok": False, "stage": "compile", "error": "clang compile timeout"}
    if comp.returncode != 0:
        return {
            "ok": False,
            "stage": "compile",
            "error": (comp.stderr or comp.stdout)[-600:],
            "cmd": cmd,
        }

    env = dict(os.environ)
    env["ASAN_OPTIONS"] = "detect_leaks=0:abort_on_error=1"
    env["UBSAN_OPTIONS"] = "print_stacktrace=1:halt_on_error=1"
    try:
        run = subprocess.run([str(probe_bin)], env=env, capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        return {"ok": False, "stage": "execute", "error": "c probe execution timeout"}

    stderr = run.stderr or ""
    if run.returncode != 0 or "Sanitizer" in stderr or "runtime error:" in stderr:
        return {
            "ok": False,
            "stage": "execute",
            "returncode": run.returncode,
            "stdout": run.stdout[:600],
            "stderr": stderr[-600:],
            "error": f"c_oracle_failed_or_ub (rc={run.returncode})",
        }
    return {
        "ok": True,
        "returncode": 0,
        "stdout": run.stdout,
        "stderr": stderr[:400],
        "cmd": cmd,
    }


def _collect_c_context(harness_spec: dict, c_root: Path) -> tuple[dict[str, str], set[str], bool]:
    """Gather C oracle source/header snippets and exact defined C function symbol set."""
    c_funcs, _ = extract_c_functions(c_root, harness_spec)
    real_symbols = {f["name"] for f in c_funcs}
    # Also scan header macros/inline functions for header-only libraries
    c_snippets: dict[str, str] = {}
    cov_names = set(harness_spec.get("coverage_files") or [])
    for rel in harness_spec.get("c_sources", [])[:3]:
        p = c_root / rel
        if p.is_file():
            c_snippets[rel] = p.read_text(encoding="utf-8", errors="ignore")[:18000]
    for p in sorted(c_root.rglob("*.h")):
        rel = p.relative_to(c_root).as_posix()
        if p.name in cov_names or rel not in c_snippets:
            if len(c_snippets) < 4 or p.name in cov_names:
                txt = p.read_text(encoding="utf-8", errors="ignore")[:16000]
                c_snippets[rel] = txt
                # Pick up static inline / macro function definitions in headers
                for fm in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*\([^;{}]*\)\s*\{", _strip_c_comments(txt)):
                    name = fm.group(1)
                    if name not in ("if", "for", "while", "switch", "return", "sizeof"):
                        real_symbols.add(name)
    header_only = len(harness_spec.get("c_sources") or []) == 0
    return c_snippets, real_symbols, header_only


def _call_adjudicator_llm(
    messages: list[dict],
    llm_config,
    transport: Callable[[list[dict], object], dict] | None = None,
) -> tuple[dict | None, dict]:
    t0 = time.monotonic()
    if transport is not None:
        raw = transport(messages, llm_config)
        if isinstance(raw, dict):
            return raw, {"ok": True, "seconds": round(time.monotonic() - t0, 3), "mock": True}
        return _extract_json_obj(str(raw)), {"ok": True, "seconds": round(time.monotonic() - t0, 3), "mock": True}

    if llm_config is None:
        return None, {"ok": False, "error": "no_llm_config"}

    from .llm import complete, get_client, LLMError

    try:
        get_client(llm_config)
        task = copy.copy(llm_config)
        task.task = "fuzz_unit_test_adjudication"
        raw = complete(messages, task, json_mode=True)
        if hasattr(task, "_client") and task._client is not None:
            llm_config._client = task._client
        usage = dict(getattr(getattr(llm_config, "_client", None), "usage", {}) or {})
        parsed = raw if isinstance(raw, dict) else _extract_json_obj(str(raw))
        return parsed, {
            "ok": parsed is not None,
            "seconds": round(time.monotonic() - t0, 3),
            "usage": usage,
            "error": None if parsed is not None else "invalid_json",
        }
    except LLMError as exc:
        usage = dict(getattr(getattr(llm_config, "_client", None), "usage", {}) or {})
        return None, {
            "ok": False,
            "seconds": round(time.monotonic() - t0, 3),
            "error": f"LLMError: {exc}",
            "usage": usage,
        }
    except Exception as exc:
        usage = dict(getattr(getattr(llm_config, "_client", None), "usage", {}) or {})
        return None, {
            "ok": False,
            "seconds": round(time.monotonic() - t0, 3),
            "error": f"{type(exc).__name__}: {exc}",
            "usage": usage,
        }


def adjudicate_failing_unit_tests(
    *,
    harness_spec: dict,
    c_root: Path,
    patched_rust_root: Path,
    cargo_stdout: str,
    cargo_stderr: str,
    patch_summary: list[dict],
    work_dir: Path,
    llm_config=None,
    transport: Callable[[list[dict], object], dict] | None = None,
    cache: dict[str, dict] | None = None,
    max_tests_to_adjudicate: int = 6,
) -> dict:
    """Adjudicate every failing Rust unit test against the real compiled C oracle (fail-closed).

    Returns:
      {
        "all_contradict_c_oracle": bool,
        "confirmed_contradictions": [ ... ],
        "legitimate_regressions": [ ... ],
        "skip_test_paths": [ ... ],
        "llm_calls": int,
      }
    """
    c_root = Path(c_root).resolve()
    patched_rust_root = Path(patched_rust_root).resolve()
    work_dir = Path(work_dir).resolve()
    work_dir.mkdir(parents=True, exist_ok=True)

    failing = parse_cargo_failing_tests(cargo_stdout, cargo_stderr)
    if not failing:
        return {
            "all_contradict_c_oracle": False,
            "reason": "no_individual_failing_tests_parsed_possible_compile_error",
            "confirmed_contradictions": [],
            "legitimate_regressions": [],
            "skip_test_paths": [],
            "llm_calls": 0,
        }
    if len(failing) > max_tests_to_adjudicate:
        return {
            "all_contradict_c_oracle": False,
            "reason": f"too_many_failing_unit_tests ({len(failing)} > {max_tests_to_adjudicate})",
            "confirmed_contradictions": [],
            "legitimate_regressions": [{"test_path": f["test_path"], "reason": "exceeded_max_adjudication_cap"} for f in failing],
            "skip_test_paths": [],
            "llm_calls": 0,
        }

    c_snippets, real_c_symbols, header_only = _collect_c_context(harness_spec, c_root)
    c_digest = hashlib.sha256(
        json.dumps(sorted(c_snippets.items())).encode("utf-8")
    ).hexdigest()

    confirmed: list[dict] = []
    legitimate: list[dict] = []
    llm_calls = 0

    for idx, test_rec in enumerate(failing):
        tpath = test_rec["test_path"]
        src_info = extract_rust_unit_test_source(patched_rust_root, tpath)
        if src_info is None:
            legitimate.append({
                "test_path": tpath,
                "verdict": "LEGITIMATE_REGRESSION",
                "reason": "unit_test_source_not_found_fail_closed",
            })
            break

        # Cache key ties test source + C oracle + normalized panic output (strip ephemeral OS thread IDs & line numbers)
        norm_panic = re.sub(r"\(\d+\)", "(TID)", (test_rec.get("panic_excerpt") or "")[:280])
        norm_panic = re.sub(r":\d+:\d+:", ":LINE:COL:", norm_panic)
        ckey = hashlib.sha256(
            json.dumps({
                "repo": harness_spec["name"],
                "c_digest": c_digest,
                "test_path": tpath,
                "test_source": src_info["source"],
                "left": test_rec.get("left", ""),
                "right": test_rec.get("right", ""),
                "panic_head": norm_panic,
            }, sort_keys=True).encode("utf-8")
        ).hexdigest()

        if cache is not None and ckey in cache:
            cached_res = dict(cache[ckey])
            cached_res["cache_hit"] = True
            if cached_res.get("verdict") == "CONFIRMED_C_ORACLE_CONTRADICTION":
                confirmed.append(cached_res)
                continue
            legitimate.append(cached_res)
            break

        # Build compact adjudication prompt
        payload = {
            "repo": harness_spec["name"],
            "c_includes_dirs": harness_spec.get("c_includes", ["."]),
            "c_sources": harness_spec.get("c_sources", []),
            "header_only_c_lib": header_only,
            "available_c_symbols": sorted(real_c_symbols)[:60],
            "failing_rust_unit_test": {
                "test_path": tpath,
                "file": src_info["file"],
                "source": src_info["source"],
                "cargo_panic_excerpt": test_rec["panic_excerpt"],
                "cargo_left": test_rec["left"],
                "cargo_right": test_rec["right"],
            },
            "applied_rust_patch_summary": [
                {
                    "file": p.get("file"),
                    "before": str(p.get("before", ""))[:500],
                    "after": str(p.get("after", ""))[:500],
                    "rationale": str(p.get("rationale", ""))[:300],
                }
                for p in patch_summary[:4]
            ],
            "c_oracle_files": c_snippets,
        }
        messages = [
            {"role": "system", "content": ADJUDICATOR_SYSTEM},
            {
                "role": "user",
                "content": (
                    json.dumps(payload)
                    + "\nDetermine whether `failing_rust_unit_test` contradicts the real C oracle.\n"
                    "If the C oracle AGREES with the Rust unit test, return verdict_hypothesis='LEGITIMATE_REGRESSION'.\n"
                    "If the Rust unit test tests a pure Rust-only internal helper with no C equivalent, return verdict_hypothesis='RUST_INTERNAL_ONLY'.\n"
                    "If and ONLY if the real C oracle genuinely produces the patched Rust behavior and CONTRADICTS what the Rust unit test asserted, "
                    "return verdict_hypothesis='C_ORACLE_CONTRADICTION' along with a complete, compilable C probe in `c_probe_code` "
                    "that calls the real C function on the exact inputs from the Rust unit test (defining any required IMPL macro for header-only C libraries such as `#define RECT_PACK_H_IMPL` if used in the header) "
                    "and prints EXACTLY three lines using printf format specifiers for C_ACTUAL:\n"
                    "  C_ACTUAL=<dynamically formatted canonical value from C call>\n"
                    "  RUST_TEST_EXPECTED=<expected value from Rust unit test>\n"
                    "  PATCHED_RUST_ACTUAL=<actual value from patched Rust in the EXACT SAME canonical format as C_ACTUAL>\n"
                    "IMPORTANT: C_ACTUAL and PATCHED_RUST_ACTUAL are compared by exact string equality, so format both "
                    "identically (e.g. `OK:count=3:1,0,0;2,1,2;1,2,3` or `right=(50,0,50,50)` or `0`) rather than mixing C and Rust Debug syntax.\n"
                    "Keep reasoning very brief (<200 words) and output ONLY strict JSON:\n"
                    '{"verdict_hypothesis":"...","rationale":"...","called_c_symbol":"...","c_probe_code":"..."}'
                ),
            },
        ]

        # Allow 1 retry if the C probe has a minor compile typo (e.g. missing header macro)
        verdict_rec: dict | None = None
        last_compile_err: str | None = None
        for attempt in range(2):
            call_msgs = list(messages)
            if last_compile_err:
                call_msgs.append({
                    "role": "user",
                    "content": (
                        f"Your previous C probe failed to compile/verify with: {last_compile_err}\n"
                        "Fix ONLY the C probe include/macro/signature error (still calling the real C function dynamically) "
                        "or return verdict_hypothesis='LEGITIMATE_REGRESSION' if C actually agrees with the Rust test. Output strict JSON only."
                    ),
                })
            parsed, tel = _call_adjudicator_llm(call_msgs, llm_config, transport=transport)
            llm_calls += 1

            if not parsed:
                verdict_rec = {
                    "test_path": tpath,
                    "verdict": "LEGITIMATE_REGRESSION",
                    "reason": f"adjudicator_llm_error: {tel.get('error')}",
                    "attempt": attempt + 1,
                }
                break

            hyp = str(parsed.get("verdict_hypothesis", "")).strip()
            if hyp != "C_ORACLE_CONTRADICTION":
                verdict_rec = {
                    "test_path": tpath,
                    "verdict": "LEGITIMATE_REGRESSION",
                    "hypothesis": hyp,
                    "rationale": str(parsed.get("rationale", ""))[:400],
                    "reason": f"llm_classified_{hyp or 'non_contradiction'}",
                }
                break

            probe_code = str(parsed.get("c_probe_code", ""))
            called_sym = str(parsed.get("called_c_symbol", "")).strip()
            ok_static, static_reason = _static_verify_c_probe(probe_code, called_sym, real_c_symbols, header_only)
            if not ok_static:
                last_compile_err = f"static_check_failed: {static_reason}"
                verdict_rec = {
                    "test_path": tpath,
                    "verdict": "LEGITIMATE_REGRESSION",
                    "reason": last_compile_err,
                }
                continue

            exec_res = _compile_and_run_c_probe(
                probe_code, harness_spec, c_root, work_dir / f"test_{idx:02d}_att_{attempt:02d}"
            )
            if not exec_res["ok"]:
                last_compile_err = f"{exec_res.get('stage')}: {exec_res.get('error')}"
                verdict_rec = {
                    "test_path": tpath,
                    "verdict": "LEGITIMATE_REGRESSION",
                    "reason": last_compile_err,
                }
                if exec_res.get("stage") == "compile":
                    continue
                break

            # Parse C_ACTUAL, RUST_TEST_EXPECTED, PATCHED_RUST_ACTUAL from real C execution stdout
            out_txt = exec_res["stdout"]
            kv: dict[str, str] = {}
            for line in out_txt.splitlines():
                if "=" in line:
                    k, v = line.split("=", 1)
                    k = k.strip()
                    if k in ("C_ACTUAL", "RUST_TEST_EXPECTED", "PATCHED_RUST_ACTUAL"):
                        kv[k] = v.strip()

            c_act = kv.get("C_ACTUAL", "")
            r_exp = kv.get("RUST_TEST_EXPECTED", "")
            r_act = kv.get("PATCHED_RUST_ACTUAL", "")
            if not (c_act and r_exp and r_act):
                last_compile_err = f"missing_required_output_keys: got={list(kv.keys())} stdout={out_txt[:200]}"
                verdict_rec = {
                    "test_path": tpath,
                    "verdict": "LEGITIMATE_REGRESSION",
                    "reason": last_compile_err,
                }
                continue

            if _norm_val(c_act) == _norm_val(r_exp):
                # Real C oracle AGREES with the Rust unit test -> DEFINITELY a legitimate regression!
                verdict_rec = {
                    "test_path": tpath,
                    "verdict": "LEGITIMATE_REGRESSION",
                    "reason": f"c_oracle_agrees_with_rust_test (C_ACTUAL={c_act!r} == RUST_TEST_EXPECTED={r_exp!r})",
                    "c_actual": c_act,
                    "rust_test_expected": r_exp,
                    "patched_rust_actual": r_act,
                }
                break

            if _norm_val(c_act) != _norm_val(r_act):
                # Patched Rust string did not match C_ACTUAL: allow 1 retry in case only formatting differed,
                # otherwise fail closed!
                last_compile_err = (
                    f"patched_rust_disagrees_with_c_oracle (C_ACTUAL={c_act!r} != PATCHED_RUST_ACTUAL={r_act!r}). "
                    "If their numeric/semantic values genuinely agree, format BOTH C_ACTUAL (via printf %) and "
                    "PATCHED_RUST_ACTUAL in the exact same canonical format; if their values genuinely differ, "
                    "return verdict_hypothesis='LEGITIMATE_REGRESSION'."
                )
                verdict_rec = {
                    "test_path": tpath,
                    "verdict": "LEGITIMATE_REGRESSION",
                    "reason": f"patched_rust_disagrees_with_c_oracle (C_ACTUAL={c_act!r} != PATCHED_RUST_ACTUAL={r_act!r})",
                    "c_actual": c_act,
                    "rust_test_expected": r_exp,
                    "patched_rust_actual": r_act,
                }
                continue

            grounded_ok, ground_reason = _is_grounded(r_exp, r_act, test_rec, src_info["source"])
            if not grounded_ok:
                verdict_rec = {
                    "test_path": tpath,
                    "verdict": "LEGITIMATE_REGRESSION",
                    "reason": f"grounding_failed: {ground_reason}",
                    "c_actual": c_act,
                    "rust_test_expected": r_exp,
                    "patched_rust_actual": r_act,
                }
                break

            # ALL MECHANICAL EXECUTABLE ORACLE CHECKS PASSED!
            verdict_rec = {
                "test_path": tpath,
                "file": src_info["file"],
                "verdict": "CONFIRMED_C_ORACLE_CONTRADICTION",
                "called_c_symbol": called_sym,
                "c_actual": c_act,
                "rust_test_expected": r_exp,
                "patched_rust_actual": r_act,
                "rationale": str(parsed.get("rationale", ""))[:400],
                "c_probe_stdout": out_txt[:500],
                "c_probe_sha256": hashlib.sha256(probe_code.encode("utf-8")).hexdigest(),
                "c_sources_sha256": c_digest,
                "asan_ubsan_clean": True,
            }
            break

        if verdict_rec is None:
            verdict_rec = {"test_path": tpath, "verdict": "LEGITIMATE_REGRESSION", "reason": "no_verdict_fail_closed"}
        if cache is not None:
            cache[ckey] = dict(verdict_rec)

        if verdict_rec["verdict"] == "CONFIRMED_C_ORACLE_CONTRADICTION":
            confirmed.append(verdict_rec)
        else:
            legitimate.append(verdict_rec)
            # Fail-closed immediately: if ANY failing unit test is a legitimate regression, block the patch!
            break

    all_ok = (len(legitimate) == 0) and (len(confirmed) == len(failing)) and len(confirmed) > 0
    return {
        "all_contradict_c_oracle": all_ok,
        "confirmed_contradictions": confirmed,
        "legitimate_regressions": legitimate,
        "skip_test_paths": [c["test_path"] for c in confirmed],
        "llm_calls": llm_calls,
    }
