"""Trace-driven & Ochiai SBFL fault localization + function-level task decomposition.

Given failing and passing differential-fuzzing runs strictly on the repair-validation
corpus (NEVER the independent final holdout evaluation corpus), this module:
  1. Parses non-test Rust library functions and C oracle functions with exact line spans.
  2. Executes a Rust `-C instrument-coverage` runner on sampled failing vs. passing
     validation tests to compute exact function-level and line-level Ochiai SBFL
     suspiciousness scores.
  3. Summarizes the shortest failing differential traces (decoded ASCII/structured
     diffs + exact first-diverging offsets, avoiding raw hex dumps that trap reasoning
     models in byte-simulation loops).
  4. Pairs top-ranked suspect Rust functions with their matching C oracle functions
     into compact, single-responsibility repair subtasks so LLM repair never attempts
     whole-repository rewrites that exhaust token budgets.
"""
from __future__ import annotations

import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

from .diff_fuzz import build_rust_sbfl_runner


def _strip_test_module_start(text: str) -> int:
    m = re.search(r"#\[cfg\(test\)\]", text)
    return m.start() if m else len(text)


def _find_matching_brace(text: str, open_idx: int) -> int:
    """Find matching `}` for `{` at `open_idx`, skipping strings, chars, and comments."""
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
        if ch == "'" and nxt == "\\" and i + 3 < n:
            i += 4
            continue
        if ch == "'" and i + 2 < n and text[i + 2] == "'":
            i += 3
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return i
        i += 1
    return n - 1


def _extract_file_type_header(lib_text: str, max_chars: int = 900) -> str:
    """Extract compact struct/enum/const/type/use context from a Rust file without fn bodies."""
    out_lines: list[str] = []
    lines = lib_text.splitlines()
    i = 0
    in_fn = False
    brace_depth = 0
    while i < len(lines):
        ln = lines[i]
        stripped = ln.strip()
        if not in_fn:
            if re.match(r"^(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:const\s+)?(?:async\s+)?fn\s+\w+", stripped):
                if "{" in ln:
                    brace_depth = ln.count("{") - ln.count("}")
                    in_fn = brace_depth > 0
                else:
                    j = i + 1
                    while j < len(lines) and "{" not in lines[j] and ";" not in lines[j]:
                        j += 1
                    if j < len(lines) and "{" in lines[j]:
                        brace_depth = lines[j].count("{") - lines[j].count("}")
                        in_fn = brace_depth > 0
                    i = j
            elif not stripped.startswith("///") and not stripped.startswith("//!") and stripped:
                out_lines.append(ln)
        else:
            brace_depth += ln.count("{") - ln.count("}")
            if brace_depth <= 0:
                in_fn = False
                brace_depth = 0
        i += 1
    joined = "\n".join(out_lines)
    return joined[:max_chars]


def extract_rust_functions(rust_root: Path) -> list[dict]:
    """Extract all non-test Rust functions/methods from `src/**/*.rs` with exact line ranges."""
    rust_root = Path(rust_root).resolve()
    funcs: list[dict] = []
    fn_re = re.compile(
        r"(?m)^[ \t]*(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?(?:const\s+)?(?:async\s+)?(?:extern\s+\"[^\"]+\"\s+)?fn\s+([A-Za-z_]\w*)\b"
    )
    for rs in sorted((rust_root / "src").rglob("*.rs")):
        if not rs.is_file() or rs.name in ("tests.rs", "main.rs"):
            continue
        rel = rs.relative_to(rust_root).as_posix()
        full_text = rs.read_text(encoding="utf-8", errors="ignore")
        cutoff = _strip_test_module_start(full_text)
        lib_text = full_text[:cutoff]
        file_hdr = _extract_file_type_header(lib_text)

        for m in fn_re.finditer(lib_text):
            fn_name = m.group(1)
            # Find opening brace of function body (skipping where-clauses / return types)
            search_pos = m.end()
            brace_idx = -1
            semi_idx = -1
            paren_depth = 0
            k = search_pos
            while k < len(lib_text):
                c = lib_text[k]
                if c == "(":
                    paren_depth += 1
                elif c == ")":
                    paren_depth = max(0, paren_depth - 1)
                elif paren_depth == 0:
                    if c == "{":
                        brace_idx = k
                        break
                    if c == ";":
                        semi_idx = k
                        break
                k += 1
            if brace_idx == -1 or (semi_idx != -1 and semi_idx < brace_idx):
                continue
            end_idx = _find_matching_brace(lib_text, brace_idx)
            start_line = lib_text.count("\n", 0, m.start()) + 1
            end_line = lib_text.count("\n", 0, end_idx) + 1
            body = lib_text[m.start() : end_idx + 1]
            # Skip nested helper fns inside another already-captured fn if tiny
            funcs.append({
                "id": f"{rel}::{fn_name}:{start_line}",
                "file": rel,
                "abs_path": str(rs.resolve()),
                "name": fn_name,
                "start_line": start_line,
                "end_line": end_line,
                "line_count": end_line - start_line + 1,
                "body": body,
                "file_header": file_hdr,
            })
    return funcs


def extract_c_functions(c_root: Path, harness_spec: dict) -> tuple[list[dict], str]:
    """Extract C oracle functions and compact type headers from target C sources/headers."""
    c_root = Path(c_root).resolve()
    cand_files: list[Path] = []
    seen: set[Path] = set()
    for rel in harness_spec.get("c_sources", []):
        p = (c_root / rel).resolve()
        if p.is_file() and p not in seen:
            cand_files.append(p)
            seen.add(p)
    # Include coverage_files (essential for header-only C libraries like rect_pack.h / closed_syncmers.h)
    cov_names = set(harness_spec.get("coverage_files") or [])
    for p in sorted(c_root.rglob("*")):
        if p.is_file() and p.suffix in (".c", ".h") and p.resolve() not in seen:
            if p.name in cov_names or p.suffix == ".h":
                if "test" in p.parts or "examples" in p.parts:
                    continue
                cand_files.append(p.resolve())
                seen.add(p.resolve())

    c_funcs: list[dict] = []
    header_parts: list[str] = []
    c_fn_re = re.compile(
        r"(?m)^(?:static\s+|inline\s+|extern\s+|const\s+|unsigned\s+|signed\s+|struct\s+|enum\s+)*"
        r"[A-Za-z_]\w*(?:[\s\*]+)[A-Za-z_]\w*\s*\([^;{}]*\)\s*\{"
    )
    name_extract_re = re.compile(r"([A-Za-z_]\w*)\s*\(")

    for cf in cand_files:
        rel = cf.relative_to(c_root).as_posix()
        txt = cf.read_text(encoding="utf-8", errors="ignore")
        if cf.suffix == ".h":
            # Grab typedef/struct/macro defs for context
            h_snip = re.sub(r"/\*.*?\*/", "", txt, flags=re.S)
            if len(h_snip) < 3500:
                header_parts.append(f"/* {rel} */\n{h_snip[:1800]}")
            else:
                header_parts.append(f"/* {rel} (head) */\n{h_snip[:1500]}")

        for m in c_fn_re.finditer(txt):
            header_line = txt[m.start() : m.end()]
            # Ignore control keywords like if/for/while/switch
            nm = None
            for cand_m in name_extract_re.finditer(header_line):
                nm = cand_m.group(1)
            if not nm or nm in {"if", "for", "while", "switch", "else", "return", "sizeof"}:
                continue
            brace_idx = m.end() - 1
            end_idx = _find_matching_brace(txt, brace_idx)
            start_line = txt.count("\n", 0, m.start()) + 1
            end_line = txt.count("\n", 0, end_idx) + 1
            c_funcs.append({
                "id": f"{rel}::{nm}:{start_line}",
                "file": rel,
                "name": nm,
                "start_line": start_line,
                "end_line": end_line,
                "body": txt[m.start() : end_idx + 1],
            })

    c_header_summary = "\n\n".join(header_parts)[:3000]
    return c_funcs, c_header_summary


def _norm_tokens(name: str) -> set[str]:
    parts = re.split(r"[^a-zA-Z0-9]+", re.sub(r"([a-z])([A-Z])", r"\1_\2", name).lower())
    stop = {"self", "new", "get", "set", "pub", "fn", "mut", "impl", "from", "into", "rs", "c", "t"}
    return {p for p in parts if len(p) >= 2 and p not in stop}


def pair_c_oracle_functions(rust_fn: dict, c_funcs: list[dict], max_matches: int = 3) -> list[dict]:
    """Match a localized Rust function to its most relevant C oracle function(s)."""
    r_name = rust_fn["name"].lower()
    r_file_stem = Path(rust_fn["file"]).stem.lower()
    r_tokens = _norm_tokens(rust_fn["name"]) | _norm_tokens(r_file_stem)
    # Also scan identifiers called/referenced in rust body
    body_ids = set(re.findall(r"\b[a-zA-Z_][a-zA-Z0-9_]{3,}\b", rust_fn["body"]))
    body_tokens = {w.lower() for w in body_ids}

    scored: list[tuple[float, dict]] = []
    for cf in c_funcs:
        c_name = cf["name"].lower()
        c_tokens = _norm_tokens(cf["name"])
        score = 0.0
        if c_name == r_name:
            score += 10.0
        elif r_name in c_name or c_name in r_name:
            score += 6.0
        overlap = len(r_tokens & c_tokens)
        if overlap:
            score += 3.0 * overlap / max(1, len(r_tokens | c_tokens))
        # Identifier overlap between bodies
        c_body_ids = {w.lower() for w in re.findall(r"\b[a-zA-Z_][a-zA-Z0-9_]{3,}\b", cf["body"])}
        body_ov = len(body_tokens & c_body_ids)
        score += min(3.0, 0.15 * body_ov)
        if score > 0.0:
            scored.append((score, cf))

    scored.sort(key=lambda x: (-x[0], len(x[1]["body"])))
    chosen = [cf for _, cf in scored[:max_matches]]
    # If nothing matched strongly and total C code is compact, return largest core C functions
    if not chosen and c_funcs:
        chosen = sorted(c_funcs, key=lambda cf: -len(cf["body"]))[:max_matches]
    return chosen


def _decode_preview_diff(c_hex: str, r_hex: str) -> dict:
    """Compute a compact, human-readable divergence summary between C and Rust preview bytes."""
    cb = bytes.fromhex(c_hex) if c_hex else b""
    rb = bytes.fromhex(r_hex) if r_hex else b""
    first_diff = None
    for i in range(min(len(cb), len(rb))):
        if cb[i] != rb[i]:
            first_diff = i
            break
    if first_diff is None and len(cb) != len(rb):
        first_diff = min(len(cb), len(rb))

    def _fmt(b: bytes) -> str:
        if not b:
            return "<empty>"
        printable = sum(1 for x in b if 32 <= x < 127)
        if printable >= 0.85 * len(b):
            return repr(b.decode("ascii", errors="replace")[:48])
        # Represent as compact u8 list (first 16 bytes around diff)
        start = max(0, (first_diff or 0) - 4)
        sl = list(b[start : start + 16])
        return f"bytes[{start}..{start+len(sl)}]={sl}"

    return {
        "first_diff_byte": first_diff,
        "c_preview": _fmt(cb),
        "r_preview": _fmt(rb),
    }


def _failure_signature(rec: dict) -> tuple:
    c_ret = int(rec.get("c_ret", 0))
    r_ret = int(rec.get("r_ret", 0))
    c_len = int(rec.get("c_out_len", 0))
    r_len = int(rec.get("r_out_len", 0))
    ret_rel = "eq" if c_ret == r_ret else ("r_neg1" if r_ret == -1 else ("r_zero" if r_ret == 0 else ("r_lt" if r_ret < c_ret else "r_gt")))
    len_rel = "eq" if c_len == r_len else ("r_zero" if r_len == 0 else ("r_lt" if r_len < c_len else "r_gt"))
    note_key = str(rec.get("r_note", ""))[:40]
    return (rec.get("verdict"), ret_rel, len_rel, note_key)


def _format_input_excerpt(input_path: Path | None, max_bytes: int = 192) -> str | None:
    if input_path is None or not input_path.is_file():
        return None
    try:
        raw = input_path.read_bytes()[:max_bytes]
    except OSError:
        return None
    if not raw:
        return ""
    printable = sum(1 for b in raw if 32 <= b < 127 or b in (9, 10, 13))
    if printable / len(raw) >= 0.72:
        return raw.decode("utf-8", errors="replace")
    return "hex:" + raw[:48].hex() + ("..." if len(raw) > 48 else "")


def compute_partial_agreement_score(per_test_records: list[dict]) -> dict:
    """Compute fine-grained agreement signals on repair_val to track multi-stage parser progress."""
    ret_eq = 0
    len_eq = 0
    non_error_r = 0
    prefix_bytes = 0
    total_fail = 0
    for rec in per_test_records:
        if rec.get("verdict") not in ("SEMANTIC_MISMATCH", "RUST_MEMORY_OR_PANIC"):
            continue
        total_fail += 1
        c_ret = int(rec.get("c_ret", 0))
        r_ret = int(rec.get("r_ret", 0))
        c_len = int(rec.get("c_out_len", 0))
        r_len = int(rec.get("r_out_len", 0))
        if c_ret == r_ret:
            ret_eq += 1
        if c_len == r_len:
            len_eq += 1
        if r_ret >= 0 and c_ret >= 0:
            non_error_r += 1
        try:
            cb = bytes.fromhex(rec.get("c_preview", "") or "")
            rb = bytes.fromhex(rec.get("r_preview", "") or "")
            for a, b in zip(cb, rb):
                if a != b:
                    break
                prefix_bytes += 1
        except ValueError:
            pass
    # Composite monotonic integer score (weights favor return-code & non-error breakthroughs over raw prefix bytes)
    composite = ret_eq * 100 + non_error_r * 40 + len_eq * 25 + prefix_bytes
    return {
        "failing_tests": total_fail,
        "ret_code_matches": ret_eq,
        "non_error_rust_returns": non_error_r,
        "out_len_matches": len_eq,
        "matching_prefix_bytes": prefix_bytes,
        "composite_score": composite,
    }


def summarize_failure_traces(
    per_test_records: list[dict],
    max_traces: int = 4,
    val_corpus_dir: Path | None = None,
) -> dict:
    """Cluster failing validation tests and pick the shortest representative differential traces."""
    failing = [r for r in per_test_records if r.get("verdict") in ("SEMANTIC_MISMATCH", "RUST_MEMORY_OR_PANIC")]
    passing = [r for r in per_test_records if r.get("verdict") == "PASS"]

    clusters: dict[tuple, list[dict]] = {}
    for rec in failing:
        sig = _failure_signature(rec)
        clusters.setdefault(sig, []).append(rec)

    # Sort clusters by frequency (largest failure mode first), pick shortest input in each
    ordered_clusters = sorted(clusters.items(), key=lambda kv: (-len(kv[1]), min(x.get("input_len", 9999) for x in kv[1])))
    selected_traces: list[dict] = []
    cluster_summary: list[dict] = []
    for sig, members in ordered_clusters:
        members_sorted = sorted(members, key=lambda x: (int(x.get("input_len", 9999)), x.get("file", "")))
        rep = members_sorted[0]
        cluster_summary.append({
            "signature": list(sig),
            "count": len(members),
            "shortest_file": rep.get("file"),
            "shortest_input_len": rep.get("input_len"),
        })
        if len(selected_traces) < max_traces:
            pdiff = _decode_preview_diff(rep.get("c_preview", ""), rep.get("r_preview", ""))
            trace = {
                "cluster_count": len(members),
                "verdict": rep.get("verdict"),
                "input_len": rep.get("input_len"),
                "c_ret": rep.get("c_ret"),
                "r_ret": rep.get("r_ret"),
                "c_out_len": rep.get("c_out_len"),
                "r_out_len": rep.get("r_out_len"),
                "preview_diff": pdiff,
            }
            if val_corpus_dir is not None and rep.get("file"):
                inp_ex = _format_input_excerpt(Path(val_corpus_dir) / str(rep["file"]))
                if inp_ex is not None:
                    trace["input_excerpt"] = inp_ex
            if rep.get("r_note"):
                trace["rust_note"] = rep.get("r_note")
            selected_traces.append(trace)

    return {
        "total_passing": len(passing),
        "total_failing": len(failing),
        "distinct_failure_clusters": len(ordered_clusters),
        "clusters": cluster_summary[:8],
        "representative_traces": selected_traces,
        "partial_agreement": compute_partial_agreement_score(per_test_records),
    }


def build_call_graph(funcs: list[dict]) -> dict[str, dict[str, list[str]]]:
    """Build static intra-repository call graph (`callees` and `callers`) over extracted functions."""
    by_name: dict[str, list[str]] = {}
    for fn in funcs:
        nm = fn["name"]
        if len(nm) >= 2:
            by_name.setdefault(nm, []).append(fn["id"])

    callees: dict[str, list[str]] = {fn["id"]: [] for fn in funcs}
    callers: dict[str, list[str]] = {fn["id"]: [] for fn in funcs}
    skip_names = {"if", "for", "while", "match", "return", "Some", "None", "Ok", "Err", "vec", "format", "println", "eprintln", "new", "default", "clone", "fmt", "len", "is_empty", "push", "get", "unwrap"}

    for fn in funcs:
        fid = fn["id"]
        body = fn.get("body", "")
        # Strip first signature line so self-name in header isn't counted as recursive call
        brace = body.find("{")
        inner = body[brace + 1:] if brace >= 0 else body
        called_names = set(re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\s*(?:::<[^>]*>)?\s*\(", inner))
        seen_c: set[str] = set()
        for nm in sorted(called_names):
            if nm in skip_names or nm not in by_name:
                continue
            for target_id in by_name[nm]:
                if target_id == fid or target_id in seen_c:
                    continue
                seen_c.add(target_id)
                callees[fid].append(target_id)
                callers[target_id].append(fid)
    return {"callees": callees, "callers": callers}


def _collect_single_test_rust_coverage(
    runner: Path,
    tools: dict[str, Path],
    input_file: Path,
    work_dir: Path,
    rust_src_root: Path,
) -> tuple[set[tuple[str, int]], dict[tuple[str, int], int]]:
    """Run sbfl_runner on a single input file and return executed (file, line) hits inside rust_src_root."""
    single_dir = work_dir / "single_in"
    if single_dir.exists():
        shutil.rmtree(single_dir)
    single_dir.mkdir(parents=True)
    shutil.copy2(input_file, single_dir / input_file.name)

    profraw = work_dir / "one.profraw"
    profdata = work_dir / "one.profdata"
    out_json = work_dir / "one.json"
    if profraw.exists():
        profraw.unlink()

    env = dict(os.environ)
    env["LLVM_PROFILE_FILE"] = str(profraw)
    p = subprocess.run(
        [str(runner), "--eval-corpus", str(single_dir), "--out", str(out_json)],
        env=env,
        capture_output=True,
        text=True,
        timeout=30,
    )
    if p.returncode != 0 or not profraw.is_file():
        return set(), {}

    m = subprocess.run(
        [str(tools["llvm_profdata"]), "merge", "-sparse", str(profraw), "-o", str(profdata)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    if m.returncode != 0:
        return set(), {}

    exp = subprocess.run(
        [str(tools["llvm_cov"]), "export", str(runner), f"-instr-profile={profdata}"],
        capture_output=True,
        text=True,
        timeout=30,
    )
    if exp.returncode != 0:
        return set(), {}

    raw = json.loads(exp.stdout)
    src_prefix = str(rust_src_root.resolve())
    hit_lines: set[tuple[str, int]] = set()
    line_counts: dict[tuple[str, int], int] = {}

    for datum in raw.get("data", []):
        for fobj in datum.get("functions", []):
            fnames = [str(Path(fn).resolve()) for fn in fobj.get("filenames", [])]
            if not any(fn.startswith(src_prefix) for fn in fnames):
                continue
            for reg in fobj.get("regions", []):
                # region tuple: [line_start, col_start, line_end, col_end, exec_count, file_id, expanded_file_id, kind]
                if len(reg) < 6:
                    continue
                count = int(reg[4])
                if count <= 0:
                    continue
                fid = int(reg[5])
                if fid >= len(fnames):
                    continue
                fpath = fnames[fid]
                if not fpath.startswith(src_prefix):
                    continue
                ls, le = int(reg[0]), int(reg[2])
                for ln in range(ls, min(le + 1, ls + 80)):
                    key = (fpath, ln)
                    hit_lines.add(key)
                    if count > line_counts.get(key, 0):
                        line_counts[key] = count
    return hit_lines, line_counts


def localize_faults_from_fuzz(
    *,
    harness_spec: dict,
    c_root: Path,
    rust_root: Path,
    harness_dir: Path,
    val_corpus_dir: Path,
    per_test_path: Path,
    work_dir: Path,
    shared_target_dir: Path | None = None,
    max_fail_sample: int = 8,
    max_pass_sample: int = 8,
) -> dict:
    """Run Rust Ochiai SBFL + differential trace clustering on repair_val_corpus to rank suspect functions."""
    t0 = time.monotonic()
    work_dir = Path(work_dir).resolve()
    work_dir.mkdir(parents=True, exist_ok=True)
    rust_root = Path(rust_root).resolve()
    rust_src_root = (rust_root / "src").resolve()

    per_test_records: list[dict] = []
    if per_test_path and Path(per_test_path).is_file():
        for line in Path(per_test_path).read_text(encoding="utf-8", errors="ignore").splitlines():
            line = line.strip()
            if not line:
                continue
            try:
                per_test_records.append(json.loads(line))
            except json.JSONDecodeError:
                continue

    trace_summary = summarize_failure_traces(per_test_records, max_traces=4, val_corpus_dir=val_corpus_dir)
    rust_funcs = extract_rust_functions(rust_root)
    c_funcs, c_header_summary = extract_c_functions(c_root, harness_spec)
    rust_call_graph = build_call_graph(rust_funcs)
    c_call_graph = build_call_graph(c_funcs)

    failing_recs = sorted(
        [r for r in per_test_records if r.get("verdict") in ("SEMANTIC_MISMATCH", "RUST_MEMORY_OR_PANIC")],
        key=lambda r: (int(r.get("input_len", 9999)), r.get("file", "")),
    )
    passing_recs = sorted(
        [r for r in per_test_records if r.get("verdict") == "PASS"],
        key=lambda r: (int(r.get("input_len", 9999)), r.get("file", "")),
    )

    # Pick diverse failing sample (at least 1 from each cluster, then shortest remaining)
    fail_sample: list[dict] = []
    seen_files: set[str] = set()
    for cl in trace_summary["clusters"]:
        sf = cl.get("shortest_file")
        for r in failing_recs:
            if r.get("file") == sf and sf not in seen_files:
                fail_sample.append(r)
                seen_files.add(sf)
                break
        if len(fail_sample) >= max_fail_sample:
            break
    for r in failing_recs:
        if len(fail_sample) >= max_fail_sample:
            break
        if r.get("file") not in seen_files:
            fail_sample.append(r)
            seen_files.add(r.get("file"))
    pass_sample = passing_recs[:max_pass_sample]

    # Run Rust SBFL instrumentation
    sbfl_ok = False
    sbfl_error = None
    line_ef: dict[tuple[str, int], int] = {}
    line_ep: dict[tuple[str, int], int] = {}
    fn_ef: dict[str, int] = {}
    fn_ep: dict[str, int] = {}

    try:
        runner, tools = build_rust_sbfl_runner(
            harness_spec, c_root, rust_root, harness_dir,
            work_dir / "sbfl_build",
            shared_target_dir=shared_target_dir,
        )
        if runner is not None and tools is not None:
            for idx, rec in enumerate(fail_sample):
                in_p = Path(val_corpus_dir) / rec["file"]
                if not in_p.is_file():
                    continue
                hits, _ = _collect_single_test_rust_coverage(runner, tools, in_p, work_dir / f"f_{idx}", rust_src_root)
                for key in hits:
                    line_ef[key] = line_ef.get(key, 0) + 1
                hit_fns = {
                    fn["id"]
                    for fn in rust_funcs
                    if any(fp == fn["abs_path"] and fn["start_line"] <= ln <= fn["end_line"] for fp, ln in hits)
                }
                for fid in hit_fns:
                    fn_ef[fid] = fn_ef.get(fid, 0) + 1

            for idx, rec in enumerate(pass_sample):
                in_p = Path(val_corpus_dir) / rec["file"]
                if not in_p.is_file():
                    continue
                hits, _ = _collect_single_test_rust_coverage(runner, tools, in_p, work_dir / f"p_{idx}", rust_src_root)
                for key in hits:
                    line_ep[key] = line_ep.get(key, 0) + 1
                hit_fns = {
                    fn["id"]
                    for fn in rust_funcs
                    if any(fp == fn["abs_path"] and fn["start_line"] <= ln <= fn["end_line"] for fp, ln in hits)
                }
                for fid in hit_fns:
                    fn_ep[fid] = fn_ep.get(fid, 0) + 1
            sbfl_ok = True
    except Exception as exc:
        sbfl_error = f"{type(exc).__name__}: {exc}"

    n_fail = max(1, len(fail_sample))
    panic_notes = " ".join(str(r.get("r_note", "")) for r in fail_sample).lower()

    ranked_funcs: list[dict] = []
    for fn in rust_funcs:
        ef = fn_ef.get(fn["id"], 0)
        ep = fn_ep.get(fn["id"], 0)
        fn_ochiai = (ef / math.sqrt(n_fail * (ef + ep))) if ef > 0 else 0.0

        # Interior line-level Ochiai scores
        suspicious_lines: list[tuple[float, int, int, int]] = []
        for ln in range(fn["start_line"], fn["end_line"] + 1):
            key = (fn["abs_path"], ln)
            lef = line_ef.get(key, 0)
            lep = line_ep.get(key, 0)
            if lef > 0:
                loch = lef / math.sqrt(n_fail * (lef + lep))
                suspicious_lines.append((loch, ln, lef, lep))
        suspicious_lines.sort(key=lambda x: (-x[0], -x[2], x[1]))
        max_line_ochiai = suspicious_lines[0][0] if suspicious_lines else fn_ochiai

        # Fallback if SBFL unavailable: rank by bridge-call relevance & non-trivial body size
        if not sbfl_ok:
            score = 0.25 + min(0.4, fn["line_count"] / 120.0)
        else:
            if ef == 0:
                continue  # Never executed on any failing validation test -> prune dead/unrelated functions!
            # Favor high line-level & function-level Ochiai, gently deprioritizing tiny getters & boilerplate
            size_factor = 1.0 if fn["line_count"] >= 8 else (0.75 if fn["line_count"] >= 4 else 0.45)
            boilerplate_factor = 0.72 if fn["name"] in {"new", "default", "clone", "fmt", "drop", "eq", "hash"} else 1.0
            panic_boost = 0.25 if fn["name"].lower() in panic_notes else 0.0
            score = (0.65 * max_line_ochiai + 0.35 * fn_ochiai) * size_factor * boilerplate_factor + panic_boost

        c_matches = pair_c_oracle_functions(fn, c_funcs, max_matches=3)
        ranked_funcs.append({
            "id": fn["id"],
            "file": fn["file"],
            "name": fn["name"],
            "start_line": fn["start_line"],
            "end_line": fn["end_line"],
            "line_count": fn["line_count"],
            "ochiai_fn": round(fn_ochiai, 4),
            "ochiai_max_line": round(max_line_ochiai, 4),
            "ef": ef,
            "ep": ep,
            "rank_score": round(score, 4),
            "top_suspicious_lines": [
                {"line": ln, "ochiai": round(sc, 3), "ef": lef, "ep": lep}
                for sc, ln, lef, lep in suspicious_lines[:8]
            ],
            "matched_c_functions": [
                {"file": cf["file"], "name": cf["name"], "start_line": cf["start_line"], "end_line": cf["end_line"]}
                for cf in c_matches
            ],
            "_rust_body": fn["body"],
            "_rust_file_header": fn["file_header"],
            "_c_bodies": [
                {"file": cf["file"], "name": cf["name"], "body": cf["body"][:4500]}
                for cf in c_matches
            ],
        })

    ranked_funcs.sort(key=lambda x: (-x["rank_score"], -x["ochiai_max_line"], -x["line_count"]))

    # Extract concise bridge/harness semantics so the LLM knows what ret_code and preview measure
    bridge_path = Path(harness_dir) / harness_spec["rust_bridge"]
    bridge_excerpt = ""
    if bridge_path.is_file():
        btxt = bridge_path.read_text(encoding="utf-8", errors="ignore")
        m_br = re.search(r"catch_unwind\(\|\|.*?\n    \}\);", btxt, re.S)
        bridge_excerpt = (m_br.group(0) if m_br else btxt)[:2600]

    # Build public-serializable summary (without huge raw bodies in saved JSON)
    public_ranked = [
        {k: v for k, v in item.items() if not k.startswith("_")}
        for item in ranked_funcs[:12]
    ]
    report = {
        "schema_version": 2,
        "repo": harness_spec["name"],
        "sbfl_ok": sbfl_ok,
        "sbfl_error": sbfl_error,
        "total_rust_functions_scanned": len(rust_funcs),
        "executed_on_failing_count": len(ranked_funcs),
        "executed_lines_on_failing_count": len(line_ef),
        "partial_agreement": trace_summary.get("partial_agreement", {}),
        "fail_sample_size": len(fail_sample),
        "pass_sample_size": len(pass_sample),
        "trace_summary": trace_summary,
        "ranked_suspect_functions": public_ranked,
        "seconds": round(time.monotonic() - t0, 3),
    }
    (work_dir / "fault-localization-report.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    # Attach internal code payloads for repair task generation
    report["_ranked_full"] = ranked_funcs
    report["_c_header_summary"] = c_header_summary
    report["_bridge_excerpt"] = bridge_excerpt
    report["_all_rust_funcs"] = rust_funcs
    report["_all_c_funcs"] = c_funcs
    report["_rust_call_graph"] = rust_call_graph
    report["_c_call_graph"] = c_call_graph
    return report


def build_subtask_context(loc_report: dict, primary_fn: dict, max_rust_chars: int = 7200, max_c_chars: int = 6200) -> dict:
    """Assemble a dependency-aware focused repair subtask (primary Rust fn + direct callees + paired C fns)."""
    all_rust = loc_report.get("_all_rust_funcs") or []
    all_c = loc_report.get("_all_c_funcs") or []
    rust_by_id = {f["id"]: f for f in all_rust}
    c_by_id = {f["id"]: f for f in all_c}
    ranked_ids = {r["id"]: r for r in (loc_report.get("_ranked_full") or [])}
    r_cg = loc_report.get("_rust_call_graph") or {"callees": {}, "callers": {}}
    c_cg = loc_report.get("_c_call_graph") or {"callees": {}, "callers": {}}

    body = primary_fn["_rust_body"]
    rust_blocks = [{
        "file": primary_fn["file"],
        "name": primary_fn["name"],
        "role": "primary_suspect",
        "lines": f"{primary_fn['start_line']}-{primary_fn['end_line']}",
        "ochiai_fn": primary_fn["ochiai_fn"],
        "ochiai_max_line": primary_fn["ochiai_max_line"],
        "top_suspicious_lines": primary_fn["top_suspicious_lines"][:6],
        "code": body[:max_rust_chars],
    }]
    used_rust = len(rust_blocks[0]["code"])
    included_ids = {primary_fn["id"]}

    # Include up to 3 direct non-test Rust callees (prioritizing callees executed on failing tests!)
    # Crucial for cross-file caller-callee bugs (e.g., argument swaps like kd3::explore_branch -> space::completely_enclosed).
    callee_ids = list((r_cg.get("callees") or {}).get(primary_fn["id"], []))
    called_candidates = []
    for cid in callee_ids:
        rf = rust_by_id.get(cid)
        if not rf or cid in included_ids or len(rf["body"]) > 1800:
            continue
        rinfo = ranked_ids.get(cid)
        in_fail = 1 if rinfo is not None else 0
        rank_bonus = rinfo["rank_score"] if rinfo is not None else 0.0
        called_candidates.append((in_fail, rank_bonus, -len(rf["body"]), rf))

    called_candidates.sort(key=lambda x: (-x[0], -x[1], -x[2]))
    for _, _, _, rf in called_candidates[:3]:
        if used_rust + len(rf["body"]) > max_rust_chars:
            continue
        rinfo = ranked_ids.get(rf["id"], {})
        rust_blocks.append({
            "file": rf["file"],
            "name": rf["name"],
            "role": "direct_callee",
            "lines": f"{rf['start_line']}-{rf['end_line']}",
            "ochiai_fn": rinfo.get("ochiai_fn"),
            "code": rf["body"],
        })
        used_rust += len(rf["body"])
        included_ids.add(rf["id"])

    # Collect top 1-3 paired C oracle functions + direct C callees of the primary paired C function
    c_blocks = []
    seen_c: set[tuple[str, str]] = set()
    used_c = 0
    primary_c_ids: list[str] = []
    for cf in (primary_fn.get("_c_bodies") or [])[:2]:
        key = (cf["file"], cf["name"])
        if key in seen_c:
            continue
        if used_c + len(cf["body"]) > max_c_chars and c_blocks:
            continue
        seen_c.add(key)
        c_blocks.append({"file": cf["file"], "name": cf["name"], "code": cf["body"][:max_c_chars - used_c]})
        used_c += len(c_blocks[-1]["code"])
        for full_c in all_c:
            if full_c["file"] == cf["file"] and full_c["name"] == cf["name"]:
                primary_c_ids.append(full_c["id"])

    # Also include C functions paired with the included Rust callees (or C callees of primary C fn)
    extra_c_funcs: list[dict] = []
    for rb in rust_blocks[1:]:
        rf_obj = next((f for f in all_rust if f["file"] == rb["file"] and f["name"] == rb["name"]), None)
        if rf_obj:
            extra_c_funcs.extend(pair_c_oracle_functions(rf_obj, all_c, max_matches=1))
    for pcid in primary_c_ids[:1]:
        for ccid in (c_cg.get("callees") or {}).get(pcid, [])[:3]:
            if ccid in c_by_id:
                extra_c_funcs.append(c_by_id[ccid])

    for cf in extra_c_funcs:
        key = (cf["file"], cf["name"])
        if key in seen_c or used_c >= max_c_chars - 200:
            continue
        if len(cf["body"]) > max_c_chars - used_c and c_blocks:
            continue
        seen_c.add(key)
        c_blocks.append({"file": cf["file"], "name": cf["name"], "code": cf["body"][:max_c_chars - used_c]})
        used_c += len(c_blocks[-1]["code"])
        if len(c_blocks) >= 4:
            break

    return {
        "mode": "focused_with_callees",
        "target_function": f"{primary_fn['file']}::{primary_fn['name']}",
        "rust_file_header": primary_fn["_rust_file_header"][:1100],
        "localized_rust_functions": rust_blocks,
        "c_header_summary": (loc_report.get("_c_header_summary") or "")[:1000],
        "paired_c_oracle_functions": c_blocks,
        "bridge_invocation_excerpt": (loc_report.get("_bridge_excerpt") or "")[:1100],
        "differential_traces": loc_report["trace_summary"]["representative_traces"][:3],
    }


def build_dependency_cluster_context(
    loc_report: dict,
    seed_fn: dict,
    *,
    max_fns: int = 5,
    max_rust_chars: int = 12500,
    max_c_chars: int = 11000,
) -> dict:
    """Assemble a dependency-aware multi-function coupled cluster along the failing call graph.

    Used when single-function edits stall on coupled multi-stage parser/algorithm defects
    (e.g., `lib2bit` header+index+read_c_string, `libvcd` parse_instruction+parse_assignment,
    `rect_pack_h` split+pack+empty). Bundles 2..max_fns related failing Rust functions
    with their headers and paired C call-graph neighborhood while staying compact.
    """
    all_rust = loc_report.get("_all_rust_funcs") or []
    all_c = loc_report.get("_all_c_funcs") or []
    rust_by_id = {f["id"]: f for f in all_rust}
    c_by_id = {f["id"]: f for f in all_c}
    ranked_list = loc_report.get("_ranked_full") or []
    ranked_ids = {r["id"]: r for r in ranked_list}
    r_cg = loc_report.get("_rust_call_graph") or {"callees": {}, "callers": {}}
    c_cg = loc_report.get("_c_call_graph") or {"callees": {}, "callers": {}}

    # BFS over call-graph neighbors (callees + callers) prioritizing high-Ochiai failing functions
    cluster_ids: list[str] = [seed_fn["id"]]
    visited = {seed_fn["id"]}
    frontier: list[str] = [seed_fn["id"]]
    while frontier and len(cluster_ids) < max_fns:
        cur = frontier.pop(0)
        neighbors = list((r_cg.get("callees") or {}).get(cur, [])) + list((r_cg.get("callers") or {}).get(cur, []))
        scored = []
        for nid in neighbors:
            if nid in visited or nid not in rust_by_id:
                continue
            rinfo = ranked_ids.get(nid)
            # Prioritize functions actually executed on failing tests, then small helpers called directly
            in_fail = 1 if rinfo is not None else 0
            rscore = rinfo["rank_score"] if rinfo is not None else 0.0
            body_len = len(rust_by_id[nid]["body"])
            if not in_fail and body_len > 1400:
                continue
            scored.append((in_fail, rscore, -body_len, nid))
        scored.sort(key=lambda x: (-x[0], -x[1], -x[2]))
        for _, _, _, nid in scored:
            if len(cluster_ids) >= max_fns:
                break
            visited.add(nid)
            cluster_ids.append(nid)
            frontier.append(nid)

    # If graph edges were sparse, also pull top remaining high-Ochiai failing functions from same crate
    if len(cluster_ids) < min(max_fns, len(ranked_list)):
        for rinfo in ranked_list:
            if len(cluster_ids) >= max_fns:
                break
            if rinfo["id"] not in visited and len(rinfo["_rust_body"]) <= 3800:
                visited.add(rinfo["id"])
                cluster_ids.append(rinfo["id"])

    rust_blocks: list[dict] = []
    file_headers: dict[str, str] = {}
    used_rust = 0
    for idx, fid in enumerate(cluster_ids):
        rf = rust_by_id.get(fid)
        if not rf:
            continue
        code = rf["body"]
        if used_rust + len(code) > max_rust_chars and rust_blocks:
            continue
        rinfo = ranked_ids.get(fid, {})
        rust_blocks.append({
            "file": rf["file"],
            "name": rf["name"],
            "role": "cluster_seed" if idx == 0 else "coupled_dependency",
            "lines": f"{rf['start_line']}-{rf['end_line']}",
            "ochiai_fn": rinfo.get("ochiai_fn"),
            "ochiai_max_line": rinfo.get("ochiai_max_line"),
            "top_suspicious_lines": (rinfo.get("top_suspicious_lines") or [])[:5],
            "code": code[:max_rust_chars - used_rust],
        })
        used_rust += len(rust_blocks[-1]["code"])
        if rf["file"] not in file_headers:
            file_headers[rf["file"]] = rf.get("file_header", "")[:700]

    # Gather paired C oracle functions across the entire cluster + their C callees
    c_blocks: list[dict] = []
    seen_c: set[tuple[str, str]] = set()
    used_c = 0
    matched_c_ids: list[str] = []
    for rb in rust_blocks:
        rf_obj = next((f for f in all_rust if f["file"] == rb["file"] and f["name"] == rb["name"]), None)
        if not rf_obj:
            continue
        for cf in pair_c_oracle_functions(rf_obj, all_c, max_matches=2):
            key = (cf["file"], cf["name"])
            if key in seen_c:
                continue
            if used_c + len(cf["body"]) > max_c_chars and c_blocks:
                continue
            seen_c.add(key)
            c_blocks.append({"file": cf["file"], "name": cf["name"], "code": cf["body"][:max_c_chars - used_c]})
            used_c += len(c_blocks[-1]["code"])
            matched_c_ids.append(cf["id"])

    # Expand C callees of matched C functions (e.g. grow_bin_tree/grow_right/grow_down in rect_pack.h, twobitChromListRead in 2bit.c)
    for mcid in matched_c_ids[:3]:
        for ccid in (c_cg.get("callees") or {}).get(mcid, []):
            cf = c_by_id.get(ccid)
            if not cf:
                continue
            key = (cf["file"], cf["name"])
            if key in seen_c or used_c + len(cf["body"]) > max_c_chars:
                continue
            seen_c.add(key)
            c_blocks.append({"file": cf["file"], "name": cf["name"], "code": cf["body"]})
            used_c += len(cf["body"])

    cluster_label = " + ".join(f"{b['file']}::{b['name']}" for b in rust_blocks)
    return {
        "mode": "dependency_coupled_cluster",
        "target_function": cluster_label[:240],
        "cluster_functions": [f"{b['file']}::{b['name']}" for b in rust_blocks],
        "rust_file_headers": file_headers,
        "localized_rust_functions": rust_blocks,
        "c_header_summary": (loc_report.get("_c_header_summary") or "")[:1200],
        "paired_c_oracle_functions": c_blocks,
        "bridge_invocation_excerpt": (loc_report.get("_bridge_excerpt") or "")[:1200],
        "differential_traces": loc_report["trace_summary"]["representative_traces"][:4],
    }

