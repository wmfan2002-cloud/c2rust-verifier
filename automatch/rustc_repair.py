"""Deterministic rustc compiler-diagnostic repair (VERT §3.1 inspired).

Applies strictly span-scoped, deterministic syntax/type/mutability repairs
guided by rustc/cargo diagnostic messages (`error[E0384]`, `error[E0308]`,
mismatched closing delimiters, missing/extra semicolons) inside a single
target Rust function body before consuming another verification/LLM round.

Never modifies function signatures, contracts, tests, or source outside the
target function span. All repaired candidates must still pass full formal
cvc5 verification + native replay + regression gates.
"""
from __future__ import annotations

import re


def _fn_span(fn: dict, text: str) -> tuple[int, int, int]:
    """Return (fn_start, body_open_brace, fn_end) byte offsets in text."""
    lines = text.splitlines(keepends=True)
    start = sum(map(len, lines[:fn['line'] - 1])) + fn['column'] - 1
    end = sum(map(len, lines[:fn['end_line'] - 1])) + fn['end_column'] - 1
    opening = text.find('{', start, end)
    if opening < 0 or end <= opening:
        raise ValueError('stale rust function span for rustc repair')
    return start, opening, end


def _line_offset(lines: list[str], line_no: int) -> int:
    if line_no < 1 or line_no > len(lines):
        return -1
    return sum(map(len, lines[:line_no - 1]))


def parse_rustc_diagnostics(log_text: str) -> list[dict]:
    """Extract structured syntax, E0384 mutability, and E0308 type diagnostics from rustc output."""
    diags = []
    # Split into diagnostic blocks starting at `error`
    blocks = re.split(r'(?m)(?=^error(?:\[E\d+\])?:)', log_text)
    for blk in blocks:
        blk = blk.strip()
        if not blk.startswith('error'):
            continue
        code_m = re.match(r'^error(?:\[(E\d+)\])?:\s*(.+)', blk)
        if not code_m:
            continue
        code, message = code_m.group(1) or 'SYNTAX', code_m.group(2).strip()
        loc_m = re.search(r'-->\s*[^:\n]+:(\d+):(\d+)', blk)
        line_no = int(loc_m.group(1)) if loc_m else None
        col_no = int(loc_m.group(2)) if loc_m else None
        helps = re.findall(r'help:\s*([^\n]+)', blk)
        diags.append({
            'code': code,
            'message': message,
            'line': line_no,
            'column': col_no,
            'helps': helps,
            'raw': blk,
        })
    return diags


def apply_rustc_repairs(fn: dict, text: str, compiler_log: str) -> tuple[str, list[dict]]:
    """Apply deterministic VERT-style rustc error repairs scoped to `fn`.

    Returns (revised_text, applied_fixes). If no safe span-scoped fix applies,
    returns (text, []).
    """
    diags = parse_rustc_diagnostics(compiler_log)
    if not diags:
        return text, []

    fn_start_line = int(fn['line'])
    fn_end_line = int(fn['end_line'])
    applied = []
    current = text

    for diag in diags:
        lines = current.splitlines(keepends=True)
        code = diag['code']
        msg = diag['message']
        raw = diag['raw']

        # 1. Syntax: mismatched closing delimiter (VERT Fig. 4)
        delim_m = re.search(r"mismatched closing delimiter:\s*`([}\])])`", msg)
        if delim_m:
            bad = delim_m.group(1)
            unclosed_m = re.search(r'^\s*(\d+)\s*\|\s([^\n]*)\n\s*\|\s([ ^-]+)\s*(?:unclosed delimiter|mismatched closing delimiter)', raw, re.M)
            expected = None
            open_line_no = None
            close_col = None
            if unclosed_m:
                open_line_no = int(unclosed_m.group(1))
                src_line = unclosed_m.group(2)
                caret_line = unclosed_m.group(3)
                carets = [i for i, ch in enumerate(caret_line) if ch == '^']
                if carets:
                    open_col = carets[0]
                    if 0 <= open_col < len(src_line):
                        opener = src_line[open_col]
                        expected = {'(': ')', '[': ']', '{': '}'}.get(opener)
                    if len(carets) >= 2:
                        close_col = carets[-1]
            lno = diag['line'] or open_line_no
            if expected and expected != bad and lno is not None and fn_start_line <= lno <= fn_end_line and 1 <= lno <= len(lines):
                line_str = lines[lno - 1]
                if close_col is not None and 0 <= close_col < len(line_str) and line_str[close_col] == bad:
                    idx = close_col
                elif diag['column'] is not None and 0 <= diag['column'] - 1 < len(line_str) and line_str[diag['column'] - 1] == bad:
                    idx = diag['column'] - 1
                else:
                    idx = line_str.rfind(bad)
                if idx >= 0:
                    lines[lno - 1] = line_str[:idx] + expected + line_str[idx + 1:]
                    current = ''.join(lines)
                    applied.append({'kind': 'rustc_delimiter_fix', 'code': code, 'line': lno, 'before': bad, 'after': expected})
                    continue

        # 2. Mutability: E0384 cannot assign to immutable binding/argument (VERT Fig. 6)
        if code == 'E0384' or 'cannot assign to immutable' in msg or ('cannot borrow' in msg and 'as mutable, as it is not declared as mutable' in msg):
            mut_m = re.search(r"help:\s*consider making this binding mutable[^:\n]*:\s*`mut\s+([A-Za-z_]\w*)`", raw)
            if not mut_m:
                mut_m = re.search(r"consider making this binding mutable[^`\n]*`mut\s+([A-Za-z_]\w*)`", raw)
            var_name = mut_m.group(1) if mut_m else None
            if not var_name:
                nm = re.search(r"immutable (?:variable|argument) `([A-Za-z_]\w*)`", msg)
                var_name = nm.group(1) if nm else None
            if var_name:
                # Look for `let <var>` inside function body first (never alter fn signature!)
                body_lines = lines[fn_start_line - 1:fn_end_line]
                changed = False
                for rel_i, ln in enumerate(body_lines):
                    if rel_i == 0:
                        continue  # preserve function signature untouched
                    pat = rf'(\blet\s+)(?!mut\b)({re.escape(var_name)}\b)'
                    if re.search(pat, ln):
                        lines[fn_start_line - 1 + rel_i] = re.sub(pat, r'\1mut \2', ln, count=1)
                        current = ''.join(lines)
                        applied.append({'kind': 'rustc_mut_binding', 'code': code, 'line': fn_start_line + rel_i, 'variable': var_name})
                        changed = True
                        break
                if changed:
                    continue

        # 3. Type mismatch: E0308 borrowing / dereferencing / trailing semicolon (VERT Fig. 5)
        if code == 'E0308':
            # 3a. Consider removing semicolon to return value
            semi_m = re.search(r'^\s*(\d+)\s*\|\s*([^\n]+);\s*\n\s*\|\s*-+\s*help:\s*remove this semicolon to return this value', raw, re.M)
            semi_lno = int(semi_m.group(1)) if semi_m else (diag['line'] if 'remove this semicolon to return this value' in raw else None)
            if semi_lno is not None and fn_start_line < semi_lno <= fn_end_line and 1 <= semi_lno <= len(lines):
                line_str = lines[semi_lno - 1]
                if line_str.rstrip().endswith(';'):
                    stripped = line_str.rstrip()
                    nl = line_str[len(stripped):]
                    lines[semi_lno - 1] = stripped[:-1] + nl
                    current = ''.join(lines)
                    applied.append({'kind': 'rustc_remove_semicolon', 'code': code, 'line': semi_lno})
                    continue

            # 3b. Real rustc multiline suggestion diff for borrow / deref
            diff_m = re.search(
                r'help:\s*(consider (?:mutably )?borrowing[^\n]*|consider dereferencing[^\n]*)\n\s*\|\n\s*(\d+)\s*\|\s([^\n]*)\n\s*\|\s*[+~-]+',
                raw,
            )
            if diff_m:
                help_hdr, d_lno_s, suggested = diff_m.groups()
                d_lno = int(d_lno_s)
                if fn_start_line < d_lno <= fn_end_line and 1 <= d_lno <= len(lines):
                    old_line = lines[d_lno - 1]
                    nl = '\n' if old_line.endswith('\n') else ''
                    if suggested + nl != old_line:
                        kind = 'rustc_borrow_fix' if 'borrowing' in help_hdr else 'rustc_deref_fix'
                        lines[d_lno - 1] = suggested + nl
                        current = ''.join(lines)
                        applied.append({'kind': kind, 'code': code, 'line': d_lno, 'before': old_line.strip(), 'after': suggested.strip()})
                        continue

            lno = diag['line']
            if lno is not None and fn_start_line < lno <= fn_end_line and 1 <= lno <= len(lines):
                line_str = lines[lno - 1]
                # 3c. Inline single-line borrow suggestion fallback
                bor_m = re.search(r"help:\s*consider (?:mutably )?borrowing here[^:\n]*:\s*`(&(?:mut\s+)?([A-Za-z_][\w.]*))`", raw)
                if bor_m:
                    repl, bare = bor_m.group(1), bor_m.group(2)
                    pat = rf'(?<![&\w]){re.escape(bare)}\b'
                    if re.search(pat, line_str):
                        lines[lno - 1] = re.sub(pat, repl, line_str, count=1)
                        current = ''.join(lines)
                        applied.append({'kind': 'rustc_borrow_fix', 'code': code, 'line': lno, 'before': bare, 'after': repl})
                        continue
                # 3d. Inline single-line deref suggestion fallback
                der_m = re.search(r"help:\s*consider dereferencing[^:\n]*:\s*`(\*([A-Za-z_][\w.]*))`", raw)
                if der_m:
                    repl, bare = der_m.group(1), der_m.group(2)
                    pat = rf'(?<![*\w]){re.escape(bare)}\b'
                    if re.search(pat, line_str):
                        lines[lno - 1] = re.sub(pat, repl, line_str, count=1)
                        current = ''.join(lines)
                        applied.append({'kind': 'rustc_deref_fix', 'code': code, 'line': lno, 'before': bare, 'after': repl})
                        continue
                # 3e. Cast suggestion: `expected `T`, found `U``
                cast_m = re.search(r"expected `([iu](?:8|16|32|64|size))`, found `([iu](?:8|16|32|64|size))`", raw)
                if cast_m and diag['column'] is not None:
                    exp_ty = cast_m.group(1)
                    idx = diag['column'] - 1
                    tok_m = re.match(r'[A-Za-z_]\w*', line_str[idx:]) if 0 <= idx < len(line_str) else None
                    if tok_m:
                        tok = tok_m.group(0)
                        lines[lno - 1] = line_str[:idx] + f'({tok} as {exp_ty})' + line_str[idx + len(tok):]
                        current = ''.join(lines)
                        applied.append({'kind': 'rustc_cast_fix', 'code': code, 'line': lno, 'before': tok, 'after': f'({tok} as {exp_ty})'})
                        continue

    return current, applied
