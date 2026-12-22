"""Generalizable composite bounded equivalence contracts.

Covers three recurring real-world C-to-Rust semantic patterns through
compiler-checked C/Rust adapters verified by the existing LLVM/cvc5 SMT
engine + independent SMT-LIB 2.6 replay + native ABI replay:

  1. `callback_observer` — Deterministic bounded event-stream / callback
     parsers: C `(input, handler_cb, void *user)` or `(reader_cb, void *stream,
     handler_cb, void *user)` paired with Rust generic closures
     `FnMut(&str/&[u8], ...) -> bool`. Observes exact return code + callback
     invocation count + exact byte content of every callback argument across
     all symbolic inputs and all symbolic callback continue/abort schedules.

  2. `struct_array_out` — Bounded struct-array + out-length contracts:
     C `(T *arr, int|size_t *len, ...)` paired with Rust `(&mut [R], &mut usize, ...)`
     or `(&mut Vec<R>, ...)` or `(...) -> Result<Vec<R>, E>`, including 128-bit
     integer fields/arguments marshaled through the flat logical byte buffer.

  3. `argv_state` — Bounded `char **` string-array (`argv`) + optional state
     record + optional sentinel-terminated option struct slice + optional aux
     C strings + optional `int *out_index` + in-place init (`void init(S*)`)
     paired with Rust constructors (`S::new(...) -> Self`) and slice/state APIs.

All relations are untrusted hypotheses discovered purely from source types
and AST declarations; every verdict requires full LLVM IR + cvc5 SMT proof,
independent .smt2 replay, and native C/Rust ABI replay.
"""
from __future__ import annotations

import copy
import hashlib
import itertools
import json
from pathlib import Path
import re
import time

from .records import IDENTIFIER, PATH, _walk


def _norm(s: str) -> str:
    return ' '.join((s or '').split())


def _strip_lifetime(ty: str) -> str:
    return re.sub(r"&'[A-Za-z_]\w*\s+", '&', _norm(ty))


def _is_const_char_ptr(ty: str) -> bool:
    return bool(re.fullmatch(r'const\s+(?:unsigned\s+)?char\s*\*', _norm(ty)))


def _is_mut_char_ptr(ty: str) -> bool:
    return bool(re.fullmatch(r'(?:unsigned\s+)?char\s*\*', _norm(ty)))


def _is_any_char_ptr(ty: str) -> bool:
    return _is_const_char_ptr(ty) or _is_mut_char_ptr(ty)


def _is_argv_param(p: dict) -> dict | None:
    t = _norm(p.get('type', ''))
    d = _norm(p.get('desugared_type', ''))
    for s in (t, d):
        if re.fullmatch(r'(?:const\s+)?char\s*\*\s*const\s*\*', s) or re.fullmatch(r'(?:const\s+)?char\s*\*\s*const\s*\[\s*\]', s):
            return {'mutable': False, 'const_elem': True}
        if re.fullmatch(r'char\s*\*\s*\*', s) or re.fullmatch(r'char\s*\*\s*\[\s*\]', s):
            return {'mutable': True, 'const_elem': False}
    return None


def _is_void_ptr(p: dict) -> bool:
    t = _norm(p.get('type', ''))
    d = _norm(p.get('desugared_type', ''))
    return any(re.fullmatch(r'(?:const\s+)?void\s*\*', s) for s in (t, d))


def _is_int_like(p: dict) -> str | None:
    from .verify import _c_type
    try:
        cty = _c_type(p.get('type', ''), p.get('desugared_type', ''))
    except ValueError:
        return None
    if cty in {'i8', 'u8', 'i16', 'u16', 'i32', 'u32', 'i64', 'u64', 'i128', 'u128'}:
        return cty
    return None


def _c_int_ptr_elem(p: dict) -> str | None:
    t = _norm(p.get('type', ''))
    d = _norm(p.get('desugared_type', ''))
    for s in (t, d):
        m = re.fullmatch(r'(int|int32_t|size_t|unsigned long|uint64_t|int64_t)\s*\*', s)
        if m:
            base = m.group(1)
            return {'int': 'i32', 'int32_t': 'i32', 'size_t': 'u64', 'unsigned long': 'u64', 'uint64_t': 'u64', 'int64_t': 'i64'}[base]
    return None


def _c_struct_ptr_info(p: dict) -> dict | None:
    t = _norm(p.get('type', ''))
    m = re.fullmatch(r'(const\s+)?((?:struct\s+)?[A-Za-z_]\w*)\s*\*', t)
    if not m:
        return None
    base = m.group(2)
    if base in {'void', 'char', 'unsigned char', 'signed char', 'int', 'long', 'short',
                'float', 'double', 'FILE', 'uint8_t', 'int8_t', 'uint16_t', 'int16_t',
                'uint32_t', 'int32_t', 'uint64_t', 'int64_t', 'size_t', 'ssize_t', 'bool', '_Bool'}:
        return None
    # Reject function-pointer typedefs (caller validates struct declaration in AST)
    return {'const': bool(m.group(1)), 'type': base, 'name': p['name']}


def _c_fn_ptr_sig(p: dict) -> dict | None:
    """Detect C function pointer parameter from desugared_type or type."""
    for s in (_norm(p.get('desugared_type', '')), _norm(p.get('type', ''))):
        m = re.fullmatch(r'(.+?)\(\s*\*\s*\)\s*\((.*)\)', s)
        if m:
            ret = _norm(m.group(1))
            raw_args = [a.strip() for a in m.group(2).split(',') if a.strip() and a.strip() != 'void']
            return {'ret': ret, 'args': raw_args, 'nominal': _norm(p.get('type', ''))}
    return None


def _rust_where_fnmut(r_fn: dict, rroot: Path) -> dict | None:
    """Parse Rust `where F: FnMut(T0, ...) -> bool` (or inline generic bound) from source."""
    try:
        src = (Path(rroot) / r_fn['file']).read_text()
    except OSError:
        return None
    lines = src.splitlines(keepends=True)
    line_no = r_fn.get('line', 0)
    if not 1 <= line_no <= len(lines):
        return None
    pos = sum(map(len, lines[:line_no - 1])) + r_fn.get('column', 1) - 1
    header = src[pos:pos + 600]
    brace = header.find('{')
    if brace == -1:
        return None
    sig = _norm(header[:brace])
    # Match `F: FnMut(...) -> bool` in where clause or generic bounds
    m = re.search(r'\b([A-Za-z_]\w*)\s*:\s*Fn(?:Mut)?\s*\(([^)]*)\)\s*->\s*(bool|i32)\b', sig)
    if not m:
        return None
    gp, args_s, ret_t = m.groups()
    arg_tys = [_strip_lifetime(a.strip()).replace(' ', '') for a in args_s.split(',') if a.strip()]
    return {'generic': gp, 'args': arg_tys, 'ret': ret_t}


def _rust_has_generics(r_fn: dict, rroot: Path) -> bool:
    try:
        src = (Path(rroot) / r_fn['file']).read_text()
    except OSError:
        return True
    lines = src.splitlines(keepends=True)
    line_no = r_fn.get('line', 0)
    if not 1 <= line_no <= len(lines):
        return True
    pos = sum(map(len, lines[:line_no - 1])) + r_fn.get('column', 1) - 1
    header = src[pos:pos + 300]
    return bool(re.match(r'(?:pub(?:\([^)]*\))?\s+)?(?:unsafe\s+)?fn\s+' + re.escape(r_fn['name']) + r'\s*<', header))


def _name_norm(n: str) -> str:
    return re.sub(r'[^a-z0-9]', '', (n or '').lower())


def composite_shape(fn: dict) -> bool:
    """Scheduling hint: C function looks like callback-parser, struct-array, or argv/state."""
    params = fn.get('params', [])
    if not params:
        return False
    has_argv = any(_is_argv_param(p) is not None for p in params)
    has_struct_ptr = any(_c_struct_ptr_info(p) is not None for p in params)
    has_fn_ptr = any(_c_fn_ptr_sig(p) is not None for p in params)
    has_int_ptr = any(_c_int_ptr_elem(p) is not None for p in params)
    return has_argv or (has_struct_ptr and (has_int_ptr or len(params) <= 6)) or has_fn_ptr


# ---------------------------------------------------------------------------
# Family C: Deterministic Bounded Callback / Event-Stream Observer
# ---------------------------------------------------------------------------

def _propose_callback_observer(c: dict, r: dict, croot: Path, rroot: Path, loop_bound: int) -> list[dict]:
    from .verify import _c_type
    try:
        c_ret = _c_type(c.get('return_type', '').split('(', 1)[0], c.get('return_desugared_type', ''))
    except ValueError:
        return []
    if c_ret not in {'i32', 'i64'}:
        return []
    r_ret = _norm(r.get('return_type', ''))
    if r_ret not in {'i32', 'i64'} or r_ret != c_ret:
        return []
    if r.get('receiver') or r.get('is_method'):
        return []
    fnmut = _rust_where_fnmut(r, rroot)
    if not fnmut or not 1 <= len(fnmut['args']) <= 4:
        return []
    if not all(a in {'&str', '&[u8]'} for a in fnmut['args']):
        return []
    if fnmut['ret'] != 'bool':
        return []

    rparams = r.get('params', [])
    if len(rparams) != 2:
        return []
    r_in = None; r_cb = None
    for rp in rparams:
        rt = _strip_lifetime(rp['type']).replace(' ', '')
        if rt in {'&str', '&[u8]'}:
            r_in = {'name': rp['name'], 'form': 'str_ref' if rt == '&str' else 'u8_slice'}
        elif rt == fnmut['generic'] or rt == f'mut{fnmut["generic"]}':
            r_cb = {'name': rp['name']}
    if not r_in or not r_cb:
        return []

    # Inspect C parameters for (input, handler, user) or (input, len, handler, user) or (reader, stream, handler, user)
    cparams = c.get('params', [])
    if len(cparams) not in (3, 4):
        return []
    # Find handler callback param: int (*)(void*, const char*, ...) with len(fnmut['args']) const char* args
    cb_arity = len(fnmut['args'])
    handler_idx = None; user_idx = None
    for idx, cp in enumerate(cparams):
        sig = _c_fn_ptr_sig(cp)
        if not sig:
            continue
        if sig['ret'] in {'int', 'int32_t'} and len(sig['args']) == cb_arity + 1:
            if re.fullmatch(r'void\s*\*', sig['args'][0]) and all(_is_const_char_ptr(a) for a in sig['args'][1:]):
                handler_idx = idx
                break
    if handler_idx is None:
        return []
    # Find void* user param (prefer immediately after handler)
    for idx in range(len(cparams)):
        if idx != handler_idx and _is_void_ptr(cparams[idx]):
            user_idx = idx
            if idx == handler_idx + 1:
                break
    if user_idx is None:
        return []

    rem = [i for i in range(len(cparams)) if i not in {handler_idx, user_idx}]
    c_input_mode = None
    c_in_arg = None; c_len_arg = None; c_reader_arg = None; c_stream_arg = None
    if len(rem) == 1 and _is_const_char_ptr(cparams[rem[0]]['type']):
        c_input_mode = 'cstring'
        c_in_arg = cparams[rem[0]]['name']
    elif len(rem) == 2:
        p0, p1 = cparams[rem[0]], cparams[rem[1]]
        if _is_const_char_ptr(p0['type']) and _is_int_like(p1) in {'u64', 'i64', 'u32', 'i32'}:
            c_input_mode = 'counted_bytes'
            c_in_arg = p0['name']; c_len_arg = p1['name']
        else:
            # Check reader_stream: (char *(*)(char *, int, void *), void *)
            rsig = _c_fn_ptr_sig(p0)
            if (rsig and _is_mut_char_ptr(rsig['ret']) and len(rsig['args']) == 3
                    and _is_mut_char_ptr(rsig['args'][0]) and rsig['args'][1] in {'int', 'int32_t'}
                    and re.fullmatch(r'void\s*\*', rsig['args'][2]) and _is_void_ptr(p1)):
                c_input_mode = 'reader_stream'
                c_reader_arg = p0['name']; c_stream_arg = p1['name']
    if c_input_mode is None:
        return []

    ascii_only = (r_in['form'] == 'str_ref') or any(a == '&str' for a in fnmut['args'])
    rel = {
        'kind': 'composite_contract',
        'family': 'callback_observer',
        'c_input_mode': c_input_mode,
        'c_in_arg': c_in_arg,
        'c_len_arg': c_len_arg,
        'c_reader_arg': c_reader_arg,
        'c_stream_arg': c_stream_arg,
        'c_handler_arg': cparams[handler_idx]['name'],
        'c_handler_typedef': _norm(cparams[handler_idx]['type']),
        'c_user_arg': cparams[user_idx]['name'],
        'rust_in_arg': r_in['name'],
        'rust_in_form': r_in['form'],
        'rust_cb_arg': r_cb['name'],
        'cb_arity': cb_arity,
        'cb_arg_forms': list(fnmut['args']),
        'return_type': c_ret,
        'ascii_only': ascii_only,
        'max_length': 2,
        'max_events': 2,
        'max_arg_bytes': 4,
        'loop_bound': max(loop_bound, 16),
    }
    return [rel]


def _topologies_callback_observer(rel: dict) -> list[dict]:
    max_len = int(rel['max_length'])
    max_ev = int(rel['max_events'])
    max_arg = int(rel['max_arg_bytes'])
    arity = int(rel['cb_arity'])
    log_bytes = 1 + max_ev * arity * (1 + max_arg)
    c_mode = rel['c_input_mode']
    ascii_only = bool(rel['ascii_only'])
    rows = []
    for L in range(max_len + 1):
        in_sz = L + 1 if c_mode == 'cstring' else max(1, L)
        allocs = [
            {'bytes': in_sz, 'elements': in_sz, 'element': 'u8', 'mutable': False},
            {'bytes': log_bytes, 'elements': log_bytes, 'element': 'u8', 'mutable': True},
        ]
        pmap = [{'kind': 'allocation', 'allocation': 0}, {'kind': 'allocation', 'allocation': 1}]
        bcs = []
        if c_mode == 'cstring':
            bcs.append({'allocation': 0, 'kind': 'cstring', 'payload_length': L, 'ascii_only': ascii_only})
        else:
            # Counted bytes / stream reader: exclude embedded NUL for C string-oriented line readers when ascii_only or cstring-based
            # Keep raw bytes unconstrained except ASCII when Rust requires &str
            if ascii_only and L > 0:
                bcs.append({'allocation': 0, 'kind': 'ascii_bytes', 'payload_length': L, 'nonzero': True})
            elif L > 0:
                # Explicitly note: C line-oriented readers using strlen/NUL-terminated buffers cannot distinguish post-NUL bytes
                # on the same line; enforce nonzero bytes ONLY when c_mode == 'reader_stream' or 'counted_bytes' with C string handler
                bcs.append({'allocation': 0, 'kind': 'byte_range', 'start': 0, 'end': L, 'min': 1, 'max': 0x7F if ascii_only else 0xFF})
        if L <= 1:
            rows.append({
                'label': f'len_{L}',
                'length': L,
                'log_bytes': log_bytes,
                'allocations': allocs,
                'pointer_map': pmap,
                'byte_constraints': bcs,
            })
        else:
            # Disjoint, 100%-exhaustive case-split on first newline position:
            # {no '\n'} U {first '\n' at 0} U ... U {first '\n' at L-1} covers EVERY possible L-byte input.
            rows.append({
                'label': f'len_{L}_nonl',
                'length': L,
                'log_bytes': log_bytes,
                'allocations': allocs,
                'pointer_map': pmap,
                'byte_constraints': bcs + [{'allocation': 0, 'kind': 'byte_neq', 'start': 0, 'end': L, 'value': 10}],
            })
            for nl_pos in range(L):
                part_bcs = list(bcs)
                if nl_pos > 0:
                    part_bcs.append({'allocation': 0, 'kind': 'byte_neq', 'start': 0, 'end': nl_pos, 'value': 10})
                part_bcs.append({'allocation': 0, 'kind': 'byte_eq', 'index': nl_pos, 'value': 10})
                rows.append({
                    'label': f'len_{L}_nl{nl_pos}',
                    'length': L,
                    'log_bytes': log_bytes,
                    'allocations': allocs,
                    'pointer_map': pmap,
                    'byte_constraints': part_bcs,
                })
    return rows


def _adapters_callback_observer(c: dict, r: dict, cpath: Path, rpath: Path, rel: dict, topo: dict, crate_context: bool) -> tuple[str, str, dict]:
    from .verify import C_CANONICAL
    L = int(topo['length'])
    log_bytes = int(topo['log_bytes'])
    max_ev = int(rel['max_events'])
    max_arg = int(rel['max_arg_bytes'])
    arity = int(rel['cb_arity'])
    ret_ty = rel['return_type']
    c_ret = C_CANONICAL[ret_ty]
    c_mode = rel['c_input_mode']
    stride = arity * (1 + max_arg)

    c_cb_params = ', '.join([f'const char *a{k}' for k in range(arity)])
    c_cb_copy = []
    for k in range(arity):
        off_expr = f'1 + idx * {stride} + {k * (1 + max_arg)}'
        c_cb_copy.append(
            f'    {{ uint8_t _al = 0; if (a{k}) {{ while (_al < {max_arg} && a{k}[_al] != 0) {{ ctx->log[{off_expr} + 1 + _al] = (uint8_t)a{k}[_al]; _al++; }} }} ctx->log[{off_expr}] = _al; }}'
        )

    c_helper = (
        '#include <stdint.h>\n#include <stddef.h>\n#include <stdbool.h>\n#include <limits.h>\n'
        '#include ' + json.dumps(str(cpath)) + '\n'
        'typedef struct { uint8_t *log; uint8_t mask; } _am_cb_ctx_t;\n'
        f'static int _am_cb_obs(void *user, {c_cb_params}) {{\n'
        '    _am_cb_ctx_t *ctx = (_am_cb_ctx_t *)user;\n'
        '    uint8_t idx = ctx->log[0];\n'
        '    if (idx < 255) ctx->log[0] = (uint8_t)(idx + 1);\n'
        f'    if (idx < {max_ev}) {{\n'
        + '\n'.join(c_cb_copy) + '\n'
        '    }\n'
        '    return (idx < 8) ? (int)((ctx->mask >> idx) & 1u) : 1;\n'
        '}\n'
    )
    if c_mode == 'reader_stream':
        c_helper += (
            'typedef struct { const uint8_t *ptr; size_t left; } _am_rdr_ctx_t;\n'
            'static char *_am_mem_reader(char *str, int num, void *stream) {\n'
            '    _am_rdr_ctx_t *st = (_am_rdr_ctx_t *)stream;\n'
            '    if (st->left == 0 || num <= 1) return (char *)0;\n'
            '    size_t i = 0; size_t cap = (size_t)(num - 1);\n'
            '    while (i < cap && st->left > 0) {\n'
            '        uint8_t ch = *st->ptr++; st->left--;\n'
            '        str[i++] = (char)ch;\n'
            '        if (ch == \'\\n\') break;\n'
            '    }\n'
            '    str[i] = 0;\n'
            '    return str;\n'
            '}\n'
        )

    c_arg_map = {
        rel['c_handler_arg']: '_am_cb_obs',
        rel['c_user_arg']: '&_ctx',
    }
    c_setup = [
        f'for (size_t _zi = 0; _zi < {log_bytes}; _zi++) out_log[_zi] = 0;',
        '_am_cb_ctx_t _ctx = { out_log, cb_mask };',
    ]
    if c_mode == 'cstring':
        c_arg_map[rel['c_in_arg']] = '(const char *)in_buf'
    elif c_mode == 'counted_bytes':
        c_arg_map[rel['c_in_arg']] = '(const char *)in_buf'
        c_arg_map[rel['c_len_arg']] = f'{L}u'
    elif c_mode == 'reader_stream':
        c_setup.append(f'_am_rdr_ctx_t _rst = {{ in_buf, {L}u }};')
        c_arg_map[rel['c_reader_arg']] = '_am_mem_reader'
        c_arg_map[rel['c_stream_arg']] = '&_rst'

    c_call_args = ', '.join(c_arg_map[p['name']] for p in c['params'])
    ctext = (
        c_helper
        + f'{c_ret} automatch_entry(const uint8_t *in_buf, uint8_t *out_log, uint8_t cb_mask) {{\n'
        + '\n'.join('    ' + s for s in c_setup) + '\n'
        + f'    return ({c_ret}){c["name"]}({c_call_args});\n'
        + '}\n'
    )

    # Rust adapter
    r_in_setup = []
    if rel['rust_in_form'] == 'str_ref':
        r_in_setup.append(
            f'let _raw: &[u8] = unsafe {{ core::slice::from_raw_parts(in_buf, {L}) }};\n'
            f'let mut _ak: usize = 0;\n'
            f'while _ak < {L} {{ if _raw[_ak] > 0x7Fu8 {{ panic!("non-ascii"); }} _ak += 1; }}\n'
            f'let _rin: &str = unsafe {{ core::str::from_utf8_unchecked(_raw) }};'
        )
    else:
        r_in_setup.append(f'let _rin: &[u8] = unsafe {{ core::slice::from_raw_parts(in_buf, {L}) }};')

    r_cb_params = ', '.join(f'a{k}: {ty}' for k, ty in enumerate(rel['cb_arg_forms']))
    r_cb_copy = []
    for k, ty in enumerate(rel['cb_arg_forms']):
        bexpr = f'a{k}.as_bytes()' if ty == '&str' else f'a{k}'
        off_expr = f'1usize + (_idx as usize) * {stride} + {k * (1 + max_arg)}'
        r_cb_copy.append(
            f'        {{ let _ab: &[u8] = {bexpr}; let mut _al: usize = 0; while _al < {max_arg} && _al < _ab.len() && _ab[_al] != 0 {{ _log[{off_expr} + 1 + _al] = _ab[_al]; _al += 1; }} _log[{off_expr}] = _al as u8; }}'
        )

    r_arg_map = {rel['rust_in_arg']: '_rin', rel['rust_cb_arg']: '_cb'}
    r_call_args = ', '.join(r_arg_map[p['name']] for p in r['params'])
    rbody = (
        '\n'.join(r_in_setup) + '\n'
        + f'let _log: &mut [u8] = unsafe {{ core::slice::from_raw_parts_mut(out_log, {log_bytes}) }};\n'
        + f'for _zi in 0..{log_bytes}usize {{ _log[_zi] = 0; }}\n'
        + f'let _cb = |{r_cb_params}| -> bool {{\n'
        + '    let _idx = _log[0];\n'
        + '    if _idx < 255 { _log[0] = _idx + 1; }\n'
        + f'    if (_idx as usize) < {max_ev} {{\n'
        + '\n'.join(r_cb_copy) + '\n'
        + '    }\n'
        + '    if _idx < 8 { ((cb_mask >> _idx) & 1) != 0 } else { true }\n'
        + '};\n'
        + f'{r["name"]}({r_call_args}) as {ret_ty}'
    )
    rtext = (
        'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n'
        '#[no_mangle]\n'
        f'pub extern "C" fn automatch_entry(in_buf: *const u8, out_log: *mut u8, cb_mask: u8) -> {ret_ty} {{\n'
        + rbody + '\n}\n}\n'
    )
    spec = {
        'inputs': ['ptr', 'ptr', 'u8'],
        'output': ret_ty,
        'allocations': list(topo['allocations']),
        'pointer_map': list(topo['pointer_map']),
        'byte_constraints': list(topo['byte_constraints']),
        'loop_bound': rel['loop_bound'],
    }
    return ctext, rtext, spec


# ---------------------------------------------------------------------------
# Family A: Bounded Struct-Array + Out-Length (with u128/i128 support)
# ---------------------------------------------------------------------------

def _scalar_width(ty: str) -> int:
    if ty == 'bool':
        return 1
    if ty == 'f64':
        return 8
    return int(ty[1:]) // 8


def _propose_struct_array_out(c: dict, r: dict, croot: Path, rroot: Path, c_flags: list[str], loop_bound: int) -> list[dict]:
    from .state_shapes import c_record as state_c_record, rust_record as state_rust_record
    from .verify import _c_type, _scalar_type
    if r.get('receiver') or r.get('is_method') or _rust_has_generics(r, rroot):
        return []
    c_ret = _norm(c.get('return_type', '').split('(', 1)[0])
    if c_ret != 'void':
        return []

    cparams = c.get('params', [])
    rparams = r.get('params', [])
    # Find C (T *arr, int|size_t *out_len)
    c_arr = None; c_lenp = None
    for p in cparams:
        sp = _c_struct_ptr_info(p)
        if sp and not sp['const'] and c_arr is None:
            c_arr = sp
        elif _c_int_ptr_elem(p) is not None and c_lenp is None:
            c_lenp = {'name': p['name'], 'type': _c_int_ptr_elem(p), 'nominal': p['type']}
    if not c_arr or not c_lenp:
        return []

    # Identify Rust array output form:
    # (a) (&mut [R], &mut usize/i32) -> () | Result<(), E>
    # (b) (&mut Vec<R>) -> () | Result<(), E>
    # (c) (...) -> Result<Vec<R>, E> | Vec<R>
    r_ret = _norm(r.get('return_type', '')).replace(' ', '')
    r_mode = None; r_struct_type = None; r_arr_arg = None; r_len_arg = None; r_ret_is_result = False
    for p in rparams:
        rt = _strip_lifetime(p['type']).replace(' ', '')
        m_sl = re.fullmatch(r'&mut\[([A-Za-z_]\w*)\]', rt)
        m_vec = re.fullmatch(r'&mutVec<([A-Za-z_]\w*)>', rt)
        if m_sl:
            r_mode = 'mut_slice'; r_struct_type = m_sl.group(1); r_arr_arg = p['name']
        elif m_vec:
            r_mode = 'mut_vec'; r_struct_type = m_vec.group(1); r_arr_arg = p['name']
    if r_mode == 'mut_slice':
        for p in rparams:
            rt = _strip_lifetime(p['type']).replace(' ', '')
            if rt in {'&mutusize', '&muti32', '&mutu64', '&muti64'}:
                r_len_arg = {'name': p['name'], 'elem': rt[4:]}
                break
        if not r_len_arg:
            return []
        if r_ret == '()':
            r_ret_is_result = False
        elif r_ret.startswith('Result<(),') and r_ret.endswith('>'):
            r_ret_is_result = True
        else:
            return []
    elif r_mode == 'mut_vec':
        if r_ret == '()':
            r_ret_is_result = False
        elif r_ret.startswith('Result<(),') and r_ret.endswith('>'):
            r_ret_is_result = True
        else:
            return []
    else:
        m_rv = re.fullmatch(r'Result<Vec<([A-Za-z_]\w*)>,.+>', r_ret)
        m_v = re.fullmatch(r'Vec<([A-Za-z_]\w*)>', r_ret)
        if m_rv:
            r_mode = 'ret_vec'; r_struct_type = m_rv.group(1); r_ret_is_result = True
        elif m_v:
            r_mode = 'ret_vec'; r_struct_type = m_v.group(1); r_ret_is_result = False
        else:
            return []

    try:
        crec = state_c_record(c, croot, c_arr['type'], tuple(c_flags or ()))
        rrec = state_rust_record(rroot, r_struct_type)
    except ValueError:
        return []
    if len(crec['fields']) != len(rrec['fields']) or not crec['fields']:
        return []
    # Match struct fields bijectively by exact name & type (or unique type order)
    c_by_name = {f['name']: f for f in crec['fields']}
    r_by_name = {f['name']: f for f in rrec['fields']}
    if set(c_by_name) == set(r_by_name) and all(c_by_name[n]['type'] == r_by_name[n]['type'] for n in c_by_name):
        fields = [{'c_field': f['name'], 'rust_field': f['name'], 'type': f['type']} for f in crec['fields']]
    elif [f['type'] for f in crec['fields']] == [f['type'] for f in rrec['fields']]:
        fields = [{'c_field': cf['name'], 'rust_field': rf['name'], 'type': cf['type']} for cf, rf in zip(crec['fields'], rrec['fields'])]
    else:
        return []

    # Check remaining params: pure scalars (append mode) vs optional (const char*, len) + scalars
    c_used = {c_arr['name'], c_lenp['name']}
    r_used = ({r_arr_arg} if r_arr_arg else set()) | ({r_len_arg['name']} if r_len_arg else set())
    rem_c = [p for p in cparams if p['name'] not in c_used]
    rem_r = [p for p in rparams if p['name'] not in r_used]

    # Mode 1: Pure scalar append (e.g. add_minimizer)
    if all(_is_int_like(p) is not None for p in rem_c) and len(rem_c) == len(rem_r):
        scalars = []
        ok = True
        for cp_p, rp_p in zip(rem_c, rem_r):
            ct = _is_int_like(cp_p)
            try:
                rt = _scalar_type(rp_p['type'], 'Rust')
            except ValueError:
                ok = False; break
            if ct != rt:
                ok = False; break
            scalars.append({'c_arg': cp_p['name'], 'rust_arg': rp_p['name'], 'type': ct, 'rust_raw': _norm(rp_p['type']), 'c_raw': _norm(cp_p['type'])})
        if ok:
            return [{
                'kind': 'composite_contract',
                'family': 'struct_array_out',
                'submode': 'append',
                'c_struct': c_arr['type'],
                'rust_struct': r_struct_type,
                'c_arr_arg': c_arr['name'],
                'c_len_arg': c_lenp['name'],
                'c_len_type': c_lenp['type'],
                'rust_mode': r_mode,
                'rust_arr_arg': r_arr_arg,
                'rust_len_arg': r_len_arg['name'] if r_len_arg else None,
                'rust_len_elem': r_len_arg['elem'] if r_len_arg else None,
                'rust_ret_is_result': r_ret_is_result,
                'fields': fields,
                'scalars': scalars,
                'max_elements': 3,
                'loop_bound': max(loop_bound, 16),
            }]
    return []


def _topologies_struct_array_out(rel: dict) -> list[dict]:
    cap = int(rel['max_elements'])
    elem_bytes = sum(_scalar_width(f['type']) for f in rel['fields'])
    scalar_bytes = sum(_scalar_width(s['type']) for s in rel['scalars'])
    # Layout of logical buffer:
    # [0]: init/final count (u8, masked to 0..cap-1 on input so append stays in bounds)
    # [1 .. 1 + cap * elem_bytes]: array elements
    # [1 + cap * elem_bytes .. + scalar_bytes]: scalar inputs (supports u128 cleanly!)
    total = 1 + cap * elem_bytes + scalar_bytes
    return [{
        'label': f'cap_{cap}',
        'logical_bytes': total,
        'elem_bytes': elem_bytes,
        'allocations': [{'bytes': total, 'elements': total, 'element': 'u8', 'mutable': True}],
        'pointer_map': [{'kind': 'allocation', 'allocation': 0}],
        'byte_constraints': [],
    }]


def _adapters_struct_array_out(c: dict, r: dict, cpath: Path, rpath: Path, rel: dict, topo: dict, crate_context: bool) -> tuple[str, str, dict]:
    from .verify import C_CANONICAL
    cap = int(rel['max_elements'])
    total = int(topo['logical_bytes'])
    elem_bytes = int(topo['elem_bytes'])
    c_st = rel['c_struct']; r_st = rel['rust_struct']
    fields = rel['fields']; scalars = rel['scalars']

    # Build C adapter
    c_lines = [
        '#include <stdint.h>', '#include <stddef.h>', '#include <stdbool.h>',
        '#include ' + json.dumps(str(cpath)),
        'uint8_t automatch_entry(uint8_t *logical) {',
        f'    int _cnt_init = (int)(logical[0] % {cap}u);',
        f'    {C_CANONICAL[rel["c_len_type"]]} _len = ({C_CANONICAL[rel["c_len_type"]]})_cnt_init;',
        f'    {c_st} _arr[{cap}];',
        f'    __builtin_memset(_arr, 0, sizeof(_arr));',
    ]
    for k in range(cap):
        base = 1 + k * elem_bytes
        foff = base
        for f in fields:
            w = _scalar_width(f['type'])
            c_lines.append(f'    __builtin_memcpy(&_arr[{k}].{f["c_field"]}, logical + {foff}, {w});')
            foff += w
    soff = 1 + cap * elem_bytes
    c_arg_map = {rel['c_arr_arg']: '_arr', rel['c_len_arg']: '&_len'}
    for si, s in enumerate(scalars):
        w = _scalar_width(s['type'])
        cty = C_CANONICAL[s['type']]
        c_lines.append(f'    {cty} _s{si} = 0; __builtin_memcpy(&_s{si}, logical + {soff}, {w});')
        c_arg_map[s['c_arg']] = f'({s["c_raw"]})_s{si}'
        soff += w
    c_call = ', '.join(c_arg_map[p['name']] for p in c['params'])
    c_lines.append(f'    {c["name"]}({c_call});')
    c_lines.append('    logical[0] = (uint8_t)_len;')
    for k in range(cap):
        base = 1 + k * elem_bytes
        foff = base
        c_lines.append(f'    if ({k} < (int)_len) {{')
        for f in fields:
            w = _scalar_width(f['type'])
            c_lines.append(f'        __builtin_memcpy(logical + {foff}, &_arr[{k}].{f["c_field"]}, {w});')
            foff += w
        c_lines.append(f'    }} else {{ __builtin_memset(logical + {base}, 0, {elem_bytes}); }}')
    c_lines.append('    return 0;')
    c_lines.append('}')
    ctext = '\n'.join(c_lines) + '\n'

    # Build Rust adapter
    r_lines = [
        f'let _bytes: &mut [u8] = unsafe {{ core::slice::from_raw_parts_mut(logical, {total}) }};',
        f'let mut _len: usize = (_bytes[0] as usize) % {cap};',
    ]
    elem_inits = []
    for k in range(cap):
        base = 1 + k * elem_bytes
        foff = base
        f_inits = []
        for f in fields:
            w = _scalar_width(f['type']); fty = f['type']
            if fty == 'bool':
                f_inits.append(f'{f["rust_field"]}: (_bytes[{foff}] & 1) != 0')
            else:
                f_inits.append(f'{f["rust_field"]}: {fty}::from_le_bytes(_bytes[{foff}..{foff+w}].try_into().unwrap()) as _')
            foff += w
        elem_inits.append(f'{r_st} {{ ' + ', '.join(f_inits) + ' }')
    if rel['rust_mode'] == 'mut_slice':
        r_lines.append(f'let mut _arr: [{r_st}; {cap}] = [' + ', '.join(elem_inits) + '];')
        if rel['rust_len_elem'] != 'usize':
            r_lines.append(f'let mut _len_t = _len as {rel["rust_len_elem"]};')
    else:
        r_lines.append(f'let mut _vec: Vec<{r_st}> = Vec::with_capacity({cap});')
        for k in range(cap):
            r_lines.append(f'if {k} < _len {{ _vec.push({elem_inits[k]}); }}')

    soff = 1 + cap * elem_bytes
    r_arg_map = {}
    if rel['rust_mode'] == 'mut_slice':
        r_arg_map[rel['rust_arr_arg']] = '&mut _arr'
        r_arg_map[rel['rust_len_arg']] = '&mut _len' if rel['rust_len_elem'] == 'usize' else '&mut _len_t'
    else:
        r_arg_map[rel['rust_arr_arg']] = '&mut _vec'
    for si, s in enumerate(scalars):
        w = _scalar_width(s['type']); sty = s['type']
        r_lines.append(f'let _s{si}: {s["rust_raw"]} = {sty}::from_le_bytes(_bytes[{soff}..{soff+w}].try_into().unwrap()) as {s["rust_raw"]};')
        r_arg_map[s['rust_arg']] = f'_s{si}'
        soff += w
    r_call = ', '.join(r_arg_map[p['name']] for p in r['params'])
    if rel['rust_ret_is_result']:
        r_lines.append(f'let _rc: u8 = match {r["name"]}({r_call}) {{ Ok(()) => 0u8, Err(_) => 1u8 }};')
    else:
        r_lines.append(f'{r["name"]}({r_call}); let _rc: u8 = 0u8;')
    if rel['rust_mode'] == 'mut_slice':
        if rel['rust_len_elem'] != 'usize':
            r_lines.append('_len = _len_t as usize;')
        arr_expr = '_arr'
    else:
        r_lines.append('_len = _vec.len();')
        arr_expr = '_vec'
    r_lines.append('_bytes[0] = _len as u8;')
    for k in range(cap):
        base = 1 + k * elem_bytes
        foff = base
        r_lines.append(f'if {k} < _len {{')
        for f in fields:
            w = _scalar_width(f['type']); fty = f['type']
            if fty == 'bool':
                r_lines.append(f'    _bytes[{foff}] = if {arr_expr}[{k}].{f["rust_field"]} {{ 1 }} else {{ 0 }};')
            else:
                r_lines.append(f'    _bytes[{foff}..{foff+w}].copy_from_slice(&(({arr_expr}[{k}].{f["rust_field"]} as {fty}).to_le_bytes()));')
            foff += w
        r_lines.append(f'}} else {{ for _z in {base}..{base+elem_bytes} {{ _bytes[_z] = 0; }} }}')
    r_lines.append('_rc')

    rtext = (
        'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n'
        '#[no_mangle]\n'
        'pub extern "C" fn automatch_entry(logical: *mut u8) -> u8 {\n'
        + '\n'.join('    ' + l for l in r_lines) + '\n}\n}\n'
    )
    spec = {
        'inputs': ['ptr'],
        'output': 'u8',
        'allocations': list(topo['allocations']),
        'pointer_map': list(topo['pointer_map']),
        'byte_constraints': [],
        'loop_bound': rel['loop_bound'],
    }
    return ctext, rtext, spec


# ---------------------------------------------------------------------------
# Family B: Bounded `argv` String-Array + State Record + Option Table + Init
# ---------------------------------------------------------------------------

def _parse_c_struct_raw_fields(c_fn: dict, croot: Path, struct_type: str, c_flags: list[str]) -> list[dict] | None:
    """Extract raw C struct fields (including char**, char*, char[N], enum, int*) from clang AST."""
    import subprocess
    from .process_env import native_environment
    from .verify import _source
    root = Path(croot).resolve()
    src = _source(root, c_fn)
    cmd = ['clang', '-I', str(root), '-I', str(src.parent),
           *c_fn.get('compile_flags', []), *(c_flags or []),
           '-Xclang', '-ast-dump=json', '-fsyntax-only', str(src)]
    try:
        proc = subprocess.run(cmd, env=native_environment(), capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.TimeoutExpired):
        return None
    if proc.returncode != 0:
        return None
    try:
        ast = json.loads(proc.stdout)
    except json.JSONDecodeError:
        return None
    want = struct_type.replace('struct ', '').strip()
    nodes = list(_walk(ast))
    # Map typedefs to struct names too
    tmap = {}
    for n in nodes:
        if n.get('kind') == 'TypedefDecl' and n.get('name'):
            qt = n.get('type', {}).get('qualType', '')
            if qt.startswith('struct '):
                tmap[n['name']] = qt.split()[1]
    want_rec = tmap.get(want, want)
    for n in nodes:
        if n.get('kind') == 'RecordDecl' and n.get('name') == want_rec and n.get('completeDefinition'):
            out = []
            for ch in n.get('inner', []):
                if ch.get('kind') == 'FieldDecl' and ch.get('name'):
                    t = ch.get('type', {})
                    out.append({
                        'name': ch['name'],
                        'type': _norm(t.get('qualType', '')),
                        'desugared': _norm(t.get('desugaredQualType', t.get('qualType', ''))),
                    })
            if out:
                return out
    return None


def _parse_rust_struct_raw_fields(rroot: Path, struct_name: str) -> list[dict] | None:
    """Extract raw Rust struct fields from crate source."""
    from .extract import _mask_trivia, _match_brace, split_top_level, _excluded_file
    root = Path(rroot).resolve()
    short = struct_name.split('::')[-1]
    pat = re.compile(r'\bstruct\s+' + re.escape(short) + r'\s*\{')
    for rs in sorted(root.rglob('*.rs')):
        if _excluded_file(rs, root):
            continue
        text = rs.read_text(errors='ignore')
        masked = _mask_trivia(text)
        m = pat.search(masked)
        if not m:
            continue
        op = m.end() - 1
        cl = _match_brace(text, op)
        body = text[op + 1:cl]
        fields = []
        for item in split_top_level(body, ','):
            item = item.strip()
            if not item:
                continue
            item = re.sub(r'(?:#\[[^\]]*\]\s*)+', '', item).strip()
            fm = re.fullmatch(r'(?:pub(?:\([^)]*\))?\s+)?([A-Za-z_]\w*)\s*:\s*(.+)', item, re.S)
            if not fm:
                return None
            fields.append({'name': fm.group(1), 'type': _norm(fm.group(2))})
        return fields
    return None


def _parse_rust_enum_variants(rroot: Path, enum_name: str) -> list[str] | None:
    from .extract import _mask_trivia, _match_brace, split_top_level, _excluded_file
    root = Path(rroot).resolve()
    short = enum_name.split('::')[-1]
    pat = re.compile(r'\benum\s+' + re.escape(short) + r'\s*\{')
    for rs in sorted(root.rglob('*.rs')):
        if _excluded_file(rs, root):
            continue
        text = rs.read_text(errors='ignore')
        masked = _mask_trivia(text)
        m = pat.search(masked)
        if not m:
            continue
        op = m.end() - 1
        cl = _match_brace(text, op)
        body = text[op + 1:cl]
        variants = []
        for item in split_top_level(body, ','):
            item = re.sub(r'(?:#\[[^\]]*\]\s*)+', '', item).strip()
            if not item:
                continue
            vm = re.match(r'([A-Za-z_]\w*)', item)
            if not vm:
                return None
            variants.append(vm.group(1))
        return variants
    return None


def _classify_state_fields(c_fields: list[dict], r_fields: list[dict]) -> list[dict] | None:
    """Bijectively match C and Rust state struct fields across general argv/parser field kinds."""
    if len(c_fields) != len(r_fields) or not c_fields:
        return None
    matched = []
    used_r = set()
    for cf in c_fields:
        ct = cf['type']; cd = cf['desugared']; cn = cf['name']
        # Pick best matching Rust field by name prefix / exact name
        best = None
        for idx, rf in enumerate(r_fields):
            if idx in used_r:
                continue
            rn = rf['name']; rt = _strip_lifetime(rf['type']).replace(' ', '')
            if rn == cn or rn.startswith(cn + '_') or cn.startswith(rn + '_'):
                best = (idx, rf, rt); break
        if best is None:
            return None
        idx, rf, rt = best
        used_r.add(idx)
        kind = None; extra = {}
        if re.fullmatch(r'char\s*\*\s*\*', ct) and rt == 'Vec<Vec<u8>>':
            kind = 'owned_argv'
        elif _is_any_char_ptr(ct) and rt in {'Option<Vec<u8>>', 'Option<String>'}:
            kind = 'opt_bytes'; extra['rust_form'] = rt
        elif _is_any_char_ptr(ct) and rt == 'Option<usize>':
            kind = 'opt_cursor'
        elif re.fullmatch(r'char\s*\[\s*(\d+)\s*\]', ct) and rt in {'String', 'Vec<u8>'}:
            kind = 'fixed_cstr'
            extra['c_buf_size'] = int(re.fullmatch(r'char\s*\[\s*(\d+)\s*\]', ct).group(1))
            extra['rust_form'] = rt
        elif ct in {'int', 'int32_t'} and rt in {'i32', 'usize', 'bool'}:
            kind = 'int_scalar'; extra['rust_type'] = rt
        elif ct in {'unsigned int', 'uint32_t', 'size_t'} and rt in {'u32', 'usize', 'u64'}:
            kind = 'uint_scalar'; extra['rust_type'] = rt
        else:
            return None
        matched.append({'c_field': cn, 'rust_field': rf['name'], 'kind': kind, 'c_type': ct, **extra})
    return matched


def _classify_option_fields(c_fields: list[dict], r_fields: list[dict], rroot: Path) -> list[dict] | None:
    """Bijectively match C and Rust long-option descriptor struct fields."""
    if len(c_fields) != len(r_fields) or not c_fields:
        return None
    matched = []
    used_r = set()
    for cf in c_fields:
        ct = cf['type']; cd = cf['desugared']; cn = cf['name']
        best = None
        for idx, rf in enumerate(r_fields):
            if idx in used_r:
                continue
            rn = rf['name']; rt = _norm(rf['type']).replace(' ', '')
            if rn == cn or cn in rn or rn in cn:
                best = (idx, rf, rt); break
        if best is None:
            return None
        idx, rf, rt = best
        used_r.add(idx)
        kind = None; extra = {}
        if _is_const_char_ptr(ct) and rt in {"&'staticstr", "Option<&'staticstr>"}:
            kind = 'opt_name'; extra['optional'] = rt.startswith('Option<')
        elif re.fullmatch(r'int\s*\*', ct) and rt == 'bool':
            kind = 'opt_flag_ptr'
        elif ct in {'int', 'int32_t'} and rt in {'i32', 'u32', 'usize'}:
            kind = 'opt_int'; extra['rust_type'] = rt
        elif (ct.startswith('enum ') or ct in {'int', 'int32_t'}) and re.fullmatch(r'[A-Z][A-Za-z0-9_]*', rt):
            variants = _parse_rust_enum_variants(rroot, rt)
            if not variants:
                return None
            kind = 'opt_enum'; extra['rust_enum'] = rt; extra['variants'] = variants; extra['c_is_enum'] = ct.startswith('enum ')
        else:
            return None
        matched.append({'c_field': cn, 'rust_field': rf['name'], 'kind': kind, 'c_type': ct, **extra})
    return matched


def _propose_argv_state(c: dict, r: dict, croot: Path, rroot: Path, c_flags: list[str], loop_bound: int) -> list[dict]:
    from .verify import _c_type, _scalar_type
    if _rust_has_generics(r, rroot):
        return []
    cparams = c.get('params', [])
    rparams = r.get('params', [])
    c_ret = _norm(c.get('return_type', '').split('(', 1)[0])
    r_ret = _strip_lifetime(r.get('return_type', '')).replace(' ', '')

    # ---- Subkind 1: In-place init `void init(struct S *s [, char **argv])` <-> `S::new([argv]) -> Self` ----
    if c_ret == 'void' and r_ret == 'Self' and r.get('scope_kinds') == ['impl'] and not r.get('receiver'):
        st_type_r = r.get('qualified_name', '').split('::')[0]
        if len(cparams) == 1 and len(rparams) == 0:
            sp = _c_struct_ptr_info(cparams[0])
            if sp and not sp['const']:
                cf = _parse_c_struct_raw_fields(c, croot, sp['type'], c_flags)
                rf = _parse_rust_struct_raw_fields(rroot, st_type_r)
                m = _classify_state_fields(cf, rf) if (cf and rf) else None
                if m and not any(f['kind'] == 'owned_argv' for f in m):
                    return [{
                        'kind': 'composite_contract',
                        'family': 'argv_state',
                        'subkind': 'init_ctor',
                        'c_state_type': sp['type'],
                        'c_state_arg': sp['name'],
                        'rust_state_type': st_type_r,
                        'rust_call': r['qualified_name'],
                        'has_argv_arg': False,
                        'state_fields': m,
                        'loop_bound': max(loop_bound, 16),
                    }]
        if len(cparams) == 2 and len(rparams) == 1:
            sp = _c_struct_ptr_info(cparams[0])
            av = _is_argv_param(cparams[1])
            if sp and not sp['const'] and av and _strip_lifetime(rparams[0]['type']).replace(' ', '') == 'Vec<Vec<u8>>':
                cf = _parse_c_struct_raw_fields(c, croot, sp['type'], c_flags)
                rf = _parse_rust_struct_raw_fields(rroot, st_type_r)
                m = _classify_state_fields(cf, rf) if (cf and rf) else None
                if m and any(f['kind'] == 'owned_argv' for f in m):
                    return [{
                        'kind': 'composite_contract',
                        'family': 'argv_state',
                        'subkind': 'init_ctor',
                        'c_state_type': sp['type'],
                        'c_state_arg': sp['name'],
                        'c_argv_arg': cparams[1]['name'],
                        'rust_state_type': st_type_r,
                        'rust_call': r['qualified_name'],
                        'has_argv_arg': True,
                        'state_fields': m,
                        'max_argc': 3,
                        'max_arg_len': 3,
                        'loop_bound': max(loop_bound, 16),
                    }]

    if r.get('receiver') or r.get('is_method'):
        return []

    # ---- Subkind 2: Pure `argv` transform `void f(char **v, int i, int j)` <-> `fn(&mut [Vec<u8>], usize, usize)` ----
    if c_ret == 'void' and r_ret == '()' and len(cparams) >= 2 and len(cparams) == len(rparams):
        av_c = [p for p in cparams if _is_argv_param(p) and _is_argv_param(p)['mutable']]
        av_r = [p for p in rparams if _strip_lifetime(p['type']).replace(' ', '') == '&mut[Vec<u8>]']
        if len(av_c) == 1 and len(av_r) == 1:
            rem_c = [p for p in cparams if p['name'] != av_c[0]['name']]
            rem_r = [p for p in rparams if p['name'] != av_r[0]['name']]
            if all(_is_int_like(p) in {'i32', 'u32', 'u64', 'i64'} for p in rem_c) and all(_norm(p['type']) in {'usize', 'i32', 'u32', 'u64'} for p in rem_r):
                return [{
                    'kind': 'composite_contract',
                    'family': 'argv_state',
                    'subkind': 'argv_only',
                    'c_argv_arg': av_c[0]['name'],
                    'rust_argv_arg': av_r[0]['name'],
                    'scalars': [{'c_arg': a['name'], 'rust_arg': b['name'], 'c_type': _is_int_like(a), 'rust_type': _norm(b['type'])} for a, b in zip(rem_c, rem_r)],
                    'max_argc': 3,
                    'max_arg_len': 3,
                    'loop_bound': max(loop_bound, 16),
                }]

    # ---- Subkind 4: Option-table helper (`opt_end` / `opt_to_str`) ----
    if len(cparams) == 2 and len(rparams) in (1, 2):
        sp0 = _c_struct_ptr_info(cparams[0])
        if sp0 and sp0['const']:
            # 4a: int opt_end(const struct Opt *opts, int i) <-> fn(&Opt) -> bool
            if len(rparams) == 1 and _is_int_like(cparams[1]) in {'i32', 'u32', 'u64'} and c_ret in {'int', 'int32_t'} and r_ret == 'bool':
                mr = re.fullmatch(r'&([A-Za-z_]\w*)', _strip_lifetime(rparams[0]['type']).replace(' ', ''))
                if mr:
                    cf = _parse_c_struct_raw_fields(c, croot, sp0['type'], c_flags)
                    rf = _parse_rust_struct_raw_fields(rroot, mr.group(1))
                    om = _classify_option_fields(cf, rf, rroot) if (cf and rf) else None
                    if om:
                        return [{
                            'kind': 'composite_contract',
                            'family': 'argv_state',
                            'subkind': 'opt_end',
                            'c_opt_type': sp0['type'],
                            'rust_opt_type': mr.group(1),
                            'opt_fields': om,
                            'loop_bound': max(loop_bound, 16),
                        }]
            # 4b: void from_long(const struct Opt *opts, char *out) <-> fn(&[Opt], &mut Vec<u8>)
            if len(rparams) == 2 and _is_mut_char_ptr(cparams[1]['type']) and c_ret == 'void' and r_ret == '()':
                mr0 = re.fullmatch(r'&\[([A-Za-z_]\w*)\]', _strip_lifetime(rparams[0]['type']).replace(' ', ''))
                rt1 = _strip_lifetime(rparams[1]['type']).replace(' ', '')
                if mr0 and rt1 == '&mutVec<u8>':
                    cf = _parse_c_struct_raw_fields(c, croot, sp0['type'], c_flags)
                    rf = _parse_rust_struct_raw_fields(rroot, mr0.group(1))
                    om = _classify_option_fields(cf, rf, rroot) if (cf and rf) else None
                    if om:
                        return [{
                            'kind': 'composite_contract',
                            'family': 'argv_state',
                            'subkind': 'opt_to_str',
                            'c_opt_type': sp0['type'],
                            'rust_opt_type': mr0.group(1),
                            'opt_fields': om,
                            'max_opts': 2,
                            'loop_bound': max(loop_bound, 16),
                        }]

    # ---- Subkind 3: General State + Argv (+ Aux strings + Opt table + Out index + Scalars) ----
    # Classify Rust parameters
    r_state = None; r_argv = None; r_aux = []; r_opts = None; r_out_idx = []; r_scalars = []
    for rp in rparams:
        rt = _strip_lifetime(rp['type']).replace(' ', '')
        m_st = re.fullmatch(r'&(mut)?([A-Z][A-Za-z0-9_]*)', rt)
        m_opt_sl = re.fullmatch(r'(?:Option<)?&\[([A-Z][A-Za-z0-9_]*)\]>?', rt)
        if rt in {'&[Vec<u8>]', '&mut[Vec<u8>]'}:
            if r_argv is not None:
                return []
            r_argv = {'name': rp['name'], 'mutable': rt.startswith('&mut')}
        elif rt in {'&str', '&[u8]'}:
            r_aux.append({'name': rp['name'], 'form': 'str_ref' if rt == '&str' else 'u8_slice'})
        elif m_opt_sl:
            if r_opts is not None:
                return []
            r_opts = {'name': rp['name'], 'type': m_opt_sl.group(1), 'optional': rt.startswith('Option<')}
        elif rt in {'Option<&muti32>', '&muti32'}:
            r_out_idx.append({'name': rp['name'], 'optional': rt.startswith('Option<')})
        elif m_st:
            if r_state is not None:
                return []
            r_state = {'name': rp['name'], 'type': m_st.group(2), 'mutable': bool(m_st.group(1))}
        elif rt in {'usize', 'i32', 'u32', 'i64', 'u64'}:
            r_scalars.append({'name': rp['name'], 'type': rt})
        else:
            return []

    if r_state is None and r_argv is None:
        return []

    # Classify C parameters
    c_state = None; c_argc = None; c_argv = None; c_aux = []; c_opts = None; c_out_idx = None; c_scalars = []
    for idx, cp in enumerate(cparams):
        av = _is_argv_param(cp)
        if av is not None:
            if c_argv is not None:
                return []
            c_argv = {'name': cp['name'], 'mutable': av['mutable']}
            # Preceding int param is argc if present
            if c_scalars and c_scalars[-1]['type'] == 'i32' and idx > 0 and cparams[idx - 1]['name'] == c_scalars[-1]['name']:
                c_argc = c_scalars.pop()
            continue
        if _is_const_char_ptr(cp['type']):
            c_aux.append({'name': cp['name']})
            continue
        if _c_int_ptr_elem(cp) == 'i32':
            if c_out_idx is not None:
                return []
            c_out_idx = {'name': cp['name']}
            continue
        sp = _c_struct_ptr_info(cp)
        if sp is not None:
            # Distinguish state struct vs option-table struct by matching against r_state / r_opts
            if r_state is not None and c_state is None and (not sp['const'] or not r_state['mutable']):
                cf = _parse_c_struct_raw_fields(c, croot, sp['type'], c_flags)
                rf = _parse_rust_struct_raw_fields(rroot, r_state['type'])
                sm = _classify_state_fields(cf, rf) if (cf and rf) else None
                if sm is not None:
                    c_state = {'name': sp['name'], 'type': sp['type'], 'const': sp['const'], 'fields': sm}
                    continue
            if r_opts is not None and c_opts is None and sp['const']:
                cf = _parse_c_struct_raw_fields(c, croot, sp['type'], c_flags)
                rf = _parse_rust_struct_raw_fields(rroot, r_opts['type'])
                om = _classify_option_fields(cf, rf, rroot) if (cf and rf) else None
                if om is not None:
                    c_opts = {'name': sp['name'], 'type': sp['type'], 'fields': om}
                    continue
            return []
        il = _is_int_like(cp)
        if il in {'i32', 'u32', 'u64', 'i64'}:
            c_scalars.append({'name': cp['name'], 'type': il})
            continue
        return []

    if (r_state is not None) != (c_state is not None):
        return []
    if (r_argv is not None) != (c_argv is not None):
        return []
    if (r_opts is not None) != (c_opts is not None):
        return []
    if len(r_aux) != len(c_aux) or len(r_scalars) != len(c_scalars):
        return []
    # Allow Rust to have optional extra `flag_out: Option<&mut i32>` when C option struct has `int *flag`
    has_flag_field = bool(c_opts and any(f['kind'] == 'opt_flag_ptr' for f in c_opts['fields']))
    r_longindex = None; r_flag_out = None
    if c_out_idx is not None:
        if len(r_out_idx) == 1:
            r_longindex = r_out_idx[0]
        elif len(r_out_idx) == 2 and has_flag_field:
            r_longindex = r_out_idx[0]; r_flag_out = r_out_idx[1]
        else:
            return []
    elif r_out_idx:
        return []

    # Check return type pairing
    ret_mode = None
    if c_ret == 'void' and r_ret == '()':
        ret_mode = 'void'
    elif c_ret in {'int', 'int32_t'} and r_ret == 'i32':
        ret_mode = 'i32'
    elif c_ret in {'int', 'int32_t'} and r_ret == 'bool':
        ret_mode = 'c_int_rust_bool'
    elif _is_any_char_ptr(c_ret) and r_ret in {'Option<Vec<u8>>', 'Option<String>'}:
        ret_mode = 'opt_bytes_return'
    else:
        return []

    # Determine whether argv comes from param or owned field inside state struct
    state_owns_argv = bool(c_state and any(f['kind'] == 'owned_argv' for f in c_state['fields']))
    if c_argv is None and not state_owns_argv:
        return []
    argv_unused = False
    if c_argv is None and state_owns_argv and not c.get('callees'):
        av_f = next(f for f in c_state['fields'] if f['kind'] == 'owned_argv')
        c_b = c.get('body') or ''
        r_b = r.get('body') or ''
        if av_f['c_field'] not in c_b and av_f['rust_field'] not in r_b:
            argv_unused = True

    rel = {
        'kind': 'composite_contract',
        'family': 'argv_state',
        'subkind': 'state_argv',
        'c_state': c_state,
        'rust_state': r_state,
        'c_argc': c_argc,
        'c_argv': c_argv,
        'rust_argv': r_argv,
        'state_owns_argv': state_owns_argv,
        'argv_unused': argv_unused,
        'aux_strings': [{'c_arg': a['name'], 'rust_arg': b['name'], 'rust_form': b['form']} for a, b in zip(c_aux, r_aux)],
        'c_opts': c_opts,
        'rust_opts': r_opts,
        'c_out_idx': c_out_idx,
        'rust_longindex': r_longindex,
        'rust_flag_out': r_flag_out,
        'scalars': [{'c_arg': a['name'], 'rust_arg': b['name'], 'c_type': a['type'], 'rust_type': b['type']} for a, b in zip(c_scalars, r_scalars)],
        'ret_mode': ret_mode,
        'rust_ret': r_ret,
        'max_argc': 3,
        'max_arg_len': 3,
        'max_aux_len': 3,
        'max_opts': 2,
        'loop_bound': max(loop_bound, 36),
    }
    return [rel]


_STATIC_OPT_NAMES = ["a", "b", "ab", "foo"]


def _topologies_argv_state(rel: dict) -> list[dict]:
    sub = rel['subkind']
    if sub == 'init_ctor':
        if not rel.get('has_argv_arg'):
            sz = 16
        else:
            sz = 1 + 3 * 4 + 24  # argc + 3*(len+3B) + state obs
        return [{'label': 'init', 'logical_bytes': sz,
                 'allocations': [{'bytes': sz, 'elements': sz, 'element': 'u8', 'mutable': True}],
                 'pointer_map': [{'kind': 'allocation', 'allocation': 0}], 'byte_constraints': []}]
    if sub == 'argv_only':
        # 1 (argc) + 3 * (1 + 3) = 13 + 2 scalars (2 bytes)
        sz = 16
        return [
            {
                'label': f'argc_{argc_v}',
                'fixed_argc': argc_v,
                'logical_bytes': sz,
                'allocations': [{'bytes': sz, 'elements': sz, 'element': 'u8', 'mutable': True}],
                'pointer_map': [{'kind': 'allocation', 'allocation': 0}],
                'byte_constraints': [],
            }
            for argc_v in (1, 2, 3)
        ]
    if sub == 'opt_end':
        sz = 8
        return [{'label': 'opt_1', 'logical_bytes': sz,
                 'allocations': [{'bytes': sz, 'elements': sz, 'element': 'u8', 'mutable': True}],
                 'pointer_map': [{'kind': 'allocation', 'allocation': 0}], 'byte_constraints': []}]
    if sub == 'opt_to_str':
        # 1 (n_opts 0..2) + 2*4 (opt descriptors) + 12 (out buf obs) = 21 -> 24
        sz = 24
        return [{'label': 'opts_2', 'logical_bytes': sz,
                 'allocations': [{'bytes': sz, 'elements': sz, 'element': 'u8', 'mutable': True}],
                 'pointer_map': [{'kind': 'allocation', 'allocation': 0}], 'byte_constraints': []}]
    # sub == 'state_argv': compute exact logical layout size
    # Layout:
    #   [0]: argc (0..max_argc)
    #   [1 .. 1 + max_argc*(1+max_arg_len)]: argv strings (len + bytes)
    #   state fields (scalars: 1B/4B, opt_bytes: 1+3=4B, opt_cursor: 1B, fixed_cstr: 1+15=16B)
    #   aux strings: each 1 + max_aux_len = 4B
    #   opts: 1 (n_opts 0..max_opts) + max_opts * 4B
    #   out_idx + flag_out: 8B
    #   opt_bytes_return obs: 4B if ret_mode == 'opt_bytes_return'
    max_argc = int(rel['max_argc']); max_al = int(rel['max_arg_len'])
    sz = 1 + max_argc * (1 + max_al)
    if rel['c_state']:
        for f in rel['c_state']['fields']:
            k = f['kind']
            if k == 'owned_argv':
                continue
            elif k in {'int_scalar', 'uint_scalar'}:
                sz += 4
            elif k == 'opt_bytes':
                sz += 1 + max_al
            elif k == 'opt_cursor':
                sz += 1
            elif k == 'fixed_cstr':
                sz += 1 + 15
    for _ in rel['aux_strings']:
        sz += 1 + int(rel['max_aux_len'])
    if rel['c_opts']:
        sz += 1 + int(rel['max_opts']) * 4
    if rel['c_out_idx']:
        sz += 8  # longindex (4B) + flag_out (4B)
    for _ in rel['scalars']:
        sz += 4
    if rel['ret_mode'] == 'opt_bytes_return':
        sz += 1 + max_al
    # Sweep concrete argc topologies; functions requiring active cursor or index start at argc >= 1
    topos = []
    c_body_hint = rel.get('_c_body_hint', '')
    has_cursor = bool(rel.get('c_state') and any(f['kind'] == 'opt_cursor' for f in rel['c_state']['fields']))
    needs_nonempty_argv = bool(rel.get('scalars')) or bool(rel.get('c_opts')) or has_cursor
    if rel.get('argv_unused') and not needs_nonempty_argv:
        argc_list = [0]
    else:
        argc_list = [1, 2, 3] if needs_nonempty_argv else [0, 1, 2, 3]
    for argc_v in argc_list:
        topos.append({
            'label': f'argc_{argc_v}',
            'fixed_argc': argc_v,
            'logical_bytes': sz,
            'allocations': [{'bytes': sz, 'elements': sz, 'element': 'u8', 'mutable': True}],
            'pointer_map': [{'kind': 'allocation', 'allocation': 0}],
            'byte_constraints': [],
        })
    return topos


def _emit_c_opt_name_table() -> str:
    cases = ' '.join(f'case {i}: return {json.dumps(s)};' for i, s in enumerate(_STATIC_OPT_NAMES[:-1]))
    return f'static const char *_am_opt_name(uint8_t k) {{ switch (k & 3u) {{ {cases} default: return {json.dumps(_STATIC_OPT_NAMES[-1])}; }} }}\n'


def _emit_rust_opt_name_table() -> str:
    arms = ', '.join(f'{i} => {json.dumps(s)}' for i, s in enumerate(_STATIC_OPT_NAMES[:-1]))
    return f'let _am_opt_name = |_k: u8| -> &\'static str {{ match _k & 3 {{ {arms}, _ => {json.dumps(_STATIC_OPT_NAMES[-1])} }} }};\n'


def _adapters_argv_state(c: dict, r: dict, cpath: Path, rpath: Path, rel: dict, topo: dict, crate_context: bool) -> tuple[str, str, dict]:
    sub = rel['subkind']
    sz = int(topo['logical_bytes'])

    # ---- Subkind 1: init_ctor ----
    if sub == 'init_ctor':
        c_st = rel['c_state_type']; r_st = rel['rust_state_type']
        has_av = bool(rel.get('has_argv_arg'))
        c_lines = [
            '#include <stdint.h>', '#include <stddef.h>', '#include <stdbool.h>',
            '#include ' + json.dumps(str(cpath)),
            'uint8_t automatch_entry(uint8_t *logical) {',
        ]
        r_lines = [
            f'let _bytes: &mut [u8] = unsafe {{ core::slice::from_raw_parts_mut(logical, {sz}) }};',
        ]
        if has_av:
            c_lines += [
                '    uint8_t _argc = (uint8_t)(logical[0] & 3u);',
                '    char _abuf[3][4];',
                '    char *_argv[4];',
                '    for (uint8_t _i = 0; _i < 3; _i++) {',
                '        uint8_t _al = (uint8_t)(logical[1 + _i * 4] & 3u);',
                '        for (uint8_t _j = 0; _j < 3; _j++) { uint8_t _b = logical[1 + _i * 4 + 1 + _j] & 0x7Fu; _abuf[_i][_j] = (char)(_b ? _b : 1); }',
                '        _abuf[_i][_al] = 0;',
                '        _argv[_i] = (_i < _argc) ? _abuf[_i] : (char *)0;',
                '    }',
                '    _argv[3] = (char *)0;',
                f'    {c_st} _s;',
                f'    {c["name"]}(&_s, _argv);',
            ]
            r_lines += [
                'let _argc = (_bytes[0] & 3) as usize;',
                'let mut _argv: Vec<Vec<u8>> = Vec::with_capacity(3);',
                'for _i in 0.._argc {',
                '    let _al = (_bytes[1 + _i * 4] & 3) as usize;',
                '    let mut _v = Vec::with_capacity(3);',
                '    for _j in 0.._al { let _b = _bytes[1 + _i * 4 + 1 + _j] & 0x7Fu8; _v.push(if _b == 0 { 1 } else { _b }); }',
                '    _argv.push(_v);',
                '}',
                f'let _s = {rel["rust_call"]}(_argv);',
            ]
            obs_off = 13
        else:
            c_lines += [
                f'    {c_st} _s;',
                f'    {c["name"]}(&_s);',
            ]
            r_lines += [f'let _s = {rel["rust_call"]}();']
            obs_off = 0
        c_lines.append(f'    for (size_t _z = {obs_off}; _z < {sz}; _z++) logical[_z] = 0;')
        r_lines.append(f'for _z in {obs_off}..{sz}usize {{ _bytes[_z] = 0; }}')
        off = obs_off
        for f in rel['state_fields']:
            k = f['kind']; cf = f['c_field']; rf = f['rust_field']
            if k == 'owned_argv':
                continue
            elif k in {'int_scalar', 'uint_scalar'}:
                if f.get('rust_type') == 'bool':
                    c_lines.append(f'    logical[{off}] = _s.{cf} ? 1 : 0;')
                    r_lines.append(f'_bytes[{off}] = if _s.{rf} {{ 1 }} else {{ 0 }};')
                    off += 1
                else:
                    c_lines.append(f'    {{ int32_t _v = (int32_t)_s.{cf}; __builtin_memcpy(logical + {off}, &_v, 4); }}')
                    r_lines.append(f'_bytes[{off}..{off+4}].copy_from_slice(&(_s.{rf} as i32).to_le_bytes());')
                    off += 4
            elif k in {'opt_bytes', 'opt_cursor'}:
                c_lines.append(f'    logical[{off}] = (_s.{cf} != 0) ? 1 : 0;')
                r_lines.append(f'_bytes[{off}] = if _s.{rf}.is_some() {{ 1 }} else {{ 0 }};')
                off += 1
            elif k == 'fixed_cstr':
                c_lines.append(f'    logical[{off}] = (_s.{cf}[0] == 0) ? 0 : (uint8_t)_s.{cf}[0];')
                r_lines.append(f'_bytes[{off}] = _s.{rf}.as_bytes().first().copied().unwrap_or(0);')
                off += 1
        c_lines += ['    return 0;', '}']
        r_lines += ['0u8']
        ctext = '\n'.join(c_lines) + '\n'
        rtext = (
            'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n'
            '#[no_mangle]\npub extern "C" fn automatch_entry(logical: *mut u8) -> u8 {\n'
            + '\n'.join('    ' + l for l in r_lines) + '\n}\n}\n'
        )
        return ctext, rtext, {'inputs': ['ptr'], 'output': 'u8', 'allocations': list(topo['allocations']), 'pointer_map': list(topo['pointer_map']), 'byte_constraints': [], 'loop_bound': rel['loop_bound']}

    # ---- Subkind 2: argv_only (e.g. reverse) ----
    if sub == 'argv_only':
        fixed_argc = int(topo.get('fixed_argc', 3))
        c_lines = [
            '#include <stdint.h>', '#include <stddef.h>', '#include <string.h>',
            '#include ' + json.dumps(str(cpath)),
            'uint8_t automatch_entry(uint8_t *logical) {',
            f'    const int _argc = {fixed_argc};',
            '    char _abuf[3][4]; char *_argv[4];',
        ]
        r_lines = [
            f'let _bytes: &mut [u8] = unsafe {{ core::slice::from_raw_parts_mut(logical, {sz}) }};',
            f'let _argc: usize = {fixed_argc};',
        ]
        r_arg_vars = []
        for ai in range(3):
            base = 1 + ai * 4
            if ai < fixed_argc:
                c_lines.append(f'    {{ uint8_t _al = (uint8_t)(logical[{base}] & 3u);')
                for j in range(3):
                    c_lines.append(f'      uint8_t _b{j} = logical[{base + 1 + j}] & 0x7Fu; _abuf[{ai}][{j}] = (char)(_b{j} ? _b{j} : 1);')
                c_lines.append(f'      _abuf[{ai}][_al] = 0; _argv[{ai}] = _abuf[{ai}]; }}')
                r_lines.append(f'let _av{ai}: Vec<u8> = {{ let _al = (_bytes[{base}] & 3) as usize;')
                for j in range(3):
                    r_lines.append(f'  let _b{j} = {{ let _b = _bytes[{base + 1 + j}] & 0x7Fu8; if _b == 0 {{ 1 }} else {{ _b }} }};')
                r_lines.append('  let mut _v = vec![_b0, _b1, _b2]; _v.truncate(_al); _v };')
                r_arg_vars.append(f'_av{ai}')
            else:
                c_lines.append(f'    _argv[{ai}] = (char *)0;')
        c_lines.append('    _argv[3] = (char *)0;')
        r_lines.append('let mut _argv: Vec<Vec<u8>> = vec![' + ', '.join(r_arg_vars) + '];')
        # Bound scalar indices cleanly to [0, argc-1] with s0 <= s1 when 2 index scalars exist
        c_amap = {rel['c_argv_arg']: '_argv'}
        r_amap = {rel['rust_argv_arg']: '&mut _argv'}
        for si, sc in enumerate(rel['scalars']):
            c_lines.append(f'    int _s{si} = (int)(logical[{13 + si}] % {fixed_argc}u);')
            r_lines.append(f'let mut _s{si}: usize = (_bytes[{13 + si}] as usize) % {fixed_argc};')
            c_amap[sc['c_arg']] = f'_s{si}'
            r_amap[sc['rust_arg']] = f'_s{si} as {sc["rust_type"]}'
        if len(rel['scalars']) == 2:
            c_lines.append('    if (_s0 > _s1) { int _t = _s0; _s0 = _s1; _s1 = _t; }')
            r_lines.append('if _s0 > _s1 { core::mem::swap(&mut _s0, &mut _s1); }')
        c_lines.append(f'    {c["name"]}(' + ', '.join(c_amap[p['name']] for p in c['params']) + ');')
        r_lines.append(f'{r["name"]}(' + ', '.join(r_amap[p['name']] for p in r['params']) + ');')
        for ai in range(3):
            base = 1 + ai * 4
            if ai < fixed_argc:
                c_lines.append(f'    __builtin_memset(logical + {base}, 0, 4); if (_argv[{ai}]) {{ size_t _l = strnlen(_argv[{ai}], 3); logical[{base}] = (uint8_t)_l; __builtin_memcpy(logical + {base + 1}, _argv[{ai}], _l); }}')
                r_lines.append(f'{{ _bytes[{base}..{base + 4}].fill(0); let _l = _argv[{ai}].len().min(3); _bytes[{base}] = _l as u8; _bytes[{base + 1}..{base + 1} + _l].copy_from_slice(&_argv[{ai}][.._l]); }}')
            else:
                c_lines.append(f'    __builtin_memset(logical + {base}, 0, 4);')
                r_lines.append(f'_bytes[{base}..{base + 4}].fill(0);')
        c_lines += ['    return 0;', '}']
        r_lines += ['0u8']
        ctext = '\n'.join(c_lines) + '\n'
        rtext = (
            'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n'
            '#[no_mangle]\npub extern "C" fn automatch_entry(logical: *mut u8) -> u8 {\n'
            + '\n'.join('    ' + l for l in r_lines) + '\n}\n}\n'
        )
        return ctext, rtext, {'inputs': ['ptr'], 'output': 'u8', 'allocations': list(topo['allocations']), 'pointer_map': list(topo['pointer_map']), 'byte_constraints': [], 'loop_bound': rel['loop_bound']}

    # ---- Subkind 4a: opt_end ----
    if sub == 'opt_end':
        c_ot = rel['c_opt_type']; r_ot = rel['rust_opt_type']; of = rel['opt_fields']
        c_inits = []; r_inits = []; off = 0
        for f in of:
            k = f['kind']; cf = f['c_field']; rf = f['rust_field']
            if k == 'opt_name':
                if f['optional']:
                    c_inits.append(f'    _o.{cf} = (logical[{off}] & 4u) ? _am_opt_name(logical[{off}] & 3u) : (const char *)0;')
                    r_inits.append(f'{rf}: if (_bytes[{off}] & 4) != 0 {{ Some(_am_opt_name(_bytes[{off}] & 3)) }} else {{ None }}')
                else:
                    c_inits.append(f'    _o.{cf} = _am_opt_name(logical[{off}] & 3u);')
                    r_inits.append(f'{rf}: _am_opt_name(_bytes[{off}] & 3)')
                off += 1
            elif k == 'opt_int':
                c_inits.append(f'    _o.{cf} = (int)(logical[{off}] & 0x7Fu);')
                r_inits.append(f'{rf}: (_bytes[{off}] & 0x7F) as {f["rust_type"]}')
                off += 1
            elif k == 'opt_enum':
                nv = len(f['variants']); ren = f['rust_enum']
                c_inits.append(f'    _o.{cf} = ({f["c_type"]})(logical[{off}] % {nv}u);')
                arms = ', '.join(f'{vi} => {ren}::{vn}' for vi, vn in enumerate(f['variants'][:-1]))
                arms += f', _ => {ren}::{f["variants"][-1]}'
                r_inits.append(f'{rf}: match (_bytes[{off}] as usize) % {nv} {{ {arms} }}')
                off += 1
            elif k == 'opt_flag_ptr':
                c_inits.append(f'    _o.{cf} = (logical[{off}] & 1u) ? &_flag_v : (int *)0;')
                r_inits.append(f'{rf}: (_bytes[{off}] & 1) != 0')
                off += 1
        ctext = (
            '#include <stdint.h>\n#include <stddef.h>\n#include ' + json.dumps(str(cpath)) + '\n'
            + _emit_c_opt_name_table()
            + 'uint8_t automatch_entry(uint8_t *logical) {\n'
            + '    int _flag_v = 0; (void)_flag_v;\n'
            + f'    {c_ot} _o;\n' + '\n'.join(c_inits) + '\n'
            + f'    return {c["name"]}(&_o, 0) ? 1 : 0;\n'
            + '}\n'
        )
        rtext = (
            'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n'
            + '#[no_mangle]\npub extern "C" fn automatch_entry(logical: *mut u8) -> u8 {\n'
            + '    ' + _emit_rust_opt_name_table()
            + f'    let _bytes: &[u8] = unsafe {{ core::slice::from_raw_parts(logical, {sz}) }};\n'
            + f'    let _o = {r_ot} {{ ' + ', '.join(r_inits) + ' };\n'
            + f'    if {r["name"]}(&_o) {{ 1u8 }} else {{ 0u8 }}\n'
            + '}\n}\n'
        )
        return ctext, rtext, {'inputs': ['ptr'], 'output': 'u8', 'allocations': list(topo['allocations']), 'pointer_map': list(topo['pointer_map']), 'byte_constraints': [], 'loop_bound': rel['loop_bound']}

    # ---- Subkind 4b: opt_to_str ----
    if sub == 'opt_to_str':
        c_ot = rel['c_opt_type']; r_ot = rel['rust_opt_type']; of = rel['opt_fields']; mo = int(rel['max_opts'])
        c_lines = [
            '#include <stdint.h>', '#include <stddef.h>',
            '#include ' + json.dumps(str(cpath)),
            _emit_c_opt_name_table().rstrip(),
            'uint8_t automatch_entry(uint8_t *logical) {',
            f'    uint8_t _n = (uint8_t)(logical[0] % {mo + 1}u);',
            f'    {c_ot} _opts[{mo + 1}];',
            '    __builtin_memset(_opts, 0, sizeof(_opts));',
            '    int _flag_v = 0; (void)_flag_v;',
        ]
        r_lines = [
            f'let _bytes: &mut [u8] = unsafe {{ core::slice::from_raw_parts_mut(logical, {sz}) }};',
            f'let _n: usize = (_bytes[0] as usize) % {mo + 1};',
        ]
        r_opt_exprs = []
        for oi in range(mo):
            base = 1 + oi * 4
            c_lines.append(f'    if ({oi} < _n) {{')
            r_inits = []
            fo = base
            for f in of:
                k = f['kind']; cf = f['c_field']; rf = f['rust_field']
                if k == 'opt_name':
                    if f['optional']:
                        c_lines.append(f'        _opts[{oi}].{cf} = _am_opt_name(logical[{fo}] & 3u);')
                        r_inits.append(f'{rf}: Some(_am_opt_name(_bytes[{fo}] & 3))')
                    else:
                        c_lines.append(f'        _opts[{oi}].{cf} = _am_opt_name(logical[{fo}] & 3u);')
                        r_inits.append(f'{rf}: _am_opt_name(_bytes[{fo}] & 3)')
                    fo += 1
                elif k == 'opt_int':
                    c_lines.append(f'        _opts[{oi}].{cf} = (int)(logical[{fo}] & 0x7Fu);')
                    r_inits.append(f'{rf}: (_bytes[{fo}] & 0x7F) as {f["rust_type"]}')
                    fo += 1
                elif k == 'opt_enum':
                    nv = len(f['variants']); ren = f['rust_enum']
                    c_lines.append(f'        _opts[{oi}].{cf} = ({f["c_type"]})(logical[{fo}] % {nv}u);')
                    arms = ', '.join(f'{vi} => {ren}::{vn}' for vi, vn in enumerate(f['variants'][:-1]))
                    arms += f', _ => {ren}::{f["variants"][-1]}'
                    r_inits.append(f'{rf}: match (_bytes[{fo}] as usize) % {nv} {{ {arms} }}')
                    fo += 1
                elif k == 'opt_flag_ptr':
                    c_lines.append(f'        _opts[{oi}].{cf} = (logical[{fo}] & 1u) ? &_flag_v : (int *)0;')
                    r_inits.append(f'{rf}: (_bytes[{fo}] & 1) != 0')
                    fo += 1
            c_lines.append('    }')
            r_opt_exprs.append(f'{r_ot} {{ ' + ', '.join(r_inits) + ' }')
        r_lines.append(f'let _opts_arr: [{r_ot}; {mo}] = [' + ', '.join(r_opt_exprs) + '];')
        r_lines.append(f'let _opts: &[{r_ot}] = &_opts_arr[.._n];')
        out_off = 1 + mo * 4
        out_cap = sz - out_off - 1
        c_lines += [
            f'    char _out[{out_cap + 1}];',
            f'    __builtin_memset(_out, 0, sizeof(_out));',
            f'    {c["name"]}(_opts, _out);',
            f'    uint8_t _ol = 0; while (_ol < {out_cap} && _out[_ol]) {{ logical[{out_off} + 1 + _ol] = (uint8_t)_out[_ol]; _ol++; }}',
            f'    logical[{out_off}] = _ol; for (uint8_t _k = _ol; _k < {out_cap}; _k++) logical[{out_off} + 1 + _k] = 0;',
            '    return 0;', '}',
        ]
        r_lines += [
            'let mut _out: Vec<u8> = Vec::with_capacity(16);',
            f'{r["name"]}(_opts, &mut _out);',
            f'let _ol = _out.len().min({out_cap}); _bytes[{out_off}] = _ol as u8;',
            f'for _k in 0..{out_cap}usize {{ _bytes[{out_off} + 1 + _k] = if _k < _ol {{ _out[_k] }} else {{ 0 }}; }}',
            '0u8',
        ]
        ctext = '\n'.join(c_lines) + '\n'
        rtext = (
            'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n'
            + '#[no_mangle]\npub extern "C" fn automatch_entry(logical: *mut u8) -> u8 {\n'
            + '    ' + _emit_rust_opt_name_table()
            + '\n'.join('    ' + l for l in r_lines) + '\n}\n}\n'
        )
        return ctext, rtext, {'inputs': ['ptr'], 'output': 'u8', 'allocations': list(topo['allocations']), 'pointer_map': list(topo['pointer_map']), 'byte_constraints': [], 'loop_bound': rel['loop_bound']}

    # ---- Subkind 3: General state_argv ----
    max_argc = int(rel['max_argc']); max_al = int(rel['max_arg_len']); max_aux = int(rel['max_aux_len'])
    fixed_argc = int(topo['fixed_argc'])
    ret_mode = rel['ret_mode']
    out_ty = 'i32' if ret_mode == 'i32' else 'u8'
    c_ret_ty = 'int32_t' if out_ty == 'i32' else 'uint8_t'
    has_str_field = bool(rel['c_state'] and any(f['kind'] == 'fixed_cstr' and f.get('rust_form') == 'String' for f in rel['c_state']['fields']))

    c_lines = [
        '#include <stdint.h>', '#include <stddef.h>', '#include <stdbool.h>', '#include <string.h>',
        '#include ' + json.dumps(str(cpath)),
    ]
    if rel['c_opts']:
        c_lines.append(_emit_c_opt_name_table().rstrip())
    c_lines += [
        f'{c_ret_ty} automatch_entry(uint8_t *logical) {{',
        f'    const int _argc = {fixed_argc};',
        f'    char _abuf[{max_argc}][{max_al + 1}];',
        f'    char *_argv[{max_argc + 1}];',
    ]
    r_lines = [
        f'let _bytes: &mut [u8] = unsafe {{ core::slice::from_raw_parts_mut(logical, {sz}) }};',
        f'let _argc: usize = {fixed_argc};',
    ]
    # Populate argv[0..fixed_argc] without Vec::push / grow_one
    r_arg_vars = []
    for ai in range(max_argc):
        base = 1 + ai * (1 + max_al)
        if ai < fixed_argc:
            c_lines.append(f'    {{ uint8_t _al = (uint8_t)(logical[{base}] % {max_al + 1}u);')
            for j in range(max_al):
                c_lines.append(f'      uint8_t _b{j} = logical[{base + 1 + j}] & 0x7Fu; _abuf[{ai}][{j}] = (char)(_b{j} ? _b{j} : 1);')
            c_lines.append(f'      _abuf[{ai}][_al] = 0; _argv[{ai}] = _abuf[{ai}]; }}')
            r_lines.append(f'let _av{ai}: Vec<u8> = {{ let _al = (_bytes[{base}] as usize) % {max_al + 1};')
            for j in range(max_al):
                r_lines.append(f'  let _b{j} = {{ let _b = _bytes[{base + 1 + j}] & 0x7Fu8; if _b == 0 {{ 1 }} else {{ _b }} }};')
            b_elems = ', '.join(f'_b{j}' for j in range(max_al))
            r_lines.append(f'  let mut _v = vec![{b_elems}]; _v.truncate(_al); _v }};')
            r_arg_vars.append(f'_av{ai}')
        else:
            c_lines.append(f'    _argv[{ai}] = (char *)0;')
    r_lines.append(f'let mut _argv: Vec<Vec<u8>> = ' + ('Vec::new();' if not r_arg_vars else ('vec![' + ', '.join(r_arg_vars) + '];')))
    c_lines.append(f'    _argv[{max_argc}] = (char *)0;')
    off = 1 + max_argc * (1 + max_al)

    # State struct init
    state_field_offs = {}
    cursor_field = None; optind_field = None
    c_st = rel['c_state']; r_st = rel['rust_state']
    if c_st:
        c_lines.append(f'    {c_st["type"]} _st; __builtin_memset(&_st, 0, sizeof(_st));')
        # Identify optind field name if any
        for f in c_st['fields']:
            if f['kind'] in {'int_scalar', 'uint_scalar'} and 'ind' in f['c_field'].lower():
                optind_field = f
                break
        # Pre-compute offsets
        for f in c_st['fields']:
            k = f['kind']
            if k == 'owned_argv':
                continue
            state_field_offs[f['c_field']] = off
            if k in {'int_scalar', 'uint_scalar'}:
                off += 4
            elif k == 'opt_bytes':
                off += 1 + max_al
            elif k == 'opt_cursor':
                cursor_field = f; off += 1
            elif k == 'fixed_cstr':
                off += 1 + 15
        # Initialize state fields (index fields first so cursor can reference optind!)
        r_f_inits = []
        # Check if function requires active cursor (e.g., match_short / match_long reads *ps->nextchar directly without NULL check)
        c_body_txt = c.get('body', '')
        requires_nonnull_cursor = bool(
            cursor_field and not re.search(rf'\b{re.escape(cursor_field["c_field"])}\s*(?:==|!=)\s*(?:NULL|0)\b', c_body_txt)
            and re.search(rf'->\s*{re.escape(cursor_field["c_field"])}\b', c_body_txt)
        )
        # Check if C permute/scalar index requires 1 <= optind <= argc
        has_index_scalar = bool(rel['scalars'] and optind_field)
        for f in c_st['fields']:
            k = f['kind']; cf = f['c_field']; rf = f['rust_field']
            if k == 'owned_argv':
                c_lines.append(f'    _st.{cf} = _argv;')
                r_f_inits.append(f'{rf}: _argv')
                continue
            foff = state_field_offs[cf]
            if k in {'int_scalar', 'uint_scalar'}:
                if f is optind_field:
                    if requires_nonnull_cursor and fixed_argc >= 1:
                        c_lines.append(f'    _st.{cf} = (int)(1u + (uint8_t)(logical[{foff}] % {fixed_argc}u));')
                        r_f_inits.append(f'{rf}: 1 + ((_bytes[{foff}] % {fixed_argc}u8) as usize)')
                    elif has_index_scalar and fixed_argc >= 1:
                        c_lines.append(f'    _st.{cf} = (int)(1u + (uint8_t)(logical[{foff}] % {fixed_argc}u));')
                        r_f_inits.append(f'{rf}: 1 + ((_bytes[{foff}] % {fixed_argc}u8) as usize)')
                    else:
                        c_lines.append(f'    _st.{cf} = (int)(uint8_t)(logical[{foff}] % {fixed_argc + 1}u);')
                        r_f_inits.append(f'{rf}: ((_bytes[{foff}] % {fixed_argc + 1}u8) as usize) as {f["rust_type"]}')
                elif f.get('rust_type') == 'bool':
                    c_lines.append(f'    _st.{cf} = (logical[{foff}] & 1u) ? 1 : 0;')
                    r_f_inits.append(f'{rf}: (_bytes[{foff}] & 1) != 0')
                elif 'subopt' in cf.lower():
                    if optind_field and fixed_argc >= 1:
                        o_cf = optind_field['c_field']
                        o_off = state_field_offs[o_cf]
                        o_expr_r = (
                            f'1 + ((_bytes[{o_off}] % {fixed_argc}u8) as usize)'
                            if (requires_nonnull_cursor or has_index_scalar)
                            else f'((_bytes[{o_off}] % {fixed_argc + 1}u8) as usize)'
                        )
                        c_lines.append(
                            f'    if (_st.{o_cf} >= 0 && _st.{o_cf} < _argc) {{ size_t _sl = strnlen(_argv[_st.{o_cf}], {max_al}); _st.{cf} = (_sl >= 2) ? (int)(logical[{foff}] % (uint8_t)(_sl - 1)) : 0; }} else {{ _st.{cf} = 0; }}'
                        )
                        r_lines.append(
                            f'let _init_{cf}: {f["rust_type"]} = {{ let _oi = {o_expr_r}; if _oi < _argc {{ let _sl = _argv[_oi].len(); if _sl >= 2 {{ ((_bytes[{foff}] % ((_sl - 1) as u8)) as {f["rust_type"]}) }} else {{ 0 as {f["rust_type"]} }} }} else {{ 0 as {f["rust_type"]} }} }};'
                        )
                        r_f_inits.append(f'{rf}: _init_{cf}')
                    else:
                        c_lines.append(f'    _st.{cf} = 0;')
                        r_f_inits.append(f'{rf}: 0 as {f["rust_type"]}')
                else:
                    c_lines.append(f'    _st.{cf} = (int)(int8_t)logical[{foff}];')
                    r_f_inits.append(f'{rf}: (logical_i8(_bytes[{foff}])) as {f["rust_type"]}')
            elif k == 'opt_bytes':
                c_lines.append(f'    char _optb_{cf}[{max_al + 1}];')
                c_lines.append(f'    {{ uint8_t _tl = (uint8_t)(logical[{foff}] % {max_al + 1}u);')
                for j in range(max_al):
                    c_lines.append(f'      uint8_t _ob{j} = logical[{foff + 1 + j}] & 0x7Fu; _optb_{cf}[{j}] = (char)(_ob{j} ? _ob{j} : 1);')
                c_lines.append(f'      _optb_{cf}[_tl] = 0; _st.{cf} = (_tl == 0) ? (char *)0 : _optb_{cf}; }}')
                if f['rust_form'] == 'Option<String>':
                    r_f_inits.append(f'{rf}: {{ let _tl = (_bytes[{foff}] as usize) % {max_al + 1}; if _tl == 0 {{ None }} else {{ let mut _s = String::with_capacity({max_al}); for _j in 0.._tl {{ let _b = _bytes[{foff}+1+_j] & 0x7Fu8; _s.push((if _b == 0 {{ 1 }} else {{ _b }}) as char); }} Some(_s) }} }}')
                else:
                    b_inits = '; '.join(f'let _b{j} = {{ let _b = _bytes[{foff}+1+{j}] & 0x7Fu8; if _b == 0 {{ 1 }} else {{ _b }} }}' for j in range(max_al))
                    b_elems = ', '.join(f'_b{j}' for j in range(max_al))
                    r_f_inits.append(f'{rf}: {{ let _tl = (_bytes[{foff}] as usize) % {max_al + 1}; if _tl == 0 {{ None }} else {{ {b_inits}; let mut _v = vec![{b_elems}]; _v.truncate(_tl); Some(_v) }} }}')
            elif k == 'opt_cursor':
                # Interior pointer into argv[optind - 1]
                o_cf = optind_field['c_field'] if optind_field else 'optind'
                if requires_nonnull_cursor and fixed_argc >= 1:
                    c_lines.append(f'    if (_st.{o_cf} >= 1 && _st.{o_cf} <= _argc) {{')
                    c_lines.append(f'        const char *_cur_s = _argv[_st.{o_cf} - 1];')
                    c_lines.append(f'        size_t _clen = 0; while (_cur_s[_clen]) _clen++;')
                    c_lines.append(f'        if (_clen == 0) {{ _abuf[_st.{o_cf} - 1][0] = \'a\'; _abuf[_st.{o_cf} - 1][1] = 0; _clen = 1; }}')
                    c_lines.append(f'        size_t _cpos = (size_t)(uint8_t)(logical[{foff}] % (uint8_t)_clen);')
                    c_lines.append(f'        _st.{cf} = _cur_s + _cpos;')
                    c_lines.append('    } else { _st.' + cf + ' = (const char *)0; }')
                    r_lines.append(f'{{ let _oi = 1 + ((_bytes[{state_field_offs[o_cf]}] % {fixed_argc}u8) as usize); if _argv[_oi - 1].is_empty() {{ _argv[_oi - 1] = vec![b\'a\']; }} }}')
                    r_f_inits.append(f'{rf}: {{ let _oi = 1 + ((_bytes[{state_field_offs[o_cf]}] % {fixed_argc}u8) as usize); let _cl = _argv[_oi - 1].len() as u8; Some((_bytes[{foff}] % _cl) as usize) }}')
                else:
                    c_lines.append(f'    if ((logical[{foff}] & 4u) && _st.{o_cf} >= 1 && _st.{o_cf} <= _argc) {{')
                    c_lines.append(f'        const char *_cur_s = _argv[_st.{o_cf} - 1];')
                    c_lines.append(f'        size_t _clen = 0; while (_cur_s[_clen]) _clen++;')
                    c_lines.append(f'        size_t _cpos = _clen ? (size_t)(uint8_t)((logical[{foff}] & 3u) % (uint8_t)_clen) : 0;')
                    c_lines.append(f'        _st.{cf} = _clen ? (_cur_s + _cpos) : (const char *)0;')
                    c_lines.append('    } else { _st.' + cf + ' = (const char *)0; }')
                    r_f_inits.append(f'{rf}: {{ let _oi = (_bytes[{state_field_offs[o_cf]}] % {fixed_argc + 1}u8) as usize; if (_bytes[{foff}] & 4) != 0 && _oi >= 1 && _oi <= _argc && !_argv[_oi - 1].is_empty() {{ Some(((_bytes[{foff}] & 3u8) % (_argv[_oi - 1].len() as u8)) as usize) }} else {{ None }} }}')
            elif k == 'fixed_cstr':
                c_lines.append(f'    _st.{cf}[0] = 0;')
                r_f_inits.append(f'{rf}: String::new()' if f['rust_form'] == 'String' else f'{rf}: Vec::new()')
        r_lines.append('let logical_i8 = |b: u8| -> i32 { (b as i8) as i32 };')
        r_lines.append(f'let mut _st = {r_st["type"]} {{ ' + ', '.join(r_f_inits) + ' };')

    # Aux strings
    c_amap = {}
    r_amap = {}
    if c_st:
        c_amap[c_st['name']] = '&_st'
        r_amap[r_st['name']] = ('&mut _st' if r_st['mutable'] else '&_st')
    if rel['c_argc']:
        c_amap[rel['c_argc']['name']] = '_argc'
    if rel['c_argv']:
        c_amap[rel['c_argv']['name']] = '_argv'
        r_amap[rel['rust_argv']['name']] = ('&mut _argv' if rel['rust_argv']['mutable'] else '&_argv')

    for ai, ax in enumerate(rel['aux_strings']):
        c_lines.append(f'    char _aux{ai}[{max_aux + 1}];')
        c_lines.append(f'    {{ uint8_t _al = (uint8_t)(logical[{off}] % {max_aux + 1}u);')
        for j in range(max_aux):
            c_lines.append(f'      uint8_t _ab{j} = logical[{off + 1 + j}] & 0x7Fu; _aux{ai}[{j}] = (char)(_ab{j} ? _ab{j} : 1);')
        c_lines.append(f'      _aux{ai}[_al] = 0; }}')
        c_amap[ax['c_arg']] = f'_aux{ai}'
        r_lines.append(f'let _aux_len{ai} = (_bytes[{off}] as usize) % {max_aux + 1};')
        r_lines.append(f'let mut _aux_arr{ai}: [u8; {max_aux}] = [0; {max_aux}];')
        for j in range(max_aux):
            r_lines.append(f'{{ let _b = _bytes[{off + 1 + j}] & 0x7Fu8; _aux_arr{ai}[{j}] = if _b == 0 {{ 1 }} else {{ _b }}; }}')
        if ax['rust_form'] == 'str_ref':
            r_lines.append(f'let _aux_s{ai}: &str = unsafe {{ core::str::from_utf8_unchecked(&_aux_arr{ai}[.._aux_len{ai}]) }};')
            r_amap[ax['rust_arg']] = f'_aux_s{ai}'
        else:
            r_amap[ax['rust_arg']] = f'&_aux_arr{ai}[.._aux_len{ai}]'
        off += 1 + max_aux

    # Option table
    if rel['c_opts']:
        mo = int(rel['max_opts'])
        c_ot = rel['c_opts']['type']; r_ot = rel['rust_opts']['type']; of = rel['c_opts']['fields']
        c_lines += [
            f'    uint8_t _nopts = (uint8_t)(logical[{off}] % {mo + 1}u);',
            f'    {c_ot} _opts[{mo + 1}]; __builtin_memset(_opts, 0, sizeof(_opts));',
            '    int _flag_out = 0; (void)_flag_out;',
        ]
        r_lines += [
            f'let _nopts: usize = (_bytes[{off}] as usize) % {mo + 1};',
            'let mut _flag_out: i32 = 0;',
        ]
        off += 1
        r_opt_exprs = []
        for oi in range(mo):
            c_lines.append(f'    if ({oi} < _nopts) {{')
            r_inits = []; fo = off
            for f in of:
                k = f['kind']; cf = f['c_field']; rf = f['rust_field']
                if k == 'opt_name':
                    c_lines.append(f'        _opts[{oi}].{cf} = _am_opt_name(logical[{fo}] & 3u);')
                    r_inits.append(f'{rf}: Some(_am_opt_name(_bytes[{fo}] & 3))' if f['optional'] else f'{rf}: _am_opt_name(_bytes[{fo}] & 3)')
                    fo += 1
                elif k == 'opt_int':
                    c_lines.append(f'        _opts[{oi}].{cf} = (int)(logical[{fo}] & 0x7Fu);')
                    r_inits.append(f'{rf}: (_bytes[{fo}] & 0x7F) as {f["rust_type"]}')
                    fo += 1
                elif k == 'opt_enum':
                    nv = len(f['variants']); ren = f['rust_enum']
                    c_lines.append(f'        _opts[{oi}].{cf} = ({f["c_type"]})(logical[{fo}] % {nv}u);')
                    arms = ', '.join(f'{vi} => {ren}::{vn}' for vi, vn in enumerate(f['variants'][:-1])) + f', _ => {ren}::{f["variants"][-1]}'
                    r_inits.append(f'{rf}: match (_bytes[{fo}] as usize) % {nv} {{ {arms} }}')
                    fo += 1
                elif k == 'opt_flag_ptr':
                    c_lines.append(f'        _opts[{oi}].{cf} = (logical[{fo}] & 1u) ? &_flag_out : (int *)0;')
                    r_inits.append(f'{rf}: (_bytes[{fo}] & 1) != 0')
                    fo += 1
            c_lines.append('    }')
            r_opt_exprs.append(f'{r_ot} {{ ' + ', '.join(r_inits) + ' }')
            off += 4
        r_lines.append(f'let _opts_arr: [{r_ot}; {mo}] = [' + ', '.join(r_opt_exprs) + '];')
        r_lines.append(f'let _opts: &[{r_ot}] = &_opts_arr[.._nopts];')
        c_amap[rel['c_opts']['name']] = '_opts'
        r_amap[rel['rust_opts']['name']] = 'Some(_opts)' if rel['rust_opts']['optional'] else '_opts'

    out_idx_off = None
    if rel['c_out_idx']:
        out_idx_off = off
        c_lines.append('    int _longidx = -1;')
        c_amap[rel['c_out_idx']['name']] = '&_longidx'
        r_lines.append('let mut _longidx: i32 = -1;')
        r_amap[rel['rust_longindex']['name']] = 'Some(&mut _longidx)' if rel['rust_longindex']['optional'] else '&mut _longidx'
        if rel['rust_flag_out']:
            r_amap[rel['rust_flag_out']['name']] = 'Some(&mut _flag_out)' if rel['rust_flag_out']['optional'] else '&mut _flag_out'
        off += 8

    for si, sc in enumerate(rel['scalars']):
        # Bound index scalars cleanly to valid [0, optind-1] when optind_field exists (e.g. optparse_permute)
        if optind_field and fixed_argc >= 1:
            o_cf = optind_field['c_field']
            c_lines.append(f'    int _sc{si} = (int)(uint8_t)(logical[{off}] % (uint8_t)_st.{o_cf});')
            r_lines.append(f'let _sc{si} = ((_bytes[{off}] % (_st.{optind_field["rust_field"]} as u8)) as usize) as {sc["rust_type"]};')
        else:
            c_lines.append(f'    int _sc{si} = (int)(uint8_t)(logical[{off}] % {max(1, fixed_argc)}u);')
            r_lines.append(f'let _sc{si} = ((_bytes[{off}] % {max(1, fixed_argc)}u8) as usize) as {sc["rust_type"]};')
        c_amap[sc['c_arg']] = f'_sc{si}'
        r_amap[sc['rust_arg']] = f'_sc{si}'
        off += 4

    ret_obs_off = off if ret_mode == 'opt_bytes_return' else None

    # Emit calls
    c_call = f'{c["name"]}(' + ', '.join(c_amap[p['name']] for p in c['params']) + ')'
    r_call = f'{r["name"]}(' + ', '.join(r_amap[p['name']] for p in r['params']) + ')'
    if ret_mode == 'void':
        c_lines.append(f'    {c_call}; uint8_t _ans = 0;')
        r_lines.append(f'{r_call}; let _ans: u8 = 0u8;')
    elif ret_mode == 'i32':
        c_lines.append(f'    int32_t _ans = (int32_t){c_call};')
        r_lines.append(f'let _ans: i32 = {r_call};')
    elif ret_mode == 'c_int_rust_bool':
        c_lines.append(f'    uint8_t _ans = ({c_call}) ? 1u : 0u;')
        r_lines.append(f'let _ans: u8 = if {r_call} {{ 1u8 }} else {{ 0u8 }};')
    elif ret_mode == 'opt_bytes_return':
        c_lines += [
            f'    const char *_retp = {c_call};',
            f'    uint8_t _ans = (_retp != 0) ? 1u : 0u;',
            f'    __builtin_memset(logical + {ret_obs_off}, 0, {1 + max_al});',
            f'    if (_retp) {{ size_t _rl = strnlen(_retp, {max_al}); logical[{ret_obs_off}] = (uint8_t)_rl; __builtin_memcpy(logical + {ret_obs_off + 1}, _retp, _rl); }}',
        ]
        as_b = '_v.as_bytes()' if rel['rust_ret'] == 'Option<String>' else '_v.as_slice()'
        r_lines += [
            f'_bytes[{ret_obs_off}..{ret_obs_off + 1 + max_al}].fill(0);',
            f'let _ans: u8 = match {r_call} {{',
            f'    None => 0u8,',
            f'    Some(_v) => {{ let _vb = {as_b}; let _rl = _vb.len().min({max_al}); _bytes[{ret_obs_off}] = _rl as u8; _bytes[{ret_obs_off + 1}..{ret_obs_off + 1} + _rl].copy_from_slice(&_vb[.._rl]); 1u8 }},',
            '};',
        ]

    # Serialize final mutable argv (if mutable param or owned by mutable state)
    if (rel['c_argv'] and rel['c_argv']['mutable']) or (rel['state_owns_argv'] and r_st and r_st['mutable']):
        r_av_expr = '_st.' + next(f['rust_field'] for f in c_st['fields'] if f['kind'] == 'owned_argv') if rel['state_owns_argv'] else '_argv'
        c_av_expr = '_st.' + next(f['c_field'] for f in c_st['fields'] if f['kind'] == 'owned_argv') if rel['state_owns_argv'] else '_argv'
        for ai in range(max_argc):
            base = 1 + ai * (1 + max_al)
            if ai < fixed_argc:
                c_lines.append(f'    __builtin_memset(logical + {base}, 0, {1 + max_al}); if ({c_av_expr}[{ai}]) {{ size_t _l = strnlen({c_av_expr}[{ai}], {max_al}); logical[{base}] = (uint8_t)_l; __builtin_memcpy(logical + {base + 1}, {c_av_expr}[{ai}], _l); }}')
                r_lines.append(f'{{ _bytes[{base}..{base + 1 + max_al}].fill(0); let _l = {r_av_expr}[{ai}].len().min({max_al}); _bytes[{base}] = _l as u8; _bytes[{base + 1}..{base + 1} + _l].copy_from_slice(&{r_av_expr}[{ai}][.._l]); }}')

    # Serialize final mutable state fields
    if c_st and r_st['mutable']:
        o_cf = optind_field['c_field'] if optind_field else 'optind'
        for f in c_st['fields']:
            k = f['kind']; cf = f['c_field']; rf = f['rust_field']
            if k == 'owned_argv':
                continue
            foff = state_field_offs[cf]
            if k in {'int_scalar', 'uint_scalar'}:
                if f.get('rust_type') == 'bool':
                    c_lines.append(f'    logical[{foff}] = _st.{cf} ? 1u : 0u; logical[{foff+1}]=0; logical[{foff+2}]=0; logical[{foff+3}]=0;')
                    r_lines.append(f'_bytes[{foff}] = if _st.{rf} {{ 1 }} else {{ 0 }}; _bytes[{foff+1}]=0; _bytes[{foff+2}]=0; _bytes[{foff+3}]=0;')
                else:
                    c_lines.append(f'    {{ int32_t _v = (int32_t)_st.{cf}; __builtin_memcpy(logical + {foff}, &_v, 4); }}')
                    r_lines.append(f'_bytes[{foff}..{foff+4}].copy_from_slice(&(_st.{rf} as i32).to_le_bytes());')
            elif k == 'opt_bytes':
                c_lines.append(f'    __builtin_memset(logical + {foff}, 0, {1 + max_al}); if (_st.{cf}) {{ size_t _l = strnlen(_st.{cf}, {max_al}); logical[{foff}] = (uint8_t)_l; __builtin_memcpy(logical + {foff + 1}, _st.{cf}, _l); }}')
                as_b = '_s.as_bytes()' if f['rust_form'] == 'Option<String>' else '_s.as_slice()'
                r_lines.append(f'_bytes[{foff}..{foff + 1 + max_al}].fill(0); if let Some(_s) = &_st.{rf} {{ let _sb = {as_b}; let _l = _sb.len().min({max_al}); _bytes[{foff}] = _l as u8; _bytes[{foff + 1}..{foff + 1} + _l].copy_from_slice(&_sb[.._l]); }}')
            elif k == 'opt_cursor':
                c_lines.append(f'    if (!_st.{cf} || _st.{o_cf} < 1 || _st.{o_cf} > _argc) {{ logical[{foff}] = 0; }} else {{ const char *_base = _argv[_st.{o_cf} - 1]; uint8_t _p = 0; while (_p <= {max_al} && (_base + _p) != _st.{cf}) _p++; logical[{foff}] = (_p <= {max_al} && _base[_p] != 0) ? (uint8_t)(_p + 1) : 0; }}')
                r_lines.append(f'_bytes[{foff}] = match _st.{rf} {{ None => 0u8, Some(_p) => if _st.{optind_field["rust_field"]} >= 1 && _st.{optind_field["rust_field"]} <= _argc && _p < _argv[_st.{optind_field["rust_field"]} - 1].len() {{ (_p + 1) as u8 }} else {{ 0u8 }} }};')
            elif k == 'fixed_cstr':
                c_lines.append(f'    {{ __builtin_memset(logical + {foff}, 0, 16); size_t _l = strnlen(_st.{cf}, 15); logical[{foff}] = (uint8_t)_l; __builtin_memcpy(logical + {foff + 1}, _st.{cf}, _l); }}')
                as_b = f'_st.{rf}.as_bytes()' if f['rust_form'] == 'String' else f'_st.{rf}.as_slice()'
                r_lines.append(f'{{ _bytes[{foff}..{foff + 16}].fill(0); let _eb = {as_b}; let _l = _eb.len().min(15); _bytes[{foff}] = _l as u8; _bytes[{foff + 1}..{foff + 1} + _l].copy_from_slice(&_eb[.._l]); }}')

    if out_idx_off is not None:
        c_lines.append(f'    __builtin_memcpy(logical + {out_idx_off}, &_longidx, 4);')
        r_lines.append(f'_bytes[{out_idx_off}..{out_idx_off+4}].copy_from_slice(&_longidx.to_le_bytes());')
        if rel['rust_flag_out']:
            c_lines.append(f'    __builtin_memcpy(logical + {out_idx_off + 4}, &_flag_out, 4);')
            r_lines.append(f'_bytes[{out_idx_off+4}..{out_idx_off+8}].copy_from_slice(&_flag_out.to_le_bytes());')
        else:
            c_lines.append(f'    for (int _k = 0; _k < 4; _k++) logical[{out_idx_off + 4 + 0} + _k] = 0;')
            r_lines.append(f'for _k in 0..4usize {{ _bytes[{out_idx_off+4}+_k] = 0; }}')

    if c_st:
        r_lines.append('core::mem::forget(_st);')
    if not rel['state_owns_argv'] and (rel['c_argv'] or rel.get('rust_argv')):
        r_lines.append('core::mem::forget(_argv);')
    c_lines += ['    return _ans;', '}']
    r_lines += ['_ans']
    ctext = '\n'.join(c_lines) + '\n'
    rtext = (
        'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n'
        + '#[no_mangle]\n'
        + f'pub extern "C" fn automatch_entry(logical: *mut u8) -> {out_ty} {{\n'
        + (('    ' + _emit_rust_opt_name_table()) if rel['c_opts'] else '')
        + '\n'.join('    ' + l for l in r_lines) + '\n}\n}\n'
    )
    return ctext, rtext, {
        'inputs': ['ptr'],
        'output': out_ty,
        'allocations': list(topo['allocations']),
        'pointer_map': list(topo['pointer_map']),
        'byte_constraints': [],
        'loop_bound': rel['loop_bound'],
    }


# ---------------------------------------------------------------------------
# Unified Public Interface (proposals / plan / topologies / adapters / contract / verify)
# ---------------------------------------------------------------------------

def relational_proposals(c,r,croot,rroot,loop_bound=16,c_flags=None):
    """Prefer shape-specific relations before generic pointer/length guesses."""
    out = []
    from . import scalar_views, view_state, record_pool, bit_writer
    from . import tree_views, decimal_tokens
    out.extend(decimal_tokens.proposals(c,r,croot,rroot,loop_bound))
    out.extend(tree_views.proposals(c,r,croot,rroot,loop_bound,c_flags))
    out.extend(bit_writer.proposals(c,r,croot,rroot,loop_bound,c_flags))
    out.extend(record_pool.proposals(c,r,croot,rroot,loop_bound,c_flags))
    out.extend(scalar_views.proposals(c,r,croot,rroot,loop_bound,c_flags))
    out.extend(view_state.proposals(c,r,croot,rroot,loop_bound))
    from . import borrowed_slice, enum_context, paired_text
    if borrowed_slice.recognizes(c,r) or paired_text.compatible(c,r):
        out.extend(enum_context.proposals(c,r,croot,loop_bound))
    return out


def proposals(c: dict, r: dict, croot, rroot, limit: int = 6, loop_bound: int = 16, c_flags=None, advanced_memory: bool = True) -> list[dict]:
    if not advanced_memory:
        return []
    from . import fixed_buffer_contracts
    croot = Path(croot); rroot = Path(rroot); c_flags = list(c_flags or [])
    out = []
    from . import cursor_contracts, enum_context
    from . import bit_reader
    out.extend(relational_proposals(c,r,croot,rroot,loop_bound,c_flags))
    out.extend(bit_reader.proposals(c,r,croot,rroot,loop_bound,c_flags))
    from . import bulk_state
    out.extend(bulk_state.proposals(c,r,croot,rroot,loop_bound,c_flags))
    from . import array_count
    out.extend(array_count.proposals(c,r,croot,rroot,loop_bound,c_flags))
    from . import tagged_state
    out.extend(tagged_state.proposals(c,r,croot,rroot,loop_bound,c_flags))
    from . import vector_cursor
    out.extend(vector_cursor.proposals(c,r,croot,rroot,loop_bound))
    from . import owned_bytes
    out.extend(owned_bytes.proposals(c,r,croot,rroot,loop_bound))
    if not any(m.get('family')=='enum_context' for m in out):
        out.extend(enum_context.proposals(c,r,croot,loop_bound))
    out.extend(cursor_contracts.proposals(c,r,croot,rroot,loop_bound))
    out.extend(_propose_callback_observer(c, r, croot, rroot, loop_bound))
    out.extend(_propose_struct_array_out(c, r, croot, rroot, c_flags, loop_bound))
    out.extend(_propose_argv_state(c, r, croot, rroot, c_flags, loop_bound))
    out.extend(fixed_buffer_contracts.proposals(c, r, croot, rroot, loop_bound, c_flags))
    return out[:limit]


def plan(c: dict, r: dict, relation: dict, crate_context: bool) -> dict:
    if not isinstance(relation, dict) or relation.get('kind') != 'composite_contract':
        raise ValueError('invalid composite_contract relation')
    fam = relation.get('family')
    if fam not in {'decimal_tokens', 'tree_views', 'bit_writer', 'record_pool', 'scalar_views', 'view_state', 'bit_reader', 'bulk_state', 'array_count', 'tagged_state', 'vector_cursor', 'owned_bytes', 'enum_context', 'borrowed_cursor', 'callback_observer', 'struct_array_out', 'argv_state', 'fixed_byte_buffers'}:
        raise ValueError(f'unsupported composite_contract family: {fam}')
    return {'family': fam}


def topologies(relation: dict) -> list[dict]:
    fam = relation['family']
    if fam == 'owned_bytes':
        from .owned_bytes import topologies as get_cases
        return get_cases(relation)
    if fam == 'vector_cursor':
        from .vector_cursor import topologies as get_cases
        return get_cases(relation)
    if fam == 'tagged_state':
        from .tagged_state import topologies as get_cases
        return get_cases(relation)
    if fam == 'array_count':
        from .array_count import topologies as get_cases
        return get_cases(relation)
    if fam == 'bulk_state':
        from .bulk_state import topologies as get_cases
        return get_cases(relation)
    if fam == 'decimal_tokens':
        from .decimal_tokens import topologies as get_cases
        return get_cases(relation)
    if fam == 'tree_views':
        from .tree_views import topologies as get_cases
        return get_cases(relation)
    if fam == 'bit_writer':
        from .bit_writer import topologies as get_cases
        return get_cases(relation)
    if fam == 'record_pool':
        from .record_pool import topologies as get_cases
        return get_cases(relation)
    if fam == 'scalar_views':
        from .scalar_views import topologies as get_cases
        return get_cases(relation)
    if fam == 'view_state':
        from .view_state import topologies as get_cases
        return get_cases(relation)
    if fam == 'bit_reader':
        from .bit_reader import topologies as get_cases
        return get_cases(relation)
    if fam == 'enum_context':
        from .enum_context import topologies as contexts
        return contexts(relation)
    if fam == 'borrowed_cursor':
        from .cursor_contracts import topologies as cursor_topologies
        return cursor_topologies(relation)
    if fam == 'callback_observer':
        return _topologies_callback_observer(relation)
    if fam == 'struct_array_out':
        return _topologies_struct_array_out(relation)
    if fam == 'argv_state':
        return _topologies_argv_state(relation)
    if fam == 'fixed_byte_buffers':
        from . import fixed_buffer_contracts
        return fixed_buffer_contracts.topologies(relation)
    raise ValueError(f'unsupported composite_contract family: {fam}')


def adapters(c: dict, r: dict, cpath: Path, rpath: Path, relation: dict, topology: dict, crate_context: bool) -> tuple[str, str, dict]:
    fam = relation['family']
    if fam == 'owned_bytes':
        from .owned_bytes import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'vector_cursor':
        from .vector_cursor import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'tagged_state':
        from .tagged_state import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'array_count':
        from .array_count import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'bulk_state':
        from .bulk_state import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'decimal_tokens':
        from .decimal_tokens import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'tree_views':
        from .tree_views import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'bit_writer':
        from .bit_writer import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'record_pool':
        from .record_pool import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'scalar_views':
        from .scalar_views import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'view_state':
        from .view_state import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'bit_reader':
        from .bit_reader import adapters as make_pair
        return make_pair(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'enum_context':
        from .enum_context import adapters as context_adapters
        return context_adapters(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'borrowed_cursor':
        from .cursor_contracts import adapters as cursor_adapters
        return cursor_adapters(c,r,cpath,rpath,relation,topology,crate_context)
    if fam == 'callback_observer':
        return _adapters_callback_observer(c, r, cpath, rpath, relation, topology, crate_context)
    if fam == 'struct_array_out':
        return _adapters_struct_array_out(c, r, cpath, rpath, relation, topology, crate_context)
    if fam == 'argv_state':
        return _adapters_argv_state(c, r, cpath, rpath, relation, topology, crate_context)
    if fam == 'fixed_byte_buffers':
        from . import fixed_buffer_contracts
        return fixed_buffer_contracts.adapters(c, r, cpath, rpath, relation, topology, crate_context)
    raise ValueError(f'unsupported composite_contract family: {fam}')


def contract(relation: dict) -> dict:
    obj = {
        'schema_version': 1,
        'kind': 'composite_contract',
        'family': relation['family'],
        'relation': copy.deepcopy(relation),
        'observations': ['return', 'all_final_region_bytes'],
        'termination': {'policy': 'all inputs terminate within bounded CFG exploration', 'block_repeat_bound': relation.get('loop_bound', 16)},
        'repository_equivalence': 'UNKNOWN',
    }
    obj['sha256'] = hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()
    return obj


def verify(c: dict, r: dict, relation: dict, croot: Path, rroot: Path, out: Path, timeout_s: float, c_flags=None, crate_config=None) -> dict:
    """Verify a composite contract across all declared bounded topologies."""
    from .verify import verify_pair, _write, _tree_hashes
    out = Path(out).resolve()
    fam = relation.get('family', 'unknown')
    result = {
        'status': 'UNKNOWN',
        'backend': f'composite-{fam}-llvm-smt',
        'candidate': {'c': c, 'rust': r, 'argument_mapping': relation},
        'coverage_discharged': False,
    }
    if out.exists() and any(out.iterdir()):
        return {**result, 'reason': 'nonempty output directory'}
    out.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    try:
        use_crate = crate_config is not None or (Path(rroot) / 'Cargo.toml').is_file()
        plan(c, r, relation, use_crate)
        from .finite_contracts import validate_sources
        validate_sources(c,r,croot,rroot,c_flags)
        derived = proposals(c, r, croot, rroot, limit=96, loop_bound=relation.get('loop_bound',16), c_flags=c_flags)
        if relation not in derived:
            raise ValueError('unvalidated or incomplete composite relation')
        result['observation_contract'] = contract(relation)
        result['scope'] = f'Bounded composite {fam} equivalence verified via LLVM IR + cvc5 SMT + .smt2 replay + native ABI replay'
        result['excludes'] = ['unbounded input/array extents', 'whole-repository equivalence']
        before = [_tree_hashes(Path(p)) for p in [croot, rroot]]
        topos = topologies(relation)
        if not topos or len({t['label'] for t in topos}) != len(topos):
            raise ValueError('empty or duplicate composite obligations')
        rows = []
        all_native = True
        all_replay = True
        total_native_vectors = 0
        total_budget = float(timeout_s) * max(1, len(topos))
        for idx, topo in enumerate(topos):
            rem = min(float(timeout_s), total_budget - (time.monotonic() - start))
            if rem <= 0:
                raise ValueError(f'composite {fam} verification timeout')
            sub = f"topo-{idx:02d}-{topo['label']}"
            checked = verify_pair(
                c, r, relation, croot, rroot, out / sub,
                timeout_s=rem, c_flags=c_flags, crate_config=crate_config,
                _composite_obligation={'topology': topo},
            )
            rows.append({'topology': topo['label'], 'directory': sub, 'status': checked.get('status'),
                         'summary_reuses': (checked.get('solver') or {}).get('summary_reuses', []),
                         'reason': checked.get('reason'), 'seconds': checked.get('seconds')})
            if checked.get('status') == 'DIFFERENT' and checked.get('counterexample', {}).get('confirmed'):
                result.update(status='DIFFERENT', reason=checked.get('reason'), counterexample=checked['counterexample'],
                              topologies=rows, seconds=round(time.monotonic() - start, 3))
                _write(out / 'result.json', result)
                return result
            if checked.get('status') != 'PROVED_SCOPED':
                result.update(status='UNKNOWN', reason=checked.get('reason') or f"topology {topo['label']} not proved",
                              topologies=rows, seconds=round(time.monotonic() - start, 3))
                _write(out / 'result.json', result)
                return result
            nv = checked.get('native_validation') or {}
            qr = checked.get('query_replay') or {}
            if not nv.get('all_agree'):
                all_native = False
            total_native_vectors += int(nv.get('vectors', 0) or 0)
            if not qr.get('matches'):
                all_replay = False
        if not (all_native and all_replay):
            result.update(status='UNKNOWN', reason='composite sub-topology missing native_validation or query_replay confirmation',
                          topologies=rows, seconds=round(time.monotonic() - start, 3))
            _write(out / 'result.json', result)
            return result
        if before != [_tree_hashes(Path(p)) for p in [croot, rroot]]:
            result.update(status='UNKNOWN', reason='source inputs changed during composite verification')
            _write(out / 'result.json', result)
            return result
        result.update(
            status='PROVED_SCOPED',
            coverage_discharged=False,
            source_inputs_unchanged=True,
            topologies=rows,
            native_validation={'all_agree': True, 'vectors': total_native_vectors, 'topologies': len(rows)},
            query_replay={'matches': True, 'topologies': len(rows)},
            seconds=round(time.monotonic() - start, 3),
        )
        _write(out / 'result.json', result)
        return result
    except (ValueError, TypeError, KeyError, OSError) as exc:
        result.update(status='UNKNOWN', reason=str(exc), seconds=round(time.monotonic() - start, 3))
        _write(out / 'result.json', result)
        return result
