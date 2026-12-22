"""Generalizable fixed-size byte-array & multi-slice buffer equivalence contracts.

Covers recurring C-to-Rust buffer/cryptographic/codec patterns purely from source
types and AST declarations (no repository-specific hardcoding):
  1. Fixed-size 1D/2D byte array pointers (`uint8_t*`, `const uint8_t*`,
     `uint8_t (*)[4][4]` / `state_t*`) paired with Rust `&[u8; N]`, `&mut [u8; N]`,
     `&[[u8; C]; R]`, `&mut [[u8; C]; R]` (resolving crate `type` aliases and
     `const` extents), plus optional scalar, optional `[u8; N]` return <-> C out-ptr,
     and optional state record (`struct S*` <-> `&S`/`&mut S`/`-> Self`).
  2. Multi-slice byte buffers: C `(const void*/uint8_t*/char* ptr, size_t/int len)`
     pairs + optional fixed key pointer + optional state record paired with Rust
     `&[u8]` / `&mut [u8]` slices over bounded length topologies.

Every candidate verdict requires full LLVM IR + cvc5 SMT proof, independent
.smt2 replay, and native ABI replay.
"""
from __future__ import annotations

import itertools
import json
from pathlib import Path
import re

_RUST_DEFS_CACHE: dict[str, tuple[dict[str, int], dict[str, str]]] = {}
_C_TYPEDEFS_CACHE: dict[str, dict[str, dict]] = {}


def _scan_c_byte_array_typedefs(croot: Path) -> dict[str, dict]:
    key = str(Path(croot).resolve())
    if key in _C_TYPEDEFS_CACHE:
        return _C_TYPEDEFS_CACHE[key]
    macros: dict[str, int] = {}
    typedefs: dict[str, dict] = {}
    texts: list[str] = []
    for ext in ('*.h', '*.c'):
        for p in sorted(Path(croot).rglob(ext)):
            try:
                txt = p.read_text(encoding='utf-8', errors='replace')
            except OSError:
                continue
            txt = re.sub(r'/\*.*?\*/', ' ', txt, flags=re.S)
            txt = re.sub(r'//[^\n]*', ' ', txt)
            texts.append(txt)
            for m in re.finditer(r'^\s*#\s*define\s+([A-Za-z_]\w*)\s+(\d+)\b', txt, flags=re.M):
                macros[m.group(1)] = int(m.group(2))
    def _eval_dim(s: str) -> int | None:
        s = s.strip()
        if s.isdigit():
            return int(s)
        return macros.get(s)
    for txt in texts:
        for m in re.finditer(
            r'\btypedef\s+(?:const\s+)?(?:uint8_t|unsigned\s+char|char)\s+([A-Za-z_]\w*)\s*\[\s*([^\]]+?)\s*\](?:\s*\[\s*([^\]]+?)\s*\])?\s*;',
            txt,
        ):
            name, d1s, d2s = m.group(1), m.group(2), m.group(3)
            d1 = _eval_dim(d1s)
            if d1 is None or d1 <= 0:
                continue
            if d2s is not None:
                d2 = _eval_dim(d2s)
                if d2 is None or d2 <= 0 or d1 * d2 > 256:
                    continue
                typedefs[name] = {'dims': [d1, d2], 'total': d1 * d2}
            elif d1 <= 256:
                typedefs[name] = {'dims': [d1], 'total': d1}
    _C_TYPEDEFS_CACHE[key] = typedefs
    return typedefs


def _norm(s: str) -> str:
    return ' '.join((s or '').split())


def _strip_lt(ty: str) -> str:
    return re.sub(r"&'[A-Za-z_]\w*\s+", '&', _norm(ty))


def _scan_rust_defs(rroot: Path) -> tuple[dict[str, int], dict[str, str]]:
    key = str(Path(rroot).resolve())
    if key in _RUST_DEFS_CACHE:
        return _RUST_DEFS_CACHE[key]
    from .extract import _mask_trivia, _excluded_file
    consts: dict[str, int] = {}
    aliases: dict[str, str] = {}
    for p in sorted(Path(rroot).rglob('*.rs')):
        if _excluded_file(p, Path(rroot)):
            continue
        masked = _mask_trivia(p.read_text(encoding='utf-8', errors='replace'))
        for m in re.finditer(r'\bconst\s+([A-Za-z_]\w*)\s*:\s*usize\s*=\s*(\d+)\s*;', masked):
            consts[m.group(1)] = int(m.group(2))
        for m in re.finditer(r'\btype\s+([A-Za-z_]\w*)\s*=\s*([^\n]+?)\s*;(?:\s*$)', masked, flags=re.M):
            aliases[m.group(1)] = _norm(m.group(2))
    _RUST_DEFS_CACHE[key] = (consts, aliases)
    return consts, aliases


def _resolve_len(tok: str, consts: dict[str, int]) -> int | None:
    tok = tok.strip()
    if tok.isdigit():
        return int(tok)
    return consts.get(tok)


def _parse_rust_byte_arr(ty: str, consts: dict[str, int], aliases: dict[str, str], depth: int = 0) -> dict | None:
    if depth > 4:
        return None
    t = _norm(ty)
    if t in aliases:
        return _parse_rust_byte_arr(aliases[t], consts, aliases, depth + 1)
    m1 = re.fullmatch(r'\[\s*u8\s*;\s*(\d+|[A-Za-z_]\w*)\s*\]', t)
    if m1:
        n = _resolve_len(m1.group(1), consts)
        if n is not None and 1 <= n <= 256:
            return {'dims': [n], 'total': n}
    m2 = re.fullmatch(r'\[\s*\[\s*u8\s*;\s*(\d+|[A-Za-z_]\w*)\s*\]\s*;\s*(\d+|[A-Za-z_]\w*)\s*\]', t)
    if m2:
        c = _resolve_len(m2.group(1), consts)
        r = _resolve_len(m2.group(2), consts)
        if c is not None and r is not None and 1 <= r * c <= 256:
            return {'dims': [r, c], 'total': r * c}
    return None


def _parse_rust_param(p: dict, consts: dict[str, int], aliases: dict[str, str]) -> dict | None:
    from .verify import _scalar_type
    t = _strip_lt(p.get('type', ''))
    # Dynamic &[u8] / &mut [u8]
    ms = re.fullmatch(r'&\s*(mut\s+)?\[\s*u8\s*\]', t)
    if ms:
        return {'kind': 'u8_slice', 'name': p['name'], 'mutable': bool(ms.group(1))}
    # Reference to fixed byte array or alias (e.g. &[u8; 16], &mut State)
    mr = re.fullmatch(r'&\s*(mut\s+)?(.+)', t)
    if mr:
        mut = bool(mr.group(1))
        inner = mr.group(2).strip()
        arr = _parse_rust_byte_arr(inner, consts, aliases)
        if arr is not None:
            return {'kind': 'fixed_arr', 'name': p['name'], 'mutable': mut, 'dims': arr['dims'], 'total': arr['total']}
        if re.fullmatch(r'(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*', inner):
            return {'kind': 'record', 'name': p['name'], 'mutable': mut, 'type': inner}
        return None
    try:
        st = _scalar_type(t, 'Rust')
        return {'kind': 'scalar', 'name': p['name'], 'type': st, 'nominal': t}
    except ValueError:
        return None


def _parse_c_param(p: dict, c_typedefs: dict[str, dict] | None = None) -> dict | None:
    from .verify import _c_type
    t = _norm(p.get('type', ''))
    d = _norm(p.get('desugared_type', ''))
    # 2D byte array typedef pointer (e.g. `state_t *` whose desugared type is `uint8_t (*)[4][4]` or `unsigned char (*)[4][4]`)
    for s in (d, t):
        m2 = re.fullmatch(r'(const\s+)?(?:unsigned\s+char|uint8_t)\s*\(\s*\*\s*\)\s*\[(\d+)\]\s*\[(\d+)\]', s)
        if m2:
            r, c = int(m2.group(2)), int(m2.group(3))
            if 1 <= r * c <= 256:
                return {'kind': 'byte_ptr', 'name': p['name'], 'const': bool(m2.group(1)),
                        'dims': [r, c], 'total': r * c, 'c_type': t, 'is_2d_ptr': True}
    # Plain byte / void pointer
    m_bp = re.fullmatch(r'(const\s+)?(?:uint8_t|unsigned\s+char|char|void)\s*\*', t)
    if m_bp:
        return {'kind': 'byte_ptr', 'name': p['name'], 'const': bool(m_bp.group(1)),
                'dims': None, 'total': None, 'c_type': t, 'is_2d_ptr': False}
    # Struct record pointer or byte-array typedef pointer (e.g. `typedef uint8_t state_t[4][4];`)
    m_sp = re.fullmatch(r'(const\s+)?((?:struct\s+)?[A-Za-z_]\w*)\s*\*', t)
    if m_sp and m_sp.group(2) not in {'void', 'char', 'unsigned char', 'signed char', 'FILE',
                                      'int', 'long', 'short', 'float', 'double', 'size_t', 'ssize_t',
                                      'uint8_t', 'int8_t', 'uint16_t', 'int16_t', 'uint32_t', 'int32_t',
                                      'uint64_t', 'int64_t', 'bool', '_Bool'}:
        tname = m_sp.group(2)
        if c_typedefs and tname in c_typedefs:
            td = c_typedefs[tname]
            return {'kind': 'byte_ptr', 'name': p['name'], 'const': bool(m_sp.group(1)),
                    'dims': list(td['dims']), 'total': int(td['total']), 'c_type': t,
                    'is_2d_ptr': len(td['dims']) == 2}
        return {'kind': 'record', 'name': p['name'], 'const': bool(m_sp.group(1)), 'type': tname}
    # Scalar
    try:
        t_clean = _norm(re.sub(r'\b(?:const|volatile)\b', '', t))
        d_clean = _norm(re.sub(r'\b(?:const|volatile)\b', '', d))
        ct = _c_type(t_clean, d_clean)
        return {'kind': 'scalar', 'name': p['name'], 'type': ct, 'c_type': t_clean}
    except ValueError:
        return None


def _scalar_compat(c_ty: str, r_ty: str, r_nom: str) -> bool:
    if c_ty == r_ty:
        return True
    # Exact lossless unsigned widening to usize (e.g. uint8_t -> usize)
    if r_nom == 'usize' and c_ty in {'u8', 'u16', 'u32', 'u64'}:
        return True
    return False


def _record_pair_shapes(c: dict, r: dict, c_rec_ty: str, r_rec_ty: str, croot: Path, rroot: Path, c_flags: list[str]) -> dict | None:
    from .state_shapes import c_record, rust_record
    from .state_records import field_maps
    try:
        rd = rust_record(rroot, r_rec_ty, advanced_memory=True)
        cd = c_record(c, croot, c_rec_ty, c_flags)
        fms = field_maps(cd['fields'], rd['fields'], 2)
        if not fms:
            return None
        return {'c_record': cd, 'rust_record': rd, 'fields': fms[0]}
    except Exception:
        return None


def _record_byte_width(fields: list[dict]) -> int:
    from .state_records import width
    return sum(width(f['type']) for f in fields)


def proposals(c: dict, r: dict, croot: Path, rroot: Path, loop_bound: int = 16, c_flags=None) -> list[dict]:
    from .state_records import expanded
    from .verify import _c_type, _scalar_type
    c_flags = list(c_flags or [])
    consts, aliases = _scan_rust_defs(rroot)
    c_typedefs = _scan_c_byte_array_typedefs(croot)
    try:
        rr = expanded(r)
    except ValueError:
        return []

    c_parsed = [_parse_c_param(p, c_typedefs) for p in c.get('params', [])]
    r_parsed = [_parse_rust_param(p, consts, aliases) for p in rr.get('params', [])]
    if any(x is None for x in c_parsed) or any(x is None for x in r_parsed):
        return []

    # Classify returns
    cv = c.get('return_type', '').split('(', 1)[0].strip()
    rv = r.get('return_type', '').strip()
    c_ret_ty = 'void' if cv == 'void' else None
    if c_ret_ty is None:
        try:
            c_ret_ty = _c_type(cv, c.get('return_desugared_type', ''))
        except ValueError:
            return []

    r_ret_kind = 'scalar'
    r_ret_info: dict = {}
    if rv == '()':
        r_ret_kind = 'void'
        r_ret_ty = 'void'
    else:
        arr_ret = _parse_rust_byte_arr(rv, consts, aliases)
        if arr_ret is not None:
            r_ret_kind = 'fixed_arr'
            r_ret_ty = 'void'
            r_ret_info = arr_ret
        elif rv == 'Self' and r.get('scope_kinds') == ['impl'] and '::' in r.get('qualified_name', ''):
            r_ret_kind = 'record'
            r_ret_ty = 'void'
            r_ret_info = {'type': r['qualified_name'].split('::')[0]}
        elif re.fullmatch(r'(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*', rv) and rv not in {'bool', 'f64', 'f32', 'usize', 'isize', 'u8', 'u16', 'u32', 'u64', 'u128', 'i8', 'i16', 'i32', 'i64', 'i128', 'String', 'char'}:
            r_ret_kind = 'record'
            r_ret_ty = 'void'
            r_ret_info = {'type': rv}
        else:
            try:
                r_ret_ty = _scalar_type(rv, 'Rust')
            except ValueError:
                return []

    if r_ret_kind in {'fixed_arr', 'record'}:
        if c_ret_ty != 'void':
            return []
    elif (c_ret_ty == 'void') != (r_ret_ty == 'void'):
        return []
    elif c_ret_ty != 'void' and c_ret_ty != r_ret_ty and not (r_ret_ty == 'bool' and c_ret_ty in {'i32', 'u32', 'u8'}):
        return []

    # Require at least one fixed byte array or dynamic byte slice (so we don't duplicate plain scalar/state_records)
    has_buf = (
        r_ret_kind == 'fixed_arr'
        or any(x['kind'] in {'fixed_arr', 'u8_slice'} for x in r_parsed)
    )
    if not has_buf:
        return []

    # Group C `(byte_ptr, len_scalar)` pairs when Rust has dynamic `u8_slice` params
    r_slices = [x for x in r_parsed if x['kind'] == 'u8_slice']
    r_fixed = [x for x in r_parsed if x['kind'] == 'fixed_arr']
    r_recs = [x for x in r_parsed if x['kind'] == 'record']
    r_scalars = [x for x in r_parsed if x['kind'] == 'scalar']

    c_recs = [x for x in c_parsed if x['kind'] == 'record']

    # Build C byte-pointer items, opportunistically pairing adjacent (ptr, len) when Rust has u8_slices
    c_bufs = []
    c_scalars = []
    i = 0
    while i < len(c_parsed):
        cur = c_parsed[i]
        if cur['kind'] == 'record':
            i += 1
            continue
        if cur['kind'] == 'byte_ptr':
            nxt = c_parsed[i + 1] if i + 1 < len(c_parsed) else None
            if (r_slices and nxt is not None and nxt['kind'] == 'scalar'
                    and nxt['type'] in {'u64', 'i32', 'u32', 'i64'}
                    and re.search(r'len|size|count|bytes', nxt['name'], re.I)):
                c_bufs.append({**cur, 'len_arg': nxt['name'], 'len_type': nxt['type']})
                i += 2
                continue
            c_bufs.append({**cur, 'len_arg': None, 'len_type': None})
            i += 1
            continue
        c_scalars.append(cur)
        i += 1

    # Check record counts (including optional record_ret <-> extra mutable C record ptr)
    expected_c_recs = len(r_recs) + (1 if r_ret_kind == 'record' else 0)
    if len(c_recs) != expected_c_recs or len(c_recs) > 2:
        return []
    # Check buffer counts (including optional fixed_arr return <-> extra mutable C byte ptr)
    r_bufs = list(r_fixed) + list(r_slices)
    expected_c_bufs = len(r_bufs) + (1 if r_ret_kind == 'fixed_arr' else 0)
    if len(c_bufs) != expected_c_bufs or expected_c_bufs == 0 or expected_c_bufs > 4:
        return []
    if len(c_scalars) != len(r_scalars) or len(c_scalars) > 2:
        return []

    # Pair records
    rec_pairs = []
    r_rec_ext = list(r_recs) + ([{'kind': 'record', 'name': '__ret_rec__', 'mutable': True, 'type': r_ret_info['type'], 'is_ret': True}] if r_ret_kind == 'record' else [])
    for cr, rr_slot in zip(c_recs, r_rec_ext):
        if (rr_slot['mutable'] or rr_slot.get('is_ret')) and cr['const']:
            return []
        sh = _record_pair_shapes(c, r, cr['type'], rr_slot['type'], croot, rroot, c_flags)
        if sh is None:
            return []
        rec_pairs.append({
            'c_arg': cr['name'], 'rust_arg': rr_slot['name'],
            'c_type': cr['type'], 'rust_type': rr_slot['type'],
            'mutable': rr_slot['mutable'], 'is_ret': bool(rr_slot.get('is_ret')),
            'c_record': sh['c_record'], 'rust_record': sh['rust_record'], 'fields': sh['fields'],
            'bytes': _record_byte_width(sh['fields']),
        })

    # Pair scalars
    scalar_pairs = []
    for cs, rs in zip(c_scalars, r_scalars):
        if not _scalar_compat(cs['type'], rs['type'], rs['nominal']):
            return []
        scalar_pairs.append({'c_arg': cs['name'], 'rust_arg': rs['name'], 'c_type': cs['type'], 'rust_type': rs['type'], 'rust_nominal': rs['nominal']})

    # Pair buffers via compatibility search (preserving exact C/Rust parameter ordering as top preference)
    r_buf_ext = list(r_bufs) + ([{'kind': 'fixed_arr', 'name': '__ret_arr__', 'mutable': True, 'dims': r_ret_info['dims'], 'total': r_ret_info['total'], 'is_ret': True}] if r_ret_kind == 'fixed_arr' else [])

    def _buf_compat(cb: dict, rb: dict) -> bool:
        if (rb['mutable'] or rb.get('is_ret')) and cb['const']:
            return False
        if rb['kind'] == 'fixed_arr':
            if cb['len_arg'] is not None:
                return False
            if cb['is_2d_ptr'] and cb['total'] != rb['total']:
                return False
            return True
        # Dynamic u8_slice: allow either `(ptr, len)` or unpaired `const void*/uint8_t*` key pointer
        if rb['kind'] == 'u8_slice':
            if cb['is_2d_ptr']:
                return False
            if cb['len_arg'] is None and rb['mutable']:
                return False
            return True
        return False

    best_buf_maps = []
    for perm in itertools.permutations(range(len(r_buf_ext))):
        ok = True
        score = 0
        pairs = []
        for ci, ri in enumerate(perm):
            cb = c_bufs[ci]
            rb = r_buf_ext[ri]
            if not _buf_compat(cb, rb):
                ok = False
                break
            # Prefer exact parameter order, mutability match, and name similarity
            if ci == ri:
                score += 2
            if cb['const'] == (not rb['mutable']):
                score += 3
            if cb['name'].lower() in rb['name'].lower() or rb['name'].lower() in cb['name'].lower():
                score += 4
            if rb.get('is_ret') and re.search(r'out|dst|key|round', cb['name'], re.I):
                score += 3
            pairs.append({
                'c_arg': cb['name'], 'c_type': cb['c_type'], 'c_const': cb['const'],
                'c_is_2d': cb['is_2d_ptr'], 'c_len_arg': cb['len_arg'], 'c_len_type': cb['len_type'],
                'rust_arg': rb['name'], 'rust_kind': rb['kind'], 'rust_mutable': rb['mutable'],
                'dims': rb.get('dims'), 'fixed_total': rb.get('total'), 'is_ret': bool(rb.get('is_ret')),
            })
        if ok:
            best_buf_maps.append((-score, pairs))
    if not best_buf_maps:
        return []
    best_buf_maps.sort(key=lambda x: x[0])

    out_props = []
    for _, buf_pairs in best_buf_maps[:2]:
        # Check total size budget
        rec_bytes = sum(rp['bytes'] for rp in rec_pairs)
        fixed_bytes = sum(bp['fixed_total'] for bp in buf_pairs if bp['fixed_total'])
        slice_cnt = sum(1 for bp in buf_pairs if bp['rust_kind'] == 'u8_slice')
        if rec_bytes + fixed_bytes + slice_cnt * 16 > 512:
            continue
        has_slices = slice_cnt > 0
        eff_lb = max(loop_bound, 64)
        out_props.append({
            'kind': 'composite_contract',
            'family': 'fixed_byte_buffers',
            'records': rec_pairs,
            'buffers': buf_pairs,
            'scalars': scalar_pairs,
            'return': {'c': c_ret_ty, 'rust': r_ret_ty, 'rust_kind': r_ret_kind},
            'has_slices': has_slices,
            'loop_bound': eff_lb,
        })
    return out_props


def topologies(rel: dict) -> list[dict]:
    bufs = rel['buffers']
    dyn_with_len = [i for i, b in enumerate(bufs) if b['rust_kind'] == 'u8_slice' and b['c_len_arg'] is not None]
    dyn_no_len = [i for i, b in enumerate(bufs) if b['rust_kind'] == 'u8_slice' and b['c_len_arg'] is None]
    rec_bytes = sum(rp['bytes'] for rp in rel['records'])
    scalar_bytes = sum({'u8': 1, 'i8': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'u64': 8, 'i64': 8}.get(sp['c_type'], 4) for sp in rel['scalars'])

    def _make_topo(label: str, slice_lens: dict[int, int]) -> dict:
        total = rec_bytes + scalar_bytes
        for idx, b in enumerate(bufs):
            if b['fixed_total']:
                total += b['fixed_total']
            else:
                total += slice_lens[idx]
        total = max(1, total)
        return {
            'label': label,
            'slice_lens': {str(k): int(v) for k, v in slice_lens.items()},
            'logical_bytes': total,
            'allocations': [{'bytes': total, 'elements': total, 'element': 'u8', 'mutable': True}],
            'pointer_map': [{'kind': 'allocation', 'allocation': 0}],
        }

    if not dyn_with_len and not dyn_no_len:
        return [_make_topo('fixed', {})]

    # Pattern 1: 1 dynamic mutable buffer + state record (e.g. block cipher CBC/CTR buffer)
    if len(dyn_with_len) == 1 and not dyn_no_len:
        i0 = dyn_with_len[0]
        return [
            _make_topo('len_0', {i0: 0}),
            _make_topo('len_16', {i0: 16}),
        ]

    # Pattern 2: input slice + output slice (+ optional unpaired fixed 16B key slice, e.g. SipHash/HalfSipHash)
    if len(dyn_with_len) == 2:
        i_in, i_out = dyn_with_len[0], dyn_with_len[1]
        base = {k: 16 for k in dyn_no_len}
        return [
            _make_topo('in0_out8', {**base, i_in: 0, i_out: 8}),
            _make_topo('in3_out8', {**base, i_in: 3, i_out: 8}),
            _make_topo('in8_out8', {**base, i_in: 8, i_out: 8}),
        ]

    # Generic bounded lengths for any other multi-slice combination
    base = {k: 16 for k in dyn_no_len}
    return [
        _make_topo('len_0', {**base, **{k: 0 for k in dyn_with_len}}),
        _make_topo('len_8', {**base, **{k: 8 for k in dyn_with_len}}),
    ]


def adapters(c: dict, r: dict, cpath: Path, rpath: Path, rel: dict, topo: dict, crate_context: bool) -> tuple[str, str, dict]:
    from .verify import C_CANONICAL
    from .state_records import expanded, width
    from .state_shapes import construct

    slice_lens = {int(k): int(v) for k, v in topo['slice_lens'].items()}
    total = int(topo['logical_bytes'])
    rr = expanded(r)

    c_lines = [
        '#include <stdint.h>',
        '#include <stddef.h>',
        '#include <stdbool.h>',
        '#include <string.h>',
        '#include ' + json.dumps(str(cpath)),
    ]
    c_body: list[str] = []
    c_final: list[str] = []
    r_init: list[str] = []
    r_final: list[str] = []

    ca: dict[str, str] = {}
    ra: dict[str, str] = {}
    offset = 0

    # 1. State records
    ret_rec_name = None
    for idx, rp in enumerate(rel['records']):
        rname = f'_rec{idx}'
        ctype = rp['c_type']
        is_ret = rp['is_ret']
        if is_ret:
            ret_rec_name = rname
        c_body.append(f'{ctype} {rname};')
        ca[rp['c_arg']] = f'&{rname}'
        if not is_ret:
            ra[rp['rust_arg']] = ('&mut ' if rp['mutable'] else '&') + rname

        values = {}
        for f in rp['fields']:
            ty = f['type']; cf = f['c_field']; rf = f['rust_field']; w = width(ty)
            foff = offset; offset += w
            nominal = f'__typeof__((({ctype}*)0)->{cf})'
            if ty.startswith('bulk_'):
                _, b_ety, b_cnt_s = ty.split('_'); b_cnt = int(b_cnt_s); b_ew = int(b_ety[1:]) // 8
                c_lines.append(f'_Static_assert(sizeof({nominal}) == {w}, "fixed buf record bulk field size mismatch");')
                c_body.append(f'__builtin_memcpy({rname}.{cf}, logical + {foff}, {w});')
                if rp['mutable'] or is_ret:
                    c_final.append(f'__builtin_memcpy(logical + {foff}, {rname}.{cf}, {w});')
                if not is_ret:
                    if b_ety == 'u8':
                        values[rf] = f'{{ let mut __a = [0u8; {b_cnt}]; __a.copy_from_slice(&_bytes[{foff}..{foff+w}]); __a }}'
                    else:
                        values[rf] = f'{{ let mut __a = [0{b_ety}; {b_cnt}]; let mut __k = 0usize; while __k < {b_cnt} {{ __a[__k] = {b_ety}::from_le_bytes(_bytes[{foff}+__k*{b_ew}..{foff}+(__k+1)*{b_ew}].try_into().unwrap()); __k += 1; }} __a }}'
                if rp['mutable'] or is_ret:
                    if b_ety == 'u8':
                        r_final.append(f'_bytes[{foff}..{foff+w}].copy_from_slice(&{rname}.{rf});')
                    else:
                        r_final.append(f'{{ let mut __k = 0usize; while __k < {b_cnt} {{ _bytes[{foff}+__k*{b_ew}..{foff}+(__k+1)*{b_ew}].copy_from_slice(&{rname}.{rf}[__k].to_le_bytes()); __k += 1; }} }}')
            else:
                c_lines.append(f'_Static_assert(sizeof({nominal}) == {w}, "fixed buf record field size mismatch");')
                c_body.append(f'__builtin_memcpy(&{rname}.{cf}, logical + {foff}, {w});')
                if rp['mutable'] or is_ret:
                    c_final.append(f'__builtin_memcpy(logical + {foff}, &{rname}.{cf}, {w});')
                if not is_ret:
                    if ty == 'bool':
                        values[rf] = f'(_bytes[{foff}] & 1) != 0'
                    else:
                        values[rf] = f'{ty}::from_le_bytes(_bytes[{foff}..{foff+w}].try_into().unwrap())'
                if rp['mutable'] or is_ret:
                    if ty == 'bool':
                        r_final.append(f'_bytes[{foff}] = if {rname}.{rf} {{ 1 }} else {{ 0 }};')
                    else:
                        r_final.append(f'_bytes[{foff}..{foff+w}].copy_from_slice(&({rname}.{rf}).to_le_bytes());')
        if not is_ret:
            r_init.append(f'let mut {rname} = {construct(rp["rust_record"]["tree"], values)};')

    # 2. Byte buffers (fixed arrays & dynamic slices)
    ret_arr_name = None
    for idx, bp in enumerate(rel['buffers']):
        bname = f'_buf{idx}'
        blen = bp['fixed_total'] if bp['fixed_total'] else slice_lens[idx]
        boff = offset; offset += blen
        is_ret = bp['is_ret']
        if is_ret:
            ret_arr_name = bname

        # C side buffer
        if blen > 0:
            c_body.append(f'uint8_t {bname}[{blen}]; __builtin_memcpy({bname}, logical + {boff}, {blen});')
            if bp['c_is_2d']:
                c_body.append(f'/* 2D array typedef pointer verified by sizeof */')
                c_lines.append(f'_Static_assert(sizeof(*(({bp["c_type"]})0)) == {blen}, "2D byte buffer size mismatch");')
                ca[bp['c_arg']] = f'({bp["c_type"]}){bname}'
            else:
                ca[bp['c_arg']] = f'({bp["c_type"]}){bname}'
            if bp['rust_mutable'] or is_ret:
                c_final.append(f'__builtin_memcpy(logical + {boff}, {bname}, {blen});')
        else:
            c_body.append(f'uint8_t {bname}[1] = {{0}};')
            ca[bp['c_arg']] = f'({bp["c_type"]}){bname}'
        if bp['c_len_arg']:
            ca[bp['c_len_arg']] = f'({C_CANONICAL[bp["c_len_type"]]})({blen})'

        # Rust side buffer
        if bp['rust_kind'] == 'fixed_arr':
            dims = bp['dims']
            if not is_ret:
                if len(dims) == 1:
                    r_init.append(f'let mut {bname}: [u8; {blen}] = [0u8; {blen}]; {bname}.copy_from_slice(&_bytes[{boff}..{boff+blen}]);')
                else:
                    rr_n, rc_n = dims[0], dims[1]
                    r_init.append(f'let mut {bname}: [[u8; {rc_n}]; {rr_n}] = [[0u8; {rc_n}]; {rr_n}]; for _ri in 0..{rr_n}usize {{ {bname}[_ri].copy_from_slice(&_bytes[{boff}+_ri*{rc_n}..{boff}+(_ri+1)*{rc_n}]); }}')
                ra[bp['rust_arg']] = ('&mut ' if bp['rust_mutable'] else '&') + bname
            if bp['rust_mutable'] or is_ret:
                if len(dims) == 1:
                    r_final.append(f'_bytes[{boff}..{boff+blen}].copy_from_slice(&{bname});')
                else:
                    rr_n, rc_n = dims[0], dims[1]
                    r_final.append(f'for _ri in 0..{rr_n}usize {{ _bytes[{boff}+_ri*{rc_n}..{boff}+(_ri+1)*{rc_n}].copy_from_slice(&{bname}[_ri]); }}')
        else:
            if blen > 0:
                r_init.append(f'let mut {bname}: [u8; {blen}] = [0u8; {blen}]; {bname}.copy_from_slice(&_bytes[{boff}..{boff+blen}]);')
                ra[bp['rust_arg']] = (f'&mut {bname}[..]' if bp['rust_mutable'] else f'&{bname}[..]')
                if bp['rust_mutable']:
                    r_final.append(f'_bytes[{boff}..{boff+blen}].copy_from_slice(&{bname});')
            else:
                r_init.append(f'let mut {bname}: [u8; 0] = [];')
                ra[bp['rust_arg']] = (f'&mut {bname}[..]' if bp['rust_mutable'] else f'&{bname}[..]')

    # 3. Residual scalars
    for idx, sp in enumerate(rel['scalars']):
        sname = f'_sc{idx}'
        cty = sp['c_type']; w = {'u8': 1, 'i8': 1, 'u16': 2, 'i16': 2, 'u32': 4, 'i32': 4, 'u64': 8, 'i64': 8}[cty]
        soff = offset; offset += w
        c_body.append(f'{C_CANONICAL[cty]} {sname}; __builtin_memcpy(&{sname}, logical + {soff}, {w});')
        ca[sp['c_arg']] = sname
        r_init.append(f'let {sname}: {sp["rust_nominal"]} = ({cty}::from_le_bytes(_bytes[{soff}..{soff+w}].try_into().unwrap())) as {sp["rust_nominal"]};')
        ra[sp['rust_arg']] = sname

    # Return handling
    out_ty = 'u8'
    c_ret_kind = rel['return']['c']
    r_ret_kind = rel['return']['rust_kind']
    is_bool_ret = (rel['return']['rust'] == 'bool' and c_ret_kind in {'i32', 'u32', 'u8'})
    if c_ret_kind != 'void':
        out_ty = 'u8' if is_bool_ret else c_ret_kind

    c_call = f'{c["name"]}(' + ', '.join(ca[p['name']] for p in c['params']) + ')'
    if c_ret_kind == 'void':
        c_stmt = f'{c_call}; uint8_t _ans = 0;'
    elif is_bool_ret:
        c_stmt = f'uint8_t _ans = ({c_call}) ? 1u : 0u;'
    else:
        c_stmt = f'{C_CANONICAL[out_ty]} _ans = ({C_CANONICAL[out_ty]})({c_call});'

    target = r['qualified_name'] if r.get('scope_kinds') == ['impl'] else r['name']
    r_call = f'{target}(' + ', '.join(ra[p['name']] for p in rr['params']) + ')'
    if r_ret_kind == 'fixed_arr' and ret_arr_name:
        r_stmt = f'let {ret_arr_name} = {r_call}; let _ans: u8 = 0u8;'
    elif r_ret_kind == 'record' and ret_rec_name:
        r_stmt = f'let {ret_rec_name} = {r_call}; let _ans: u8 = 0u8;'
    elif r_ret_kind == 'void':
        r_stmt = f'{r_call}; let _ans: u8 = 0u8;'
    elif is_bool_ret:
        r_stmt = f'let _ans: u8 = if {r_call} {{ 1u8 }} else {{ 0u8 }};'
    else:
        r_stmt = f'let _ans: {out_ty} = ({r_call}) as {out_ty};'

    ctext = (
        '\n'.join(c_lines) + '\n'
        + f'{C_CANONICAL[out_ty]} automatch_entry(uint8_t *logical) {{\n'
        + '\n'.join('    ' + l for l in c_body) + '\n'
        + f'    {c_stmt}\n'
        + '\n'.join('    ' + l for l in c_final) + '\n'
        + '    return _ans;\n}\n'
    )
    rtext = (
        'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n'
        + '#[no_mangle]\n'
        + f'pub extern "C" fn automatch_entry(logical: *mut u8) -> {out_ty} {{\n'
        + f'    let _bytes: &mut [u8] = unsafe {{ core::slice::from_raw_parts_mut(logical, {total}) }};\n'
        + '\n'.join('    ' + l for l in r_init) + '\n'
        + f'    {r_stmt}\n'
        + '\n'.join('    ' + l for l in r_final) + '\n'
        + '    _ans\n}\n}\n'
    )
    return ctext, rtext, {
        'inputs': ['ptr'],
        'output': out_ty,
        'allocations': list(topo['allocations']),
        'pointer_map': list(topo['pointer_map']),
        'byte_constraints': [],
        'loop_bound': rel['loop_bound'],
    }
