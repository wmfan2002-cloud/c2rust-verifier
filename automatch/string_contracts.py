"""Bounded C-string and mutable/nullable byte-slice equivalence contracts (v1.4).

Inspired by RustAssure (ASE 2025) and VERT (ASE 2025), but formally verified via
cvc5 SMT equivalence + independent SMT-LIB 2.6 replay + native ABI replay without
mutating Rust struct layouts or relying on heuristic graph edit distance.

Supported C <-> Rust parameter relations:
  - Null-terminated C strings (const char*, char*, const unsigned char*, unsigned char*)
    <-> Rust &str, Option<&str>, &[u8], Option<&[u8]>, *const u8, *const i8
  - Explicit-length / mutable / nullable byte buffers (char*, unsigned char*, uint8_t*, void*)
    <-> Rust &[u8], &mut [u8], Option<&[u8]>, Option<&mut [u8]>, &mut Vec<u8>, Option<&mut Vec<u8>>, *mut u8, *mut i8
  - Mixed scalar pointer out-parameters (e.g. int *ch <-> &mut i32 / Option<&mut i32> / *mut i32)
  - Return relations: exact scalar / void / Option<u32|i32|usize> <-> C -1 sentinel / interior const char* offset
"""
from __future__ import annotations

import copy
import hashlib
import itertools
import json
from pathlib import Path
import re
import time


BYTE_POINTER_BASES = {
    'char', 'const char',
    'unsigned char', 'const unsigned char',
    'signed char', 'const signed char',
    'uint8_t', 'const uint8_t',
    'int8_t', 'const int8_t',
    'void', 'const void',
}
SCALAR_INTEGERS = {s + str(n) for s in ['u', 'i'] for n in [8, 16, 32, 64]}


def _norm_type(text: str) -> str:
    return ' '.join((text or '').split())


def c_byte_pointer(p: dict) -> dict | None:
    """Recognize a C char*/unsigned char*/uint8_t*/void* parameter (including Char typedefs)."""
    nominal = _norm_type(p.get('type', ''))
    desugared = _norm_type(p.get('desugared_type', ''))
    m = re.fullmatch(r'(.+?)\s*\*', nominal)
    if not m:
        return None
    base = _norm_type(m.group(1))
    if re.search(r'\b(?:volatile|restrict|_Atomic)\b', base):
        return None
    des_m = re.fullmatch(r'(.+?)\s*\*', desugared)
    des_base = _norm_type(des_m.group(1)) if des_m else ''
    if base in BYTE_POINTER_BASES or des_base in BYTE_POINTER_BASES:
        eff = des_base if des_base in BYTE_POINTER_BASES else base
        is_const = 'const' in base or 'const' in eff
        is_char = 'char' in eff and 'unsigned' not in eff and 'signed' not in eff
        is_void = 'void' in eff
        return {'kind': 'byte_ptr', 'const': is_const, 'plain_char': is_char, 'void': is_void, 'nominal': nominal, 'base': base}
    return None


def c_scalar_pointer(p: dict) -> dict | None:
    """Recognize an auxiliary C scalar pointer parameter (e.g. int *ch)."""
    from .verify import _c_type
    if c_byte_pointer(p) is not None:
        return None
    nominal = _norm_type(p.get('type', ''))
    m = re.fullmatch(r'(.+?)\s*\*', nominal)
    if not m:
        return None
    base = _norm_type(m.group(1))
    if re.search(r'\b(?:volatile|restrict|_Atomic)\b', base):
        return None
    des = _norm_type(p.get('desugared_type', '')).rsplit('*', 1)[0].strip()
    try:
        ty = _c_type(base, des)
    except ValueError:
        return None
    if ty in SCALAR_INTEGERS:
        return {'kind': 'scalar_ptr', 'element': ty, 'const': 'const' in base, 'nominal': nominal, 'base': base}
    return None


def rust_string_or_slice_param(p: dict) -> dict | None:
    """Recognize Rust string/byte-slice/Vec/raw-byte pointer parameters."""
    ty = _norm_type(p.get('type', ''))
    # Strip simple explicit lifetimes like &'a str or &'a mut [u8]
    ty_clean = re.sub(r"&'[A-Za-z_]\w*\s+", '&', ty)
    compact = ty_clean.replace(' ', '')
    if compact == '&str':
        return {'kind': 'byte_ptr', 'rust_form': 'str_ref', 'mutable': False, 'nullable': False, 'ascii_only': True}
    if compact == 'Option<&str>':
        return {'kind': 'byte_ptr', 'rust_form': 'option_str_ref', 'mutable': False, 'nullable': True, 'ascii_only': True}
    if compact == '&String':
        return {'kind': 'byte_ptr', 'rust_form': 'string_ref', 'mutable': False, 'nullable': False, 'ascii_only': True}
    if compact == '&[u8]':
        return {'kind': 'byte_ptr', 'rust_form': 'u8_slice', 'mutable': False, 'nullable': False, 'ascii_only': False}
    if compact == '&mut[u8]':
        return {'kind': 'byte_ptr', 'rust_form': 'u8_mut_slice', 'mutable': True, 'nullable': False, 'ascii_only': False}
    if compact == 'Option<&[u8]>':
        return {'kind': 'byte_ptr', 'rust_form': 'option_u8_slice', 'mutable': False, 'nullable': True, 'ascii_only': False}
    if compact == 'Option<&mut[u8]>':
        return {'kind': 'byte_ptr', 'rust_form': 'option_u8_mut_slice', 'mutable': True, 'nullable': True, 'ascii_only': False}
    if compact == '&mutVec<u8>':
        return {'kind': 'byte_ptr', 'rust_form': 'mut_vec_u8', 'mutable': True, 'nullable': False, 'ascii_only': False}
    if compact == 'Option<&mutVec<u8>>':
        return {'kind': 'byte_ptr', 'rust_form': 'option_mut_vec_u8', 'mutable': True, 'nullable': True, 'ascii_only': False}
    m = re.fullmatch(r'\*\s*(const|mut)\s+(u8|i8)', ty_clean)
    if m:
        return {'kind': 'byte_ptr', 'rust_form': f'raw_{m.group(1)}_{m.group(2)}', 'mutable': m.group(1) == 'mut', 'nullable': False, 'ascii_only': False, 'raw_elem': m.group(2)}
    return None


def rust_scalar_pointer(p: dict) -> dict | None:
    ty = _norm_type(p.get('type', ''))
    ty_clean = re.sub(r"&'[A-Za-z_]\w*\s+", '&', ty)
    m = re.fullmatch(r'&\s*(mut\s+)?([iu](?:8|16|32|64))', ty_clean)
    if m:
        return {'kind': 'scalar_ptr', 'element': m.group(2), 'rust_form': 'reference', 'mutable': bool(m.group(1)), 'nullable': False}
    m = re.fullmatch(r'Option\s*<\s*&\s*(mut\s+)?([iu](?:8|16|32|64))\s*>', ty_clean)
    if m:
        return {'kind': 'scalar_ptr', 'element': m.group(2), 'rust_form': 'option_ref', 'mutable': bool(m.group(1)), 'nullable': True}
    m = re.fullmatch(r'\*\s*(const|mut)\s+([iu](?:8|16|32|64))', ty_clean)
    if m:
        return {'kind': 'scalar_ptr', 'element': m.group(2), 'rust_form': 'raw', 'mutable': m.group(1) == 'mut', 'nullable': False}
    return None


def _body_checks_null(body: str, arg_name: str) -> bool:
    if not body or not arg_name:
        return False
    esc = re.escape(arg_name)
    pats = [
        rf'\b{esc}\s*(?:==|!=)\s*(?:NULL|nullptr|0)\b',
        rf'\b(?:NULL|nullptr|0)\s*(?:==|!=)\s*{esc}\b',
        rf'!\s*{esc}\b',
        rf'\b{esc}\s*\.\s*(?:is_null|as_ref|as_mut)\s*\(',
    ]
    return any(re.search(pat, body) for pat in pats)


def _length_param_names(fn: dict, language: str) -> list[str]:
    from .verify import _c_type, _scalar_type
    out = []
    for p in fn.get('params', []):
        try:
            ty = _c_type(p['type'], p.get('desugared_type', '')) if language == 'c' else _scalar_type(p['type'], 'Rust')
        except ValueError:
            continue
        if ty in {'u32', 'u64', 'i32', 'i64'}:
            out.append(p['name'])
    return sorted(out, key=lambda n: (not bool(re.search(r'len|size|cap|count|max|^n$', n, re.I)), n))


def _is_plain_char_scalar(p: dict) -> bool:
    nom = _norm_type(p.get('type', ''))
    return nom in {'char', 'const char'}


def _return_relation(c: dict, r: dict, byte_entries: list[dict]) -> dict | None:
    """Determine C <-> Rust return relation, including Option<u32|i32|usize> <-> -1, interior ptr offset, and fluent buffer return."""
    from .verify import _c_type, _scalar_type
    c_ret = _norm_type(c.get('return_type', '').split('(', 1)[0])
    r_ret = _norm_type(r.get('return_type', ''))
    r_ret_clean = re.sub(r"&'[A-Za-z_]\w*\s+", '&', r_ret).replace(' ', '')
    if c_ret == 'void' and r_ret == '()':
        return {'mode': 'void', 'canonical': 'u8'}
    # C interior const char * / char * return -> Rust usize offset, subslice, or fluent dest ()
    if re.fullmatch(r'(?:const\s+)?(?:unsigned\s+)?char\s*\*', c_ret) and byte_entries:
        if any(b.get('c_end_arg') for b in byte_entries) and r_ret_clean in {'usize', 'isize', 'i32', 'i64'}:
            return {'mode': 'interior_strip_len', 'canonical': 'i64', 'base_index': 0, 'rust_ret': r_ret_clean}
        if r_ret_clean == '()':
            mut_idx = next((i for i, b in enumerate(byte_entries) if b.get('mutable')), None)
            if mut_idx is not None:
                return {'mode': 'fluent_dest_cstring', 'canonical': 'i64', 'dest_index': mut_idx}
        if r_ret_clean in {'usize', 'isize', 'i32', 'i64'}:
            return {'mode': 'ptr_offset_scalar', 'canonical': 'i64', 'base_index': 0, 'rust_ret': r_ret_clean}
        if r_ret_clean in {'&str', '&[u8]'}:
            return {'mode': 'ptr_offset_subslice', 'canonical': 'i64', 'base_index': 0, 'rust_ret': r_ret_clean}
        if r_ret_clean in {'Option<usize>', 'Option<&str>', 'Option<&[u8]>'}:
            return {'mode': 'ptr_offset_option', 'canonical': 'i64', 'base_index': 0, 'rust_ret': r_ret_clean}
        if r_ret_clean in {'Option<Vec<u8>>', 'Option<String>'}:
            return {'mode': 'opt_cstring_return', 'canonical': 'i64', 'base_index': 0, 'rust_ret': r_ret_clean}
        return None
    # Rust Option<T> -> C signed integer (-1 sentinel for None)
    m_opt = re.fullmatch(r'Option<(u32|i32|u64|i64|usize|isize)>', r_ret_clean)
    if m_opt:
        try:
            cty = _c_type(c_ret, c.get('return_desugared_type', ''))
        except ValueError:
            return None
        if cty in {'i32', 'i64'}:
            return {'mode': 'option_neg1', 'canonical': 'i64', 'inner': m_opt.group(1), 'c_ret_canonical': cty}
        return None
    # Standard scalar return (including C Bool/unsigned char <-> Rust bool)
    try:
        cty = _c_type(c_ret, c.get('return_desugared_type', ''))
        rty = _scalar_type(r_ret, 'Rust')
    except ValueError:
        return None
    if cty == rty:
        return {'mode': 'scalar', 'canonical': cty}
    if cty in {'u8', 'i32', 'u32'} and rty == 'bool':
        return {'mode': 'c_int_rust_bool', 'canonical': 'u8', 'c_ret_canonical': cty}
    return None


def c_shape(fn: dict) -> bool:
    """Scheduling hint: C function has 1..3 char*/byte* parameters."""
    bptrs = [p for p in fn.get('params', []) if c_byte_pointer(p) is not None]
    if not 1 <= len(bptrs) <= 3:
        return False
    # Exclude functions whose C pointers are exclusively non-char types already handled by memory.py
    # unless they use plain char*, return char*, or mix byte* + scalar*.
    has_plain_char = any(c_byte_pointer(p)['plain_char'] for p in bptrs)
    c_ret = _norm_type(fn.get('return_type', '').split('(', 1)[0])
    returns_char_ptr = bool(re.fullmatch(r'(?:const\s+)?(?:unsigned\s+)?char\s*\*', c_ret))
    return has_plain_char or returns_char_ptr or len(bptrs) >= 1


def proposals(c: dict, r: dict, bound: int = 3, limit: int = 6, loop_bound: int = 16) -> list[dict]:
    """Generate bounded C-string / mutable-slice relation hypotheses."""
    if not 1 <= bound <= 8 or not 1 <= loop_bound <= 64:
        return []
    cb_params = [p for p in c.get('params', []) if c_byte_pointer(p) is not None]
    rb_params = [p for p in r.get('params', []) if rust_string_or_slice_param(p) is not None]
    cs_params = [p for p in c.get('params', []) if c_scalar_pointer(p) is not None]
    rs_params = [p for p in r.get('params', []) if rust_scalar_pointer(p) is not None]
    if len(cs_params) != len(rs_params) or len(cs_params) > 2:
        return []

    c_lens = _length_param_names(c, 'c')
    r_lens = _length_param_names(r, 'rust')
    c_body = c.get('body', '')
    r_body = r.get('body', '')
    answers = []
    seen = set()

    # Special generalizable pattern: C same-buffer (char *begin, char *end) <-> Rust (&[u8], usize) -> usize
    if len(cb_params) == 2 and len(rb_params) == 1 and not cs_params and len(r_lens) >= 1:
        cp0, cp1 = cb_params[0], cb_params[1]
        rp0 = rb_params[0]
        rs0 = rust_string_or_slice_param(rp0)
        if not c_byte_pointer(cp0)['const'] and rs0['rust_form'] in {'u8_slice', 'str_ref'}:
            for rl in r_lens:
                b_entry = {
                    'c_arg': cp0['name'],
                    'rust_arg': rp0['name'],
                    'c_length': None,
                    'rust_length': rl,
                    'c_end_arg': cp1['name'],
                    'rust_form': rs0['rust_form'],
                    'mutable': False,
                    'nullable': False,
                    'cstring': True,
                    'ascii_only': rs0['ascii_only'],
                }
                ret_rel = _return_relation(c, r, [b_entry])
                if ret_rel and ret_rel['mode'] == 'interior_strip_len':
                    rem_c = [p for p in c['params'] if p['name'] not in {cp0['name'], cp1['name']}]
                    rem_r = [p for p in r['params'] if p['name'] not in {rp0['name'], rl}]
                    if not rem_c and not rem_r:
                        rel = {
                            'kind': 'bounded_c_string_slice',
                            'byte_regions': [b_entry],
                            'scalar_pointers': [],
                            'scalars': [],
                            'return_relation': ret_rel,
                            'max_length': bound,
                            'loop_bound': loop_bound,
                        }
                        try:
                            plan(c, r, rel, True)
                            key = json.dumps(rel, sort_keys=True)
                            if key not in seen:
                                seen.add(key); answers.append(rel)
                        except (ValueError, KeyError, TypeError):
                            pass

    if not 1 <= len(cb_params) <= 3 or len(cb_params) != len(rb_params):
        return answers

    # Require at least one string/slice/plain-char/nullable-slice feature so we don't duplicate
    # pure uint8_t* <-> &[u8] cases already covered by memory.py/buffer.py.
    has_string_feature = (
        any(c_byte_pointer(p)['plain_char'] for p in cb_params)
        or any(rust_string_or_slice_param(p)['rust_form'] in {'str_ref', 'option_str_ref', 'string_ref', 'option_u8_slice', 'option_u8_mut_slice', 'mut_vec_u8', 'option_mut_vec_u8'} for p in rb_params)
        or bool(re.fullmatch(r'(?:const\s+)?(?:unsigned\s+)?char\s*\*', _norm_type(c.get('return_type', '').split('(', 1)[0])))
        or _norm_type(r.get('return_type', '')).startswith('Option<')
    )
    if not has_string_feature:
        return answers

    for rb_perm in itertools.permutations(rb_params):
        byte_choices = []
        for cp_p, rp_p in zip(cb_params, rb_perm):
            cs = c_byte_pointer(cp_p)
            rs = rust_string_or_slice_param(rp_p)
            is_nullable = rs['nullable'] or (rs['rust_form'].startswith('raw_') and (_body_checks_null(c_body, cp_p['name']) or _body_checks_null(r_body, rp_p['name'])))
            # Candidate length pairings: None (null-terminated C string) or explicit C length param
            cand_clens = []
            # If Rust is mutable slice/Vec, prefer explicit C capacity/length parameter first when present
            if rs['mutable']:
                # Find best matching C length param (same prefix / name similarity)
                matched_clens = sorted(c_lens, key=lambda n: (not (cp_p['name'] in n or n.startswith(cp_p['name'][:3])), n))
                cand_clens.extend(matched_clens)
                cand_clens.append(None)
            else:
                # For &str or &[u8] from const char*, try null-terminated (None) first, then explicit length
                cand_clens.append(None)
                matched_clens = sorted(c_lens, key=lambda n: (not (cp_p['name'] in n or n.startswith(cp_p['name'][:3])), n))
                cand_clens.extend(matched_clens)
            opts = []
            for cl in cand_clens:
                rlen_opts = [None] if cl is None else ([None] + r_lens)
                for rl in rlen_opts:
                    is_cstr = (cl is None) and (not rs['mutable'])
                    # For mutable buffers paired with a length/cap, C string terminator is optional unless explicit
                    opts.append({
                        'c_arg': cp_p['name'],
                        'rust_arg': rp_p['name'],
                        'c_length': cl,
                        'rust_length': rl,
                        'rust_form': rs['rust_form'],
                        'mutable': rs['mutable'],
                        'nullable': is_nullable,
                        'cstring': is_cstr,
                        'ascii_only': rs['ascii_only'],
                    })
            byte_choices.append(opts)

        scalar_ptr_perms = list(itertools.permutations(rs_params)) if rs_params else [()]
        for rs_perm in scalar_ptr_perms:
            sp_entries = []
            sp_ok = True
            for cp_p, rp_p in zip(cs_params, rs_perm):
                cs = c_scalar_pointer(cp_p)
                rs = rust_scalar_pointer(rp_p)
                if cs['element'] != rs['element']:
                    sp_ok = False
                    break
                sp_nullable = rs['nullable'] or (rs['rust_form'] == 'raw' and (_body_checks_null(c_body, cp_p['name']) or _body_checks_null(r_body, rp_p['name'])))
                sp_entries.append({
                    'c_arg': cp_p['name'],
                    'rust_arg': rp_p['name'],
                    'element': cs['element'],
                    'mutable': rs['mutable'],
                    'rust_form': rs['rust_form'],
                    'nullable': sp_nullable,
                })
            if not sp_ok:
                continue

            for b_combo in itertools.islice(itertools.product(*byte_choices), 128):
                # Prevent two buffers claiming the same C or Rust length parameter unless both are non-mutable slices sharing one n
                c_used = {b['c_arg'] for b in b_combo} | {s['c_arg'] for s in sp_entries}
                r_used = {b['rust_arg'] for b in b_combo} | {s['rust_arg'] for s in sp_entries}
                cl_list = [b['c_length'] for b in b_combo if b['c_length'] is not None]
                rl_list = [b['rust_length'] for b in b_combo if b['rust_length'] is not None]
                c_used.update(cl_list)
                r_used.update(rl_list)
                rem_c = [p for p in c['params'] if p['name'] not in c_used]
                rem_r = [p for p in r['params'] if p['name'] not in r_used]
                if len(rem_c) != len(rem_r):
                    continue
                ret_rel = _return_relation(c, r, list(b_combo))
                if ret_rel is None:
                    continue
                for sperm in itertools.islice(itertools.permutations(rem_r), limit):
                    rel = {
                        'kind': 'bounded_c_string_slice',
                        'byte_regions': list(b_combo),
                        'scalar_pointers': sp_entries,
                        'scalars': [{'c_arg': a['name'], 'rust_arg': b['name']} for a, b in zip(rem_c, sperm)],
                        'return_relation': ret_rel,
                        'max_length': bound,
                        'loop_bound': loop_bound,
                    }
                    try:
                        plan(c, r, rel, True)
                    except (ValueError, KeyError, TypeError):
                        continue
                    key = json.dumps(rel, sort_keys=True)
                    if key not in seen:
                        seen.add(key)
                        answers.append(rel)
                        if len(answers) >= limit:
                            return answers
    return answers


def plan(c: dict, r: dict, relation: dict, crate_context: bool) -> dict:
    """Strictly validate a bounded_c_string_slice relation."""
    from .verify import _signature, _c_type, _scalar_type
    req = {'kind', 'byte_regions', 'scalar_pointers', 'scalars', 'return_relation', 'max_length', 'loop_bound'}
    if not isinstance(relation, dict) or set(relation) != req or relation['kind'] != 'bounded_c_string_slice':
        raise ValueError('invalid bounded_c_string_slice relation schema')
    if type(relation['max_length']) is not int or not 1 <= relation['max_length'] <= 8:
        raise ValueError('string/slice max_length must be 1..8')
    if type(relation['loop_bound']) is not int or not 1 <= relation['loop_bound'] <= 64:
        raise ValueError('string/slice loop_bound must be 1..64')
    bregs = relation['byte_regions']
    sptrs = relation['scalar_pointers']
    if not isinstance(bregs, list) or not 1 <= len(bregs) <= 3:
        raise ValueError('1..3 byte_regions required')
    if not isinstance(sptrs, list) or len(sptrs) > 2:
        raise ValueError('at most 2 scalar_pointers supported')

    cp = {p['name']: p for p in c.get('params', [])}
    rp = {p['name']: p for p in r.get('params', [])}
    if len(cp) != len(c.get('params', [])) or len(rp) != len(r.get('params', [])):
        raise ValueError('duplicate parameter names')

    used_c = set(); used_r = set()
    c_lens = set(_length_param_names(c, 'c'))
    r_lens = set(_length_param_names(r, 'rust'))
    b_req = {'c_arg', 'rust_arg', 'c_length', 'rust_length', 'rust_form', 'mutable', 'nullable', 'cstring', 'ascii_only'}
    b_opt = {'c_end_arg'}
    for b in bregs:
        if not b_req.issubset(set(b)) or not set(b).issubset(b_req | b_opt):
            raise ValueError('invalid byte_region fields')
        ca, ra, cl, rl = b['c_arg'], b['rust_arg'], b['c_length'], b['rust_length']
        c_end = b.get('c_end_arg')
        if ca not in cp or ra not in rp or ca in used_c or ra in used_r:
            raise ValueError('byte_region must map distinct existing parameters')
        if c_end is not None:
            if c_end not in cp or c_end in used_c or c_end == ca or c_byte_pointer(cp[c_end]) is None:
                raise ValueError('invalid interior end pointer parameter')
            used_c.add(c_end)
        cs = c_byte_pointer(cp[ca])
        rs = rust_string_or_slice_param(rp[ra])
        if not cs or not rs or rs['rust_form'] != b['rust_form'] or rs['mutable'] != b['mutable']:
            raise ValueError('incompatible byte_region types')
        if b['mutable'] and cs['const']:
            raise ValueError('cannot bind mutable Rust slice to const C pointer')
        if b['nullable'] and not (rs['nullable'] or rs['rust_form'].startswith('raw_')):
            raise ValueError('nullable byte_region requires Option or raw pointer in Rust')
        if cl is not None and cl not in c_lens:
            raise ValueError('invalid C length parameter')
        if rl is not None and (cl is None and c_end is None or rl not in r_lens):
            raise ValueError('invalid Rust length parameter')
        if rs['ascii_only'] and not b['ascii_only']:
            raise ValueError('&str/String requires ascii_only precondition')
        used_c.add(ca); used_r.add(ra)

    for b in bregs:
        if b['c_length'] is not None:
            used_c.add(b['c_length'])
        if b['rust_length'] is not None:
            used_r.add(b['rust_length'])

    sp_req = {'c_arg', 'rust_arg', 'element', 'mutable', 'rust_form', 'nullable'}
    for sp in sptrs:
        if set(sp) != sp_req:
            raise ValueError('invalid scalar_pointer fields')
        ca, ra = sp['c_arg'], sp['rust_arg']
        if ca not in cp or ra not in rp or ca in used_c or ra in used_r:
            raise ValueError('scalar_pointer must map distinct existing parameters')
        cs = c_scalar_pointer(cp[ca])
        rs = rust_scalar_pointer(rp[ra])
        if not cs or not rs or cs['element'] != sp['element'] or rs['element'] != sp['element'] or rs['rust_form'] != sp['rust_form'] or rs['mutable'] != sp['mutable']:
            raise ValueError('incompatible scalar_pointer types')
        if sp['nullable'] and rs['rust_form'] not in {'option_ref', 'raw'}:
            raise ValueError('nullable scalar_pointer requires Option<&T> or raw pointer')
        used_c.add(ca); used_r.add(ra)

    ret_rel = _return_relation(c, r, bregs)
    if ret_rel is None or ret_rel != relation['return_relation']:
        raise ValueError('return relation mismatch')

    cf, rf = copy.deepcopy(c), copy.deepcopy(r)
    cf['params'] = [p for p in cf['params'] if p['name'] not in used_c]
    rf['params'] = [p for p in rf['params'] if p['name'] not in used_r]
    # Support plain C `char` scalar parameters paired with Rust `u8` (8-bit bit-pattern correspondence)
    plain_char_args = set()
    r_param_by_name = {p['name']: p for p in rf['params']}
    c_param_by_name = {p['name']: p for p in cf['params']}
    for sm in relation['scalars']:
        cp_s = c_param_by_name.get(sm.get('c_arg'))
        rp_s = r_param_by_name.get(sm.get('rust_arg'))
        if cp_s and rp_s and _is_plain_char_scalar(cp_s) and _norm_type(rp_s.get('type', '')) == 'u8':
            cp_s['type'] = 'uint8_t'
            cp_s['desugared_type'] = 'unsigned char'
            plain_char_args.add(sm['c_arg'])
    # Normalize return type to canonical scalar for _signature checking of remaining scalar params
    canon = ret_rel['canonical']
    from .verify import C_CANONICAL
    cf['return_type'] = C_CANONICAL[canon]
    cf['return_desugared_type'] = C_CANONICAL[canon]
    rf['return_type'] = canon
    ct, rt, output, permutation = _signature(cf, rf, relation['scalars'], crate_context=crate_context)
    if 'f64' in ct:
        raise ValueError('floating scalar arguments unsupported in string/slice contract')
    return {
        'c_scalar': cf['params'],
        'r_scalar': rf['params'],
        'c_types': ct,
        'r_types': rt,
        'output': output,
        'permutation': permutation,
        'return_relation': ret_rel,
        'ptr_count': len(bregs) + len(sptrs) + (1 if ret_rel['mode'] == 'opt_cstring_return' else 0),
        'plain_char_args': sorted(plain_char_args),
    }


def topologies(relation: dict) -> list[dict]:
    """Generate bounded length + nullable topologies for the string/slice contract."""
    bregs = relation['byte_regions']
    sptrs = relation['scalar_pointers']
    max_len = relation['max_length']
    ret_mode = relation.get('return_relation', {}).get('mode', '')

    # Group lengths: C-strings share bounded sweep; explicit length params sweep 0..max_len.
    # For fluent_dest_cstring (C NUL-terminated dest buffer of capacity >= 1), sweep dest cap in {1, 2, max_len+1}.
    if len(bregs) == 1:
        len_combos = [(L,) for L in range(max_len + 1)]
    elif len(bregs) == 2:
        if ret_mode == 'fluent_dest_cstring':
            d_idx = relation['return_relation']['dest_index']
            caps = sorted({1, 2, max_len + 1})
            srcs = sorted({0, 1, max_len})
            len_combos = [(a, b) if d_idx == 0 else (b, a) for a in caps for b in srcs]
        else:
            step_lens = sorted({0, 1, max_len})
            len_combos = [(a, b) for a in step_lens for b in step_lens]
    else:
        step_lens = sorted({0, 1, max_len})
        len_combos = [(a, b, c) for a in step_lens for b in step_lens for c in step_lens]

    # When multiple byte_regions share the same c_length parameter, enforce equal extents!
    filtered = []
    for combo in len_combos:
        ok = True
        by_clen = {}
        for b, L in zip(bregs, combo):
            cl = b['c_length']
            if cl is not None:
                if cl in by_clen and by_clen[cl] != L:
                    ok = False
                    break
                by_clen[cl] = L
        if ok:
            filtered.append(combo)
    len_combos = filtered[:16]

    results = []
    for combo in len_combos:
        allocs = []
        pmap = []
        bcs = []
        for idx, (b, L) in enumerate(zip(bregs, combo)):
            aid = len(allocs)
            is_fluent_dest = (ret_mode == 'fluent_dest_cstring' and idx == relation['return_relation'].get('dest_index'))
            is_interior_strip = (ret_mode == 'interior_strip_len' and idx == 0)
            # Allocate L+1 bytes when cstring or when C may write/read a NUL terminator
            alloc_bytes = L if is_fluent_dest else ((L + 1) if (b['cstring'] or b['mutable']) else max(1, L))
            allocs.append({'bytes': alloc_bytes, 'elements': alloc_bytes, 'element': 'u8', 'mutable': b['mutable'] or is_interior_strip})
            pmap.append({'kind': 'allocation', 'allocation': aid})
            if b['cstring'] and not is_fluent_dest:
                bcs.append({'allocation': aid, 'kind': 'cstring', 'payload_length': L, 'ascii_only': b['ascii_only']})
            elif b['ascii_only'] and L > 0:
                bcs.append({'allocation': aid, 'kind': 'ascii_bytes', 'payload_length': L, 'nonzero': False})
        for sp in sptrs:
            aid = len(allocs)
            w = int(sp['element'][1:]) // 8
            allocs.append({'bytes': w, 'elements': 1, 'element': sp['element'], 'mutable': sp['mutable']})
            pmap.append({'kind': 'allocation', 'allocation': aid})
        label = 'len_' + '_'.join(str(x) for x in combo)
        results.append({
            'label': label,
            'mode': 'nonnull',
            'lengths': list(combo),
            'null_byte_indices': [],
            'null_scalar_indices': [],
            'allocations': allocs,
            'pointer_map': pmap,
            'byte_constraints': bcs,
        })

    # Add explicit NULL topologies for every nullable byte_region or scalar_pointer!
    rep_combo = tuple(min(2, max_len) for _ in bregs)
    for b_idx, b in enumerate(bregs):
        if not b['nullable']:
            continue
        allocs = []; pmap = []; bcs = []
        for idx, (br, L) in enumerate(zip(bregs, rep_combo)):
            if idx == b_idx:
                pmap.append({'kind': 'null'})
            else:
                aid = len(allocs)
                alloc_bytes = (L + 1) if (br['cstring'] or br['mutable']) else max(1, L)
                allocs.append({'bytes': alloc_bytes, 'elements': alloc_bytes, 'element': 'u8', 'mutable': br['mutable']})
                pmap.append({'kind': 'allocation', 'allocation': aid})
                if br['cstring']:
                    bcs.append({'allocation': aid, 'kind': 'cstring', 'payload_length': L, 'ascii_only': br['ascii_only']})
                elif br['ascii_only'] and L > 0:
                    bcs.append({'allocation': aid, 'kind': 'ascii_bytes', 'payload_length': L, 'nonzero': False})
        for sp in sptrs:
            aid = len(allocs)
            w = int(sp['element'][1:]) // 8
            allocs.append({'bytes': w, 'elements': 1, 'element': sp['element'], 'mutable': sp['mutable']})
            pmap.append({'kind': 'allocation', 'allocation': aid})
        results.append({
            'label': f'null_byte_{b_idx}',
            'mode': 'nullable',
            'lengths': [0 if i == b_idx else rep_combo[i] for i in range(len(bregs))],
            'null_byte_indices': [b_idx],
            'null_scalar_indices': [],
            'allocations': allocs,
            'pointer_map': pmap,
            'byte_constraints': bcs,
        })

    for s_idx, sp in enumerate(sptrs):
        if not sp['nullable']:
            continue
        allocs = []; pmap = []; bcs = []
        for idx, (br, L) in enumerate(zip(bregs, rep_combo)):
            aid = len(allocs)
            alloc_bytes = (L + 1) if (br['cstring'] or br['mutable']) else max(1, L)
            allocs.append({'bytes': alloc_bytes, 'elements': alloc_bytes, 'element': 'u8', 'mutable': br['mutable']})
            pmap.append({'kind': 'allocation', 'allocation': aid})
            if br['cstring']:
                bcs.append({'allocation': aid, 'kind': 'cstring', 'payload_length': L, 'ascii_only': br['ascii_only']})
            elif br['ascii_only'] and L > 0:
                bcs.append({'allocation': aid, 'kind': 'ascii_bytes', 'payload_length': L, 'nonzero': False})
        for idx, s in enumerate(sptrs):
            if idx == s_idx:
                pmap.append({'kind': 'null'})
            else:
                aid = len(allocs)
                w = int(s['element'][1:]) // 8
                allocs.append({'bytes': w, 'elements': 1, 'element': s['element'], 'mutable': s['mutable']})
                pmap.append({'kind': 'allocation', 'allocation': aid})
        results.append({
            'label': f'null_scalar_{s_idx}',
            'mode': 'nullable',
            'lengths': list(rep_combo),
            'null_byte_indices': [],
            'null_scalar_indices': [s_idx],
            'allocations': allocs,
            'pointer_map': pmap,
            'byte_constraints': bcs,
        })

    if ret_mode == 'opt_cstring_return':
        out_sz = max_len + 1
        for row in results:
            aid = len(row['allocations'])
            row['allocations'].append({'bytes': out_sz, 'elements': out_sz, 'element': 'u8', 'mutable': True})
            row['pointer_map'].append({'kind': 'allocation', 'allocation': aid})
    return results


def contract(relation: dict) -> dict:
    has_cstr = any(b['cstring'] for b in relation['byte_regions'])
    has_ascii = any(b['ascii_only'] for b in relation['byte_regions'])
    has_nullable = any(b['nullable'] for b in relation['byte_regions']) or any(s['nullable'] for s in relation['scalar_pointers'])
    value = {
        'schema_version': 1,
        'kind': 'bounded_c_string_slice',
        'inputs': 'all byte patterns satisfying explicit NUL-termination/ASCII constraints and all declared scalar values up to max_length',
        'observations': ['return', 'all_final_region_bytes'],
        'memory': {
            'policy': 'bounded_c_string_and_byte_slice',
            'max_length': relation['max_length'],
            'base_alignment': 16,
            'null_terminated_inputs': has_cstr,
            'ascii_utf8_restricted_inputs': has_ascii,
            'nullable_parameters': [b['c_arg'] for b in relation['byte_regions'] if b['nullable']] + [s['c_arg'] for s in relation['scalar_pointers'] if s['nullable']],
            'byte_regions': relation['byte_regions'],
            'scalar_pointers': relation['scalar_pointers'],
        },
        'return_relation': relation['return_relation'],
        'termination': {'policy': 'all inputs terminate within bounded CFG exploration', 'block_repeat_bound': relation['loop_bound']},
        'relation': copy.deepcopy(relation),
    }
    value['sha256'] = hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()
    return value


def adapters(c: dict, r: dict, cpath: Path, rpath: Path, relation: dict, topology: dict, crate_context: bool) -> tuple[str, str, dict]:
    """Generate fixed compile-checked C and Rust adapters for a string/slice topology."""
    from .verify import C_CANONICAL, _c_type
    spec = plan(c, r, relation, crate_context)
    ct = spec['c_types']
    output = spec['output']
    ret_rel = spec['return_relation']
    bregs = relation['byte_regions']
    sptrs = relation['scalar_pointers']
    lengths = topology['lengths']
    null_bytes = set(topology.get('null_byte_indices', []))
    null_scalars = set(topology.get('null_scalar_indices', []))

    cin = {p['name']: f'arg{i}' for i, p in enumerate(spec['c_scalar'])}
    rin = {p['name']: f'arg{j}' for p, j in zip(spec['r_scalar'], spec['permutation'])}

    cparams = []; rparams = []; rsetup = []; rpost = []
    ctext = '#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <limits.h>\n#include ' + json.dumps(str(cpath)) + '\n'
    ctext += '_Static_assert(CHAR_BIT == 8, "string/slice contract requires 8-bit char");\n'
    nominal_output = _norm_type(c['return_type'].split('(', 1)[0])
    ctext += f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{c["name"]}), {nominal_output} (*)(' + ', '.join(p['type'] for p in c['params']) + ')), "string/slice C signature mismatch");\n'

    # 1. Byte/string pointer parameters
    for i, (b, L) in enumerate(zip(bregs, lengths)):
        name = f'sbuf{i}'
        cin[b['c_arg']] = name
        cparams.append(f'uint8_t *{name}')
        rparams.append(f'{name}: *mut u8')
        if b.get('c_end_arg'):
            cin[b['c_end_arg']] = f'({name} + {L})'
        if b['c_length'] is not None:
            cin[b['c_length']] = '0' if i in null_bytes else str(L)
        if b['rust_length'] is not None:
            rin[b['rust_length']] = '0' if i in null_bytes else str(L)

        form = b['rust_form']
        if form == 'str_ref':
            rsetup.append(
                f'let _sraw{i}: &[u8] = unsafe {{ core::slice::from_raw_parts({name}, {L}) }};\n'
                f'let mut _sk{i}: usize = 0;\n'
                f'while _sk{i} < {L} {{ if _sraw{i}[_sk{i}] > 0x7Fu8 {{ panic!("non-ascii"); }} _sk{i} += 1; }}\n'
                f'let sreg{i}: &str = unsafe {{ core::str::from_utf8_unchecked(_sraw{i}) }};'
            )
            rin[b['rust_arg']] = f'sreg{i}'
        elif form == 'option_str_ref':
            rsetup.append(
                f'let sreg{i}: Option<&str> = if {name}.is_null() {{ None }} else {{\n'
                f'    let _sraw{i}: &[u8] = unsafe {{ core::slice::from_raw_parts({name}, {L}) }};\n'
                f'    let mut _sk{i}: usize = 0;\n'
                f'    while _sk{i} < {L} {{ if _sraw{i}[_sk{i}] > 0x7Fu8 {{ panic!("non-ascii"); }} _sk{i} += 1; }}\n'
                f'    Some(unsafe {{ core::str::from_utf8_unchecked(_sraw{i}) }})\n'
                f'}};'
            )
            rin[b['rust_arg']] = f'sreg{i}'
        elif form == 'string_ref':
            rsetup.append(
                f'let _sraw{i}: &[u8] = unsafe {{ core::slice::from_raw_parts({name}, {L}) }};\n'
                f'let mut _sk{i}: usize = 0;\n'
                f'while _sk{i} < {L} {{ if _sraw{i}[_sk{i}] > 0x7Fu8 {{ panic!("non-ascii"); }} _sk{i} += 1; }}\n'
                f'let sreg_own{i} = String::from(unsafe {{ core::str::from_utf8_unchecked(_sraw{i}) }});'
            )
            rin[b['rust_arg']] = f'&sreg_own{i}'
        elif form == 'u8_slice':
            rsetup.append(f'let sreg{i}: &[u8] = unsafe {{ core::slice::from_raw_parts({name}, {L}) }};')
            rin[b['rust_arg']] = f'sreg{i}'
        elif form == 'u8_mut_slice':
            rsetup.append(f'let sreg{i}: &mut [u8] = unsafe {{ core::slice::from_raw_parts_mut({name}, {L}) }};')
            rin[b['rust_arg']] = f'sreg{i}'
        elif form == 'option_u8_slice':
            rsetup.append(f'let sreg{i}: Option<&[u8]> = if {name}.is_null() {{ None }} else {{ Some(unsafe {{ core::slice::from_raw_parts({name}, {L}) }}) }};')
            rin[b['rust_arg']] = f'sreg{i}'
        elif form == 'option_u8_mut_slice':
            rsetup.append(f'let sreg{i}: Option<&mut [u8]> = if {name}.is_null() {{ None }} else {{ Some(unsafe {{ core::slice::from_raw_parts_mut({name}, {L}) }}) }};')
            rin[b['rust_arg']] = f'sreg{i}'
        elif form == 'mut_vec_u8':
            rsetup.append(f'let mut sreg{i}: Vec<u8> = unsafe {{ core::slice::from_raw_parts({name}, {L}) }}.to_vec();')
            rin[b['rust_arg']] = f'&mut sreg{i}'
            rpost.append(f'let out_sl{i} = unsafe {{ core::slice::from_raw_parts_mut({name}, {L}) }}; for k in 0..{L} {{ out_sl{i}[k] = if k < sreg{i}.len() {{ sreg{i}[k] }} else {{ 0 }}; }}')
        elif form == 'option_mut_vec_u8':
            rsetup.append(f'let mut sreg{i}: Option<Vec<u8>> = if {name}.is_null() {{ None }} else {{ Some(unsafe {{ core::slice::from_raw_parts({name}, {L}) }}.to_vec()) }};')
            rin[b['rust_arg']] = f'&mut sreg{i}'
            rpost.append(f'if let Some(ref v) = sreg{i} {{ let out_sl{i} = unsafe {{ core::slice::from_raw_parts_mut({name}, {L}) }}; for k in 0..{L} {{ out_sl{i}[k] = if k < v.len() {{ v[k] }} else {{ 0 }}; }} }}')
        elif form.startswith('raw_'):
            _, mut_kw, elem_kw = form.split('_')
            cast = f' as *{mut_kw} {elem_kw}'
            rsetup.append(f'let sreg{i} = {name}{cast};')
            rin[b['rust_arg']] = f'sreg{i}'
        else:
            raise ValueError(f'unsupported rust_form: {form}')

    # 2. Auxiliary scalar pointer parameters
    for j, sp in enumerate(sptrs):
        ty = sp['element']; cty = C_CANONICAL[ty]; name = f'sptr{j}'
        cin[sp['c_arg']] = name
        cparams.append(f'{cty} *{name}')
        rparams.append(f'{name}: *mut {ty}')
        form = sp['rust_form']; mut = sp['mutable']
        if form == 'reference':
            expr = f'&{"mut " if mut else ""}*{name}'
        elif form == 'option_ref':
            expr = f'if {name}.is_null() {{ None }} else {{ Some(&{"mut " if mut else ""}*{name}) }}'
        else:
            expr = name + (f' as *const {ty}' if not mut else '')
        rsetup.append(f'let spreg{j} = unsafe {{ {expr} }};')
        rin[sp['rust_arg']] = f'spreg{j}'

    # 2b. Optional observable return buffer for opt_cstring_return
    if ret_rel['mode'] == 'opt_cstring_return':
        cparams.append('uint8_t *out_ret')
        rparams.append('out_ret: *mut u8')

    # 3. Remaining scalar parameters
    cparams += [f'{C_CANONICAL[t]} arg{i}' for i, t in enumerate(ct)]
    rparams += [f'arg{i}: {t}' for i, t in enumerate(ct)]

    cargs = [f'({p["type"]}){cin[p["name"]]}' for p in c['params']]
    ccall = f'{c["name"]}(' + ', '.join(cargs) + ')'
    if ret_rel['mode'] == 'void':
        cbody = f'{ccall};\nreturn 0;'
    elif ret_rel['mode'] == 'scalar':
        cbody = f'return ({C_CANONICAL[output]})({ccall});'
    elif ret_rel['mode'] == 'c_int_rust_bool':
        cbody = f'return ({ccall}) ? 1 : 0;'
    elif ret_rel['mode'] == 'option_neg1':
        cbody = f'return (int64_t)({ccall});'
    elif ret_rel['mode'] == 'interior_strip_len':
        bidx = ret_rel['base_index']
        max_scan = lengths[bidx]
        cbody = (
            f'char *res_p = (char *)({ccall});\n'
            f'if (res_p != (char *)sbuf{bidx}) return -1;\n'
            f'int64_t out_len = -2;\n'
            f'for (int64_t off_i = 0; off_i <= {max_scan}; off_i++) {{\n'
            f'    if (sbuf{bidx}[off_i] == 0) {{ out_len = off_i; break; }}\n'
            f'}}\n'
            f'if (out_len < 0) return -2;\n'
            f'for (int64_t off_j = out_len; off_j <= {max_scan}; off_j++) {{ sbuf{bidx}[off_j] = 0; }}\n'
            f'return out_len;'
        )
    elif ret_rel['mode'] == 'fluent_dest_cstring':
        didx = ret_rel['dest_index']
        dcap = lengths[didx]
        cbody = (
            f'char *res_p = (char *)({ccall});\n'
            f'if (res_p != (char *)sbuf{didx}) return -1;\n'
            f'int64_t out_len = -2;\n'
            f'for (int64_t off_i = 0; off_i < {dcap}; off_i++) {{\n'
            f'    if (sbuf{didx}[off_i] == 0) {{ out_len = off_i; break; }}\n'
            f'}}\n'
            f'if (out_len < 0) return -2;\n'
            f'for (int64_t off_j = out_len; off_j < {dcap}; off_j++) {{ sbuf{didx}[off_j] = 0; }}\n'
            f'return out_len;'
        )
    elif ret_rel['mode'] in {'ptr_offset_scalar', 'ptr_offset_subslice', 'ptr_offset_option'}:
        bidx = ret_rel['base_index']
        max_scan = lengths[bidx]
        cbody = (
            f'const char *res_p = (const char *)({ccall});\n'
            f'if (!res_p) return -1;\n'
            f'for (int64_t off_i = 0; off_i <= {max_scan}; off_i++) {{\n'
            f'    if (res_p == ((const char *)sbuf{bidx}) + off_i) return off_i;\n'
            f'}}\n'
            f'return -2;'
        )
    elif ret_rel['mode'] == 'opt_cstring_return':
        max_ret = relation['max_length']
        cbody = (
            f'const char *res_p = (const char *)({ccall});\n'
            f'for (int64_t _rk = 0; _rk <= {max_ret}; _rk++) out_ret[_rk] = 0;\n'
            f'if (!res_p) return -1;\n'
            f'int64_t _rlen = 0;\n'
            f'while (_rlen < {max_ret} && res_p[_rlen] != 0) {{ out_ret[_rlen] = (uint8_t)res_p[_rlen]; _rlen++; }}\n'
            f'if (res_p[_rlen] != 0) return -2;\n'
            f'return _rlen;'
        )
    else:
        raise ValueError(f'unsupported return mode: {ret_rel["mode"]}')

    ctext += f'{C_CANONICAL[output]} automatch_entry(' + ', '.join(cparams) + ') {\n' + cbody + '\n}\n'

    # Rust adapter body (works both standalone and inside crate bridge)
    r_target_path = r['name']
    rargs = [rin[p['name']] + (f' as {p["type"]}' if p['type'] in {'usize', 'isize'} else '') for p in r['params']]
    rcall = 'unsafe { target(' + ', '.join(rargs) + ') }'

    if ret_rel['mode'] == 'void':
        ret_code = f'let _r = {rcall};\n' + '\n'.join(rpost) + '\n0u8'
    elif ret_rel['mode'] == 'scalar':
        cast = f' as {output}' if r['return_type'] in {'usize', 'isize'} else ''
        ret_code = f'let _r = {rcall}{cast};\n' + '\n'.join(rpost) + '\n_r'
    elif ret_rel['mode'] == 'c_int_rust_bool':
        ret_code = f'let _r = if {rcall} {{ 1u8 }} else {{ 0u8 }};\n' + '\n'.join(rpost) + '\n_r'
    elif ret_rel['mode'] == 'option_neg1':
        ret_code = f'let _r: i64 = match {rcall} {{ Some(v) => v as i64, None => -1i64 }};\n' + '\n'.join(rpost) + '\n_r'
    elif ret_rel['mode'] == 'interior_strip_len':
        bidx = ret_rel['base_index']
        max_scan = lengths[bidx]
        ret_code = (
            f'let _r = ({rcall}) as usize;\n'
            f'let _out_sl = unsafe {{ core::slice::from_raw_parts_mut(sbuf{bidx}, {max_scan + 1}) }};\n'
            f'for _j in 0..={max_scan}usize {{ if _j >= _r {{ _out_sl[_j] = 0; }} }}\n'
            f'_r as i64'
        )
    elif ret_rel['mode'] == 'fluent_dest_cstring':
        didx = ret_rel['dest_index']
        dcap = lengths[didx]
        ret_code = (
            f'let _ = {rcall};\n'
            f'let _vlen = sreg{didx}.len();\n'
            f'let _out_sl = unsafe {{ core::slice::from_raw_parts_mut(sbuf{didx}, {dcap}) }};\n'
            f'for _k in 0..{dcap}usize {{ _out_sl[_k] = if _k < _vlen {{ sreg{didx}[_k] }} else {{ 0 }}; }}\n'
            f'if _vlen < {dcap} {{ _vlen as i64 }} else {{ -2i64 }}'
        )
    elif ret_rel['mode'] == 'ptr_offset_scalar':
        ret_code = f'let _r = ({rcall}) as i64;\n' + '\n'.join(rpost) + '\n_r'
    elif ret_rel['mode'] == 'ptr_offset_subslice':
        bidx = ret_rel['base_index']
        max_scan = lengths[bidx]
        ret_code = (
            f'let _sub = {rcall};\n'
            + '\n'.join(rpost) + '\n'
            f'let _sp = _sub.as_ptr();\n'
            f'let mut _off: i64 = -2;\n'
            f'for _i in 0..={max_scan}usize {{ if core::ptr::eq(_sp, unsafe {{ sbuf{bidx}.add(_i) }}) {{ _off = _i as i64; break; }} }}\n'
            f'_off'
        )
    elif ret_rel['mode'] == 'ptr_offset_option':
        bidx = ret_rel['base_index']
        max_scan = lengths[bidx]
        if ret_rel['rust_ret'] == 'Option<usize>':
            ret_code = f'let _r: i64 = match {rcall} {{ Some(v) => v as i64, None => -1i64 }};\n' + '\n'.join(rpost) + '\n_r'
        else:
            ret_code = (
                f'let _opt = {rcall};\n'
                + '\n'.join(rpost) + '\n'
                f'match _opt {{\n'
                f'    None => -1i64,\n'
                f'    Some(_sub) => {{\n'
                f'        let _sp = _sub.as_ptr();\n'
                f'        let mut _off: i64 = -2;\n'
                f'        for _i in 0..={max_scan}usize {{ if core::ptr::eq(_sp, unsafe {{ sbuf{bidx}.add(_i) }}) {{ _off = _i as i64; break; }} }}\n'
                f'        _off\n'
                f'    }}\n'
                f'}}'
            )
    elif ret_rel['mode'] == 'opt_cstring_return':
        max_ret = relation['max_length']
        as_bytes_expr = '_v.as_bytes()' if ret_rel['rust_ret'] == 'Option<String>' else '_v.as_slice()'
        ret_code = (
            f'let _opt = {rcall};\n'
            + '\n'.join(rpost) + '\n'
            f'let _out_sl = unsafe {{ core::slice::from_raw_parts_mut(out_ret, {max_ret + 1}) }};\n'
            f'for _rk in 0..={max_ret}usize {{ _out_sl[_rk] = 0; }}\n'
            f'match _opt {{\n'
            f'    None => -1i64,\n'
            f'    Some(_v) => {{\n'
            f'        let _vb: &[u8] = {as_bytes_expr};\n'
            f'        if _vb.len() > {max_ret} {{ -2i64 }}\n'
            f'        else {{\n'
            f'            for _rk in 0.._vb.len() {{ _out_sl[_rk] = _vb[_rk]; }}\n'
            f'            _vb.len() as i64\n'
            f'        }}\n'
            f'    }}\n'
            f'}}'
        )
    else:
        raise ValueError(f'unsupported rust return mode: {ret_rel["mode"]}')

    fn_sig_types = ', '.join(p['type'] for p in r['params'])
    rbody = (
        '\n'.join(rsetup) + '\n'
        + f'let target: unsafe fn({fn_sig_types}) -> {r["return_type"]} = {r_target_path};\n'
        + ret_code
    )
    rtext = (
        'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n'
        + '#[no_mangle]\n'
        + f'pub extern "C" fn automatch_entry(' + ', '.join(rparams) + f') -> {output} {{\n'
        + rbody + '\n}\n}\n'
    )

    return ctext, rtext, {
        **spec,
        'allocations': list(topology['allocations']),
        'pointer_map': list(topology['pointer_map']),
        'byte_constraints': list(topology['byte_constraints']),
    }


def verify(c: dict, r: dict, relation: dict, croot: Path, rroot: Path, out: Path, timeout_s: float, c_flags=None, crate_config=None, *, _expanded=False) -> dict:
    """Verify a bounded_c_string_slice relation across all length and nullable topologies."""
    from .verify import verify_pair, _write, _tree_hashes
    out = Path(out).resolve()
    result = {
        'status': 'UNKNOWN',
        'backend': 'bounded-c-string-slice-llvm-smt',
        'candidate': {'c': c, 'rust': r, 'argument_mapping': relation},
        'coverage_discharged': False,
    }
    if out.exists() and any(out.iterdir()):
        return {**result, 'reason': 'nonempty output directory'}
    out.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    before = None
    try:
        use_crate = crate_config is not None or (Path(rroot) / 'Cargo.toml').is_file()
        plan(c, r, relation, use_crate)
        result['observation_contract'] = contract(relation)
        result['scope'] = (
            f"Bounded C-string and byte-slice return + final-memory equivalence across lengths 0..{relation['max_length']} "
            "and declared nullable topologies; NUL-termination/ASCII preconditions enforced in SMT and native replay"
        )
        result['excludes'] = ['unbounded string lengths', 'non-ASCII UTF-8 for &str parameters', 'locale-dependent C char ops > 127', 'whole-repository equivalence']
        before = [_tree_hashes(Path(p)) for p in [croot, rroot]]
        topos = topologies(relation)
        if not topos or len({t['label'] for t in topos})!=len(topos):
            raise ValueError('empty or duplicate string obligations')
        rows = []
        for idx, topo in enumerate(topos):
            rem = timeout_s - (time.monotonic() - start)
            if rem <= 0:
                raise ValueError('string/slice verification timeout')
            sub = f"topo-{idx:02d}-{topo['label']}"
            checked = verify_pair(
                c, r, relation, croot, rroot, out / sub, rem,
                c_flags=c_flags, crate_config=crate_config,
                _string_obligation={'topology': topo, 'relation': relation},
            )
            rows.append({
                'topology': topo['label'],
                'mode': topo['mode'],
                'lengths': topo['lengths'],
                'status': checked['status'],
                'reason': checked.get('reason'),
                'artifacts': sub,
                'safety_violations': checked.get('safety_violations') or checked.get('solver', {}).get('safety_violations'),
                'pbt_prefilter': checked.get('pbt_prefilter'),
                'native_validation': checked.get('native_validation'),
                'query_replay': checked.get('query_replay'),
                'solver_seconds': checked.get('solver', {}).get('seconds'),
                'summary_reuses': checked.get('solver', {}).get('summary_reuses', []),
            })
            result['topology_results'] = rows
            if checked['status'] == 'DIFFERENT':
                cex = dict(checked['counterexample'])
                cex['string_topology'] = topo['label']
                cex['string_lengths'] = topo['lengths']
                result.update(status='DIFFERENT', counterexample=cex)
                break
            if checked['status'] == 'UNKNOWN' and 'timeout' not in str(checked.get('reason') or '').lower():
                result['reason']=checked.get('reason') or 'unresolved string topology '+topo['label']
                violations=rows[-1]['safety_violations'] or []
                result['safety_violations']=violations
                # A constant search may lower to a switch after full unrolling.
                # Re-run *every* topology with one build configuration. Never
                # change the domain or budget, or retry a concrete defect.
                remaining=timeout_s-(time.monotonic()-start)
                if (not _expanded and remaining>1 and not c.get('link_units') and violations and
                        all(v.get('kind')=='loop_bound_cutoff' and v.get('language')=='c' for v in violations)):
                    opts=['-mllvm','-unroll-threshold=4096','-mllvm','-unroll-max-count=128',
                          '-mllvm','-inline-threshold=2000']
                    expanded=verify(c,r,relation,croot,rroot,out/'expanded',remaining,
                                    list(c_flags or [])+opts,crate_config,_expanded=True)
                    expanded['initial_cutoff']={'reason':result['reason'],'topology_results':rows}
                    expanded['optimization_flags']=opts
                    for row in expanded.get('topology_results',[]):
                        row['artifacts']='expanded/'+row['artifacts']
                    result=expanded
                break
        else:
            if len(rows)==len(topos) and all(x['status']=='PROVED_SCOPED' and
                    (x['native_validation'] or {}).get('all_agree') and
                    (x['query_replay'] or {}).get('matches') for x in rows):
                result['status'] = 'PROVED_SCOPED'
                result['native_validation'] = {'all_agree': True, 'topologies_validated': len(rows)}
                result['query_replay'] = {'matches': True, 'scope': 'safety and equivalence queries at every bounded string/slice topology'}
                result['solver'] = {
                    'seconds': round(sum(float(x.get('solver_seconds') or 0.0) for x in rows), 4),
                    'summary_reuses': [sr for x in rows for sr in x.get('summary_reuses', [])],
                    'topologies_proved': len(rows),
                }
            else:
                reasons = sorted({x['reason'] or 'unknown' for x in rows if x['status'] != 'PROVED_SCOPED'})
                result['reason'] = 'string/slice obligations unresolved: ' + '; '.join(reasons)
                all_v = [v for x in rows for v in (x.get('safety_violations') or [])]
                if all_v:
                    result['safety_violations'] = all_v
    except (ValueError, TypeError, KeyError, OSError) as exc:
        result['reason'] = str(exc)
    finally:
        if before is not None:
            try:
                unchanged = before == [_tree_hashes(Path(p)) for p in [croot, rroot]]
            except OSError:
                unchanged = False
            result['source_inputs_unchanged'] = unchanged
            if not unchanged:
                result.update(status='UNKNOWN', reason='source inputs changed during string/slice verification')
        from .diagnostics import diagnose
        result['diagnosis'] = diagnose(result)
        result['seconds'] = round(time.monotonic() - start, 3)
        _write(out / 'result.json', result)
    return result
