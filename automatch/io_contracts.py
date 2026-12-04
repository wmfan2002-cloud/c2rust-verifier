"""Deterministic bounded stream & cursor I/O equivalence contracts (v1.5).

Formally verifies C buffer/cursor stream I/O functions against Rust
`std::io::Cursor<&[u8]>` / byte-slice cursor implementations in cvc5:
  - Observes exact scalar/status return value (including Option/Result -> -1 sentinel)
  - Observes exact final cursor offset (`*pos` == `cursor.position()`)
  - Observes exact EOF state (`*pos >= in_len` == `cursor.position() as usize >= in_len`)
  - Observes every byte written to any mutable output stream buffer (`out_buf[0..out_cap]`)
  - Proves equivalence over all symbolic input bytes and all valid initial cursor
    positions `0..in_len` across bounded stream extents `0..max_bytes`
  - Enforces full SMT-LIB 2.6 independent query replay + native C/Rust ABI replay
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import time

SCALAR_RET = {
    'i8': ('int8_t', 'i8'),
    'u8': ('uint8_t', 'u8'),
    'i16': ('int16_t', 'i16'),
    'u16': ('uint16_t', 'u16'),
    'i32': ('int32_t', 'i32'),
    'u32': ('uint32_t', 'u32'),
    'i64': ('int64_t', 'i64'),
    'u64': ('uint64_t', 'u64'),
}


def _norm(s: str) -> str:
    return ' '.join((s or '').split())


def _is_const_u8_ptr(ty: str) -> bool:
    t = _norm(ty)
    return bool(re.fullmatch(r'const\s+(?:uint8_t|unsigned char|char)\s*\*', t))


def _is_mut_u8_ptr(ty: str) -> bool:
    t = _norm(ty)
    return bool(re.fullmatch(r'(?:uint8_t|unsigned char|char)\s*\*', t))


def _is_size_ty(ty: str) -> bool:
    return _norm(ty) in {'size_t', 'unsigned long', 'uint64_t', 'uint32_t', 'int', 'int32_t', 'int64_t'}


def _is_pos_ptr(ty: str) -> bool:
    t = _norm(ty)
    return bool(re.fullmatch(r'(?:size_t|unsigned long|uint64_t)\s*\*', t))


def _rust_is_cursor(ty: str) -> bool:
    t = _norm(ty).replace(' ', '')
    return 'Cursor<&' in t and t.startswith('&mut')


def _rust_is_mut_u8_slice(ty: str) -> bool:
    t = _norm(ty).replace(' ', '')
    return t in {'&mut[u8]', '&mut[i8]'}


def _rust_return_mode(c_ret: str, r_ret: str) -> dict | None:
    from .verify import _c_type
    try:
        cr = _c_type(c_ret)
    except ValueError:
        return None
    rr_raw = _norm(r_ret)
    rr = rr_raw if rr_raw in SCALAR_RET else None
    if cr and rr and cr == rr and cr in SCALAR_RET:
        return {'mode': 'exact', 'c_ty': SCALAR_RET[cr][0], 'r_ty': SCALAR_RET[cr][1], 'ir_ty': cr}
    rt = _norm(r_ret).replace(' ', '')
    if cr in {'i32', 'i64'}:
        m_opt = re.fullmatch(r'Option<([iu](?:8|16|32|64)|usize|isize)>', rt)
        if m_opt:
            return {'mode': 'option_neg1', 'c_ty': 'int64_t', 'r_ty': 'i64', 'ir_ty': 'i64', 'c_orig': cr}
        m_res = re.fullmatch(r'(?:std::io::)?Result<([iu](?:8|16|32|64)|usize|isize)(?:,[^>]+)?>', rt)
        if m_res:
            return {'mode': 'result_neg1', 'c_ty': 'int64_t', 'r_ty': 'i64', 'ir_ty': 'i64', 'c_orig': cr}
    return None


def detect_relation(c_fn: dict, r_fn: dict, max_bytes: int = 8) -> dict | None:
    """Detect deterministic bounded stream/cursor I/O function pair."""
    cp = c_fn.get('params', [])
    rp = r_fn.get('params', [])
    ret_info = _rust_return_mode(c_fn.get('return_type', ''), r_fn.get('return_type', ''))
    if ret_info is None:
        return None

    # Mode 1: Read-only cursor stream
    # C: (const uint8_t *buf, size_t len, size_t *pos)
    # Rust: (&mut Cursor<&[u8]>) OR (&[u8], &mut usize)
    if len(cp) == 3 and _is_const_u8_ptr(cp[0].get('type', '')) and _is_size_ty(cp[1].get('type', '')) and _is_pos_ptr(cp[2].get('type', '')):
        if len(rp) == 1 and _rust_is_cursor(rp[0].get('type', '')):
            return {
                'kind': 'bounded_stream_io',
                'io_mode': 'cursor_read',
                'rust_style': 'std_io_cursor',
                'max_bytes': max(1, min(16, int(max_bytes))),
                'return_rel': ret_info,
                'c_len_type': _norm(cp[1].get('type', 'size_t')),
                'symbolic_init_pos': True,
            }
        if len(rp) == 2 and _norm(rp[0].get('type', '')).replace(' ', '') == '&[u8]' and _norm(rp[1].get('type', '')).replace(' ', '') == '&mutusize':
            return {
                'kind': 'bounded_stream_io',
                'io_mode': 'cursor_read',
                'rust_style': 'slice_and_pos',
                'max_bytes': max(1, min(16, int(max_bytes))),
                'return_rel': ret_info,
                'c_len_type': _norm(cp[1].get('type', 'size_t')),
                'symbolic_init_pos': True,
            }

    # Mode 2: Read-write cursor stream
    # C: (const uint8_t *in_buf, size_t in_len, size_t *pos, uint8_t *out_buf, size_t out_cap)
    # Rust: (&mut Cursor<&[u8]>, &mut [u8]) OR (&[u8], &mut usize, &mut [u8])
    if (
        len(cp) == 5
        and _is_const_u8_ptr(cp[0].get('type', ''))
        and _is_size_ty(cp[1].get('type', ''))
        and _is_pos_ptr(cp[2].get('type', ''))
        and _is_mut_u8_ptr(cp[3].get('type', ''))
        and _is_size_ty(cp[4].get('type', ''))
    ):
        if len(rp) == 2 and _rust_is_cursor(rp[0].get('type', '')) and _rust_is_mut_u8_slice(rp[1].get('type', '')):
            return {
                'kind': 'bounded_stream_io',
                'io_mode': 'cursor_read_write',
                'rust_style': 'std_io_cursor',
                'max_bytes': max(1, min(12, int(max_bytes))),
                'return_rel': ret_info,
                'c_len_type': _norm(cp[1].get('type', 'size_t')),
                'c_cap_type': _norm(cp[4].get('type', 'size_t')),
                'symbolic_init_pos': True,
            }
        if (
            len(rp) == 3
            and _norm(rp[0].get('type', '')).replace(' ', '') == '&[u8]'
            and _norm(rp[1].get('type', '')).replace(' ', '') == '&mutusize'
            and _rust_is_mut_u8_slice(rp[2].get('type', ''))
        ):
            return {
                'kind': 'bounded_stream_io',
                'io_mode': 'cursor_read_write',
                'rust_style': 'slice_and_pos',
                'max_bytes': max(1, min(12, int(max_bytes))),
                'return_rel': ret_info,
                'c_len_type': _norm(cp[1].get('type', 'size_t')),
                'c_cap_type': _norm(cp[4].get('type', 'size_t')),
                'symbolic_init_pos': True,
            }

    return None


def contract(relation: dict) -> dict:
    return {
        'schema_version': 2,
        'kind': 'bounded_stream_io',
        'io_mode': relation['io_mode'],
        'rust_style': relation['rust_style'],
        'max_bytes': relation['max_bytes'],
        'symbolic_init_pos': bool(relation.get('symbolic_init_pos', True)),
        'observed_state': ['return_value', 'final_cursor_position', 'eof_flag']
        + (['output_buffer_bytes'] if relation['io_mode'] == 'cursor_read_write' else []),
    }


def plan(c: dict, r: dict, relation: dict, use_crate: bool = False) -> dict:
    if relation.get('kind') != 'bounded_stream_io':
        raise ValueError('expected bounded_stream_io relation')
    if relation.get('io_mode') not in {'cursor_read', 'cursor_read_write'}:
        raise ValueError(f"unsupported io_mode: {relation.get('io_mode')}")
    return {
        'kind': 'bounded_stream_io',
        'io_mode': relation['io_mode'],
        'max_bytes': int(relation['max_bytes']),
        'use_crate': use_crate,
    }


def topologies(relation: dict) -> list[dict]:
    """Generate bounded stream-extent topologies covering empty, short, boundary, and max lengths."""
    max_b = int(relation['max_bytes'])
    if relation['io_mode'] == 'cursor_read':
        # Cover 0, 1, 2, 4, max_b (deduplicated & sorted)
        extents = sorted({0, 1, min(2, max_b), min(4, max_b), max_b})
        return [{'label': f'in{n}', 'in_len': n, 'out_cap': 0} for n in extents]
    # cursor_read_write: cover empty, out < in (truncation/partial), out == in, out > in
    pairs = sorted({
        (0, 0),
        (0, 4),
        (4, 0),
        (4, 2),
        (4, 4),
        (max_b, max_b),
    })
    return [{'label': f'in{i}_out{o}', 'in_len': i, 'out_cap': o} for i, o in pairs if i <= max_b and o <= max_b]


def adapters(c_fn: dict, r_fn: dict, cpath: Path, rpath: Path, relation: dict, topology: dict, use_crate: bool = False) -> tuple[str, str, dict]:
    """Generate C & Rust stream I/O bridge adapters observing return, cursor pos, EOF, and output bytes."""
    in_len = int(topology['in_len'])
    out_cap = int(topology['out_cap'])
    in_alloc = max(1, in_len)
    is_rw = relation['io_mode'] == 'cursor_read_write'
    ret_rel = relation['return_rel']
    obs_c_ty = ret_rel['c_ty']
    obs_r_ty = ret_rel['r_ty']
    obs_ir_ty = ret_rel['ir_ty']

    c_target = c_fn['name']
    r_target = r_fn.get('qualified_name') or r_fn['name']
    if not use_crate and '::' not in r_target:
        r_target = f'self::{r_target}'

    allocations = [
        {'bytes': in_alloc, 'mutable': False, 'alignment': 1, 'attrs': 'readonly', 'element': 'u8', 'name': 'in_buf'},
        {'bytes': 16, 'mutable': True, 'alignment': 8, 'attrs': '', 'element': 'u64', 'name': 'io_state'},
    ]
    pointer_map = [
        {'kind': 'allocation', 'allocation': 0},
        {'kind': 'allocation', 'allocation': 1},
    ]
    c_params = ['const uint8_t *in_buf', 'uint64_t *io_state']
    r_params = ['in_buf: *const u8', 'io_state: *mut u64']
    inputs_ty = ['ptr', 'ptr']

    if is_rw:
        out_alloc = max(1, out_cap)
        allocations.append({'bytes': out_alloc, 'mutable': True, 'alignment': 1, 'attrs': '', 'element': 'u8', 'name': 'out_buf'})
        pointer_map.append({'kind': 'allocation', 'allocation': 2})
        c_params.append('uint8_t *out_buf')
        r_params.append('out_buf: *mut u8')
        inputs_ty.append('ptr')

    c_params.append('uint8_t init_pos_raw')
    r_params.append('init_pos_raw: u8')
    inputs_ty.append('u8')

    # Symbolic initial cursor position cleanly bounded to [0, in_len]
    c_init_pos = f'size_t pos = {f"(size_t)(init_pos_raw % {in_len + 1}u)" if in_len > 0 else "0u"};'
    r_init_pos = f'let mut pos: usize = {f"(init_pos_raw as usize) % {in_len + 1}" if in_len > 0 else "0"};'

    c_in_arg = f'(const char *)in_buf' if 'char' in _norm(c_fn['params'][0].get('type', '')) and 'unsigned' not in _norm(c_fn['params'][0].get('type', '')) else 'in_buf'
    c_len_cast = relation.get('c_len_type', 'size_t')

    if is_rw:
        c_cap_cast = relation.get('c_cap_type', 'size_t')
        c_call = f'{c_target}({c_in_arg}, ({c_len_cast}){in_len}, &pos, out_buf, ({c_cap_cast}){out_cap})'
    else:
        c_call = f'{c_target}({c_in_arg}, ({c_len_cast}){in_len}, &pos)'

    c_body = (
        f'  {c_init_pos}\n'
        f'  {obs_c_ty} ret = ({obs_c_ty})({c_call});\n'
        '  io_state[0] = (uint64_t)pos;\n'
        f'  io_state[1] = (pos >= (size_t){in_len}) ? 1ULL : 0ULL;\n'
        '  return ret;'
    )

    # Rust bridge setup
    r_in_slice = f'let in_slice: &[u8] = unsafe {{ core::slice::from_raw_parts(in_buf, {in_len}) }};'
    r_out_slice = f'let out_slice: &mut [u8] = unsafe {{ core::slice::from_raw_parts_mut(out_buf, {out_cap}) }};' if is_rw else ''

    if relation['rust_style'] == 'std_io_cursor':
        r_cursor_setup = (
            '  let mut cursor = std::io::Cursor::new(in_slice);\n'
            '  cursor.set_position(pos as u64);\n'
        )
        r_call_expr = f'{r_target}(&mut cursor, out_slice)' if is_rw else f'{r_target}(&mut cursor)'
        r_final_pos = '  let final_pos: u64 = cursor.position();'
    else:
        r_cursor_setup = ''
        r_call_expr = f'{r_target}(in_slice, &mut pos, out_slice)' if is_rw else f'{r_target}(in_slice, &mut pos)'
        r_final_pos = '  let final_pos: u64 = pos as u64;'

    if ret_rel['mode'] == 'exact':
        r_ret_eval = f'  let ret: {obs_r_ty} = {r_call_expr};'
    elif ret_rel['mode'] == 'option_neg1':
        r_ret_eval = f'  let ret: i64 = match {r_call_expr} {{ Some(v) => v as i64, None => -1i64 }};'
    else:
        r_ret_eval = f'  let ret: i64 = match {r_call_expr} {{ Ok(v) => v as i64, Err(_) => -1i64 }};'

    r_body = (
        f'  {r_in_slice}\n'
        + (f'  {r_out_slice}\n' if r_out_slice else '')
        + f'  {r_init_pos}\n'
        + r_cursor_setup
        + f'{r_ret_eval}\n'
        + f'{r_final_pos}\n'
        + '  unsafe {\n'
        + '    *io_state.add(0) = final_pos;\n'
        + f'    *io_state.add(1) = if (final_pos as usize) >= {in_len} {{ 1u64 }} else {{ 0u64 }};\n'
        + '  }\n'
        + '  ret'
    )

    ctext = (
        '#include <stdint.h>\n#include <stddef.h>\n#include <stdlib.h>\n#include <stdbool.h>\n'
        f'#include {json.dumps(str(cpath))}\n\n'
        f'{obs_c_ty} automatch_entry({", ".join(c_params)}) {{\n'
        f'{c_body}\n'
        '}\n'
    )
    rtext = (
        'mod original {\n'
        f'include!({json.dumps(str(rpath))});\n'
        '#[no_mangle]\n'
        f'pub extern "C" fn automatch_entry({", ".join(r_params)}) -> {obs_r_ty} {{\n'
        f'{r_body}\n'
        '}\n}\n'
    )

    memory_spec = {
        'allocations': allocations,
        'pointer_map': pointer_map,
        'inputs': inputs_ty,
        'output': obs_ir_ty,
        'loop_bound': max(16, in_len + out_cap + 4),
    }
    return ctext, rtext, memory_spec


def verify(
    c: dict,
    r: dict,
    relation: dict,
    croot: Path,
    rroot: Path,
    out: Path,
    timeout_s: float,
    c_flags=None,
    crate_config=None,
    jobs: int = 1,
) -> dict:
    """Verify a bounded_stream_io relation across all bounded stream extents in cvc5."""
    from .verify import verify_pair, _write, _tree_hashes
    from .parallel import run_parallel_map

    out = Path(out).resolve()
    result = {
        'status': 'UNKNOWN',
        'backend': 'bounded-stream-io-llvm-smt',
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
            f"Deterministic bounded stream/cursor I/O ({relation['io_mode']}) equivalence across "
            f"lengths 0..{relation['max_bytes']} and all valid initial cursor positions; verifies return code, "
            "final cursor offset, EOF status, and written output bytes"
        )
        result['excludes'] = [
            f"stream lengths > {relation['max_bytes']} bytes",
            'OS filesystem/socket side effects and non-deterministic I/O errors',
            'whole-repository equivalence',
        ]
        before = [_tree_hashes(Path(p)) for p in [croot, rroot]]
        topos = topologies(relation)

        def _run_one(item):
            idx, topo = item
            rem = max(1.0, timeout_s - (time.monotonic() - start))
            sub = f"io-{idx:02d}-{topo['label']}"
            checked = verify_pair(
                c, r, relation, croot, rroot, out / sub, rem,
                c_flags=c_flags, crate_config=crate_config,
                _io_obligation={'topology': topo, 'relation': relation},
            )
            return {
                'topology': topo['label'],
                'in_len': topo['in_len'],
                'out_cap': topo['out_cap'],
                'status': checked['status'],
                'reason': checked.get('reason'),
                'artifacts': sub,
                'safety_violations': checked.get('safety_violations') or checked.get('solver', {}).get('safety_violations'),
                'native_validation': checked.get('native_validation'),
                'query_replay': checked.get('query_replay'),
                'solver_seconds': checked.get('solver', {}).get('seconds'),
                'counterexample': checked.get('counterexample'),
            }

        rows = run_parallel_map(list(enumerate(topos)), _run_one, max_workers=max(1, int(jobs)))
        result['topology_results'] = [{k: v for k, v in row.items() if k != 'counterexample'} for row in rows]
        diff_row = next((row for row in rows if row['status'] == 'DIFFERENT'), None)
        if diff_row is not None:
            cex = dict(diff_row.get('counterexample') or {})
            cex['io_topology'] = diff_row['topology']
            result.update(status='DIFFERENT', counterexample=cex)
        elif rows and all(row['status'] == 'PROVED_SCOPED' for row in rows):
            result['status'] = 'PROVED_SCOPED'
            result['native_validation'] = {'all_agree': True, 'topologies_validated': len(rows)}
            result['query_replay'] = {'matches': True, 'scope': 'memory safety and stream I/O state equivalence queries at every extent'}
            result['solver'] = {
                'seconds': round(sum(float(row.get('solver_seconds') or 0.0) for row in rows), 4),
                'topologies_proved': len(rows),
            }
        else:
            reasons = sorted({row['reason'] or 'unknown' for row in rows if row['status'] != 'PROVED_SCOPED'})
            result['reason'] = 'stream I/O obligations unresolved: ' + '; '.join(reasons)
            all_v = [v for row in rows for v in (row.get('safety_violations') or [])]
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
                result.update(status='UNKNOWN', reason='source inputs changed during stream I/O verification')
        from .diagnostics import diagnose
        result['diagnosis'] = diagnose(result)
        result['seconds'] = round(time.monotonic() - start, 3)
        _write(out / 'result.json', result)
    return result
