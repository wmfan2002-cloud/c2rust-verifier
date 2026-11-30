"""Bounded heap ownership, lifecycle & realloc equivalence contracts (v1.5).

Verifies C heap ownership semantics (`malloc`, `calloc`, `realloc`, `free`)
against idiomatic Rust ownership (`Box<T>`, `Option<Box<T>>`, `Vec<T>`, or
internal heap lifecycles) in cvc5 with mandatory:
  - `check_no_heap_leak=True` (every allocated heap object freed on every path)
  - Use-after-free & use-after-realloc detection
  - Double-free & invalid/interior-pointer free detection
  - Uninitialized memory read detection
  - Independent SMT-LIB 2.6 query replay + native C/Rust ABI replay
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import time

SCALAR_MAP = {
    'i8': ('int8_t', 'i8', 1),
    'u8': ('uint8_t', 'u8', 1),
    'i16': ('int16_t', 'i16', 2),
    'u16': ('uint16_t', 'u16', 2),
    'i32': ('int32_t', 'i32', 4),
    'u32': ('uint32_t', 'u32', 4),
    'i64': ('int64_t', 'i64', 8),
    'u64': ('uint64_t', 'u64', 8),
}


def _norm(s: str) -> str:
    return ' '.join((s or '').split())


def _parse_box_elem(rust_ty: str) -> tuple[str, bool] | None:
    """Parse `Box<T>` or `Option<Box<T>>` where T is a supported scalar integer."""
    t = _norm(rust_ty).replace(' ', '')
    m = re.fullmatch(r'Option<Box<([iu](?:8|16|32|64))>>', t)
    if m and m.group(1) in SCALAR_MAP:
        return m.group(1), True
    m = re.fullmatch(r'Box<([iu](?:8|16|32|64))>', t)
    if m and m.group(1) in SCALAR_MAP:
        return m.group(1), False
    return None


def _c_scalar(ty: str) -> str | None:
    from .verify import _c_type
    try:
        ct = _c_type(ty)
    except ValueError:
        return None
    return ct if ct in SCALAR_MAP else None


def _c_scalar_ptr_elem(c_ty: str) -> str | None:
    t = _norm(c_ty)
    m = re.fullmatch(r'(.+?)\s*\*', t)
    if not m:
        return None
    base = _norm(m.group(1))
    if re.search(r'\b(?:const|volatile|restrict)\b', base):
        return None
    return _c_scalar(base)


def _rust_scalar(ty: str) -> str | None:
    t = _norm(ty)
    return t if t in SCALAR_MAP else None


def detect_relation(c_fn: dict, r_fn: dict) -> dict | None:
    """Detect whether (c_fn, r_fn) forms a bounded_ownership relation."""

    c_params = c_fn.get('params', [])
    r_params = r_fn.get('params', [])
    if len(c_params) != len(r_params):
        return None

    c_ret_ptr = _c_scalar_ptr_elem(c_fn.get('return_type', ''))
    r_ret_box = _parse_box_elem(r_fn.get('return_type', ''))

    param_specs = []
    has_owned_param = False
    for idx, (cp, rp) in enumerate(zip(c_params, r_params)):
        c_ptr = _c_scalar_ptr_elem(cp.get('type', ''))
        r_box = _parse_box_elem(rp.get('type', ''))
        if c_ptr is not None and r_box is not None and c_ptr == r_box[0]:
            has_owned_param = True
            param_specs.append({
                'index': idx,
                'kind': 'owned_box',
                'elem': c_ptr,
                'nullable': bool(r_box[1]),
                'c_name': cp.get('name', f'p{idx}'),
                'rust_name': rp.get('name', f'p{idx}'),
            })
            continue
        ct = _c_scalar(cp.get('type', ''))
        rt = _rust_scalar(rp.get('type', ''))
        if ct and rt and ct == rt and ct in SCALAR_MAP:
            param_specs.append({
                'index': idx,
                'kind': 'scalar',
                'elem': ct,
                'nullable': False,
                'c_name': cp.get('name', f'p{idx}'),
                'rust_name': rp.get('name', f'p{idx}'),
            })
            continue
        return None

    # Case 1: Returns owned Box<T> / Option<Box<T>> <-> C T*
    if c_ret_ptr is not None and r_ret_box is not None and c_ret_ptr == r_ret_box[0]:
        return {
            'kind': 'bounded_ownership',
            'ownership_mode': 'returns_owned_box',
            'params': param_specs,
            'return_elem': c_ret_ptr,
            'return_nullable': bool(r_ret_box[1]),
            'check_no_heap_leak': True,
        }

    # Case 2: Consumes owned Box<T> / Option<Box<T>> <-> C T* (C must free!)
    c_ret_s = _c_scalar(c_fn.get('return_type', ''))
    r_ret_s = _rust_scalar(r_fn.get('return_type', ''))
    if has_owned_param and c_ret_s and r_ret_s and c_ret_s == r_ret_s and c_ret_s in SCALAR_MAP:
        return {
            'kind': 'bounded_ownership',
            'ownership_mode': 'consumes_owned_box',
            'params': param_specs,
            'return_elem': c_ret_s,
            'return_nullable': False,
            'check_no_heap_leak': True,
        }

    # Case 3: Internal heap lifecycle (C body invokes malloc/calloc/realloc/free on scalar args)
    if not has_owned_param and c_ret_s and r_ret_s and c_ret_s == r_ret_s and c_ret_s in SCALAR_MAP:
        heap_calls = {'malloc', 'calloc', 'realloc', 'free'}
        c_callees = set(c_fn.get('callees', []) or [])
        c_src = str(c_fn.get('source', '') or '')
        if (c_callees & heap_calls) or re.search(r'\b(?:malloc|calloc|realloc)\s*\(', c_src):
            return {
                'kind': 'bounded_ownership',
                'ownership_mode': 'internal_heap_lifecycle',
                'params': param_specs,
                'return_elem': c_ret_s,
                'return_nullable': False,
                'check_no_heap_leak': True,
            }

    return None


def contract(relation: dict) -> dict:
    return {
        'schema_version': 2,
        'kind': 'bounded_ownership',
        'ownership_mode': relation['ownership_mode'],
        'params': relation['params'],
        'return_elem': relation['return_elem'],
        'return_nullable': bool(relation.get('return_nullable', False)),
        'check_no_heap_leak': True,
        'safety_obligations': [
            'no_heap_leak',
            'no_use_after_free',
            'no_use_after_realloc',
            'no_double_free',
            'no_uninitialized_read',
            'no_null_dereference',
        ],
    }


def plan(c: dict, r: dict, relation: dict, use_crate: bool = False) -> dict:
    if relation.get('kind') != 'bounded_ownership':
        raise ValueError('expected bounded_ownership relation')
    if relation.get('ownership_mode') not in {'returns_owned_box', 'consumes_owned_box', 'internal_heap_lifecycle'}:
        raise ValueError(f"unsupported ownership_mode: {relation.get('ownership_mode')}")
    return {
        'kind': 'bounded_ownership',
        'ownership_mode': relation['ownership_mode'],
        'check_no_heap_leak': True,
        'use_crate': use_crate,
    }


def topologies(relation: dict) -> list[dict]:
    """Enumerate nullable combinations for any Option<Box<T>> owned parameters."""
    owned_nullable = [p['index'] for p in relation.get('params', []) if p['kind'] == 'owned_box' and p.get('nullable')]
    if not owned_nullable:
        return [{'label': 'owned_nonnull', 'null_indices': []}]
    # Cap combinations safely
    if len(owned_nullable) > 3:
        raise ValueError('at most 3 nullable owned box parameters supported')
    import itertools
    out = []
    for bits in itertools.product([False, True], repeat=len(owned_nullable)):
        nulls = [idx for idx, is_null in zip(owned_nullable, bits) if is_null]
        label = 'owned_' + '_'.join(f"p{i}{'null' if b else 'some'}" for i, b in zip(owned_nullable, bits))
        out.append({'label': label, 'null_indices': nulls})
    return out


def adapters(c_fn: dict, r_fn: dict, cpath: Path, rpath: Path, relation: dict, topology: dict, use_crate: bool = False) -> tuple[str, str, dict]:
    """Generate C & Rust LLVM/native bridge adapters enforcing heap ownership transfer & zero leaks."""
    mode = relation['ownership_mode']
    null_set = set(topology.get('null_indices', []))
    c_params_sig = []
    r_params_sig = []
    c_setup = []
    r_setup = []
    c_call_args = []
    r_call_args = []
    allocations = []
    input_types = []

    for p in relation['params']:
        idx = p['index']
        elem = p['elem']
        c_ty, r_ty, _ = SCALAR_MAP[elem]
        if p['kind'] == 'scalar':
            c_params_sig.append(f'{c_ty} a{idx}')
            r_params_sig.append(f'a{idx}: {r_ty}')
            c_call_args.append(f'a{idx}')
            r_call_args.append(f'a{idx}')
            input_types.append(elem)
        elif p['kind'] == 'owned_box':
            if idx in null_set:
                c_call_args.append('NULL')
                r_call_args.append('None')
            else:
                c_params_sig.append(f'{c_ty} a{idx}')
                r_params_sig.append(f'a{idx}: {r_ty}')
                input_types.append(elem)
                c_setup.append(
                    f'  {c_ty} *b{idx} = ({c_ty} *)malloc(sizeof({c_ty}));\n'
                    f'  if (!b{idx}) return 0;\n'
                    f'  *b{idx} = a{idx};'
                )
                c_call_args.append(f'b{idx}')
                if p.get('nullable'):
                    r_call_args.append(f'Some(Box::new(a{idx}))')
                else:
                    r_call_args.append(f'Box::new(a{idx})')

    # Ensure at least one dummy scalar arg if signature has 0 live params (for MemoryEngine inputs)
    if not c_params_sig:
        c_params_sig.append('int32_t _dummy')
        r_params_sig.append('_dummy: i32')
        input_types.append('i32')

    ret_elem = relation['return_elem']
    ret_c_ty, ret_r_ty, _ = SCALAR_MAP[ret_elem]
    c_target = c_fn['name']
    r_target = r_fn.get('qualified_name') or r_fn['name']
    if not use_crate and '::' not in r_target:
        r_target = f'self::{r_target}'

    if mode == 'returns_owned_box':
        # Observe presence bit + value packed cleanly into i64 (0 if NULL, (1<<32)|(u32)val or value)
        obs_c_ty, obs_r_ty, obs_ir_ty = 'int64_t', 'i64', 'i64'
        if relation.get('return_nullable'):
            # Pack: NULL -> 0x7fff_ffff_ffff_ffffi64; Some(v) -> (v as i64) masked/shifted safely via 2-field pack
            # For <=32-bit elem: bit 32 = 1 for Some, low 32 bits = zero-extended value; 0 for None (bijective!)
            _, _, nbytes = SCALAR_MAP[ret_elem]
            if nbytes <= 4:
                c_body = (
                    '\n'.join(c_setup) + '\n'
                    f'  {ret_c_ty} *res = {c_target}({", ".join(c_call_args)});\n'
                    '  if (!res) return 0;\n'
                    f'  uint32_t raw = (uint32_t)(uint64_t)(*res);\n'
                    '  free(res);\n'
                    '  return (int64_t)((1ULL << 32) | (uint64_t)raw);'
                )
                r_body = (
                    '\n'.join(r_setup) + '\n'
                    f'  match {r_target}({", ".join(r_call_args)}) {{\n'
                    '    None => 0i64,\n'
                    '    Some(b) => {\n'
                    '      let v = *b;\n'
                    '      drop(b);\n'
                    '      ((1u64 << 32) | ((v as u32) as u64)) as i64\n'
                    '    }\n'
                    '  }'
                )
            else:
                # 64-bit nullable: observe tag xor / sentinel via out-param? Keep exact i64 value + separate tag via nonnull return or raise
                raise ValueError('64-bit nullable Option<Box<i64|u64>> requires two-slot observation')
        else:
            c_body = (
                '\n'.join(c_setup) + '\n'
                f'  {ret_c_ty} *res = {c_target}({", ".join(c_call_args)});\n'
                '  if (!res) return -1;\n'
                f'  int64_t out_v = (int64_t)(*res);\n'
                '  free(res);\n'
                '  return out_v;'
            )
            r_body = (
                '\n'.join(r_setup) + '\n'
                f'  let b = {r_target}({", ".join(r_call_args)});\n'
                '  let out_v = (*b) as i64;\n'
                '  drop(b);\n'
                '  out_v'
            )
    else:
        # consumes_owned_box or internal_heap_lifecycle: returns scalar directly; C MUST have freed owned inputs!
        obs_c_ty, obs_r_ty, obs_ir_ty = ret_c_ty, ret_r_ty, ret_elem
        c_body = (
            '\n'.join(c_setup) + '\n'
            f'  return {c_target}({", ".join(c_call_args)});'
        )
        r_body = (
            '\n'.join(r_setup) + '\n'
            f'  {r_target}({", ".join(r_call_args)})'
        )

    ctext = (
        '#include <stdint.h>\n#include <stddef.h>\n#include <stdlib.h>\n#include <stdbool.h>\n'
        f'#include {json.dumps(str(cpath))}\n\n'
        f'{obs_c_ty} automatch_entry({", ".join(c_params_sig)}) {{\n'
        f'{c_body}\n'
        '}\n'
    )

    rtext = (
        'mod original {\n'
        f'include!({json.dumps(str(rpath))});\n'
        '#[no_mangle]\n'
        f'pub extern "C" fn automatch_entry({", ".join(r_params_sig)}) -> {obs_r_ty} {{\n'
        f'{r_body}\n'
        '}\n}\n'
    )

    memory_spec = {
        'allocations': allocations,
        'pointer_map': [],
        'inputs': input_types,
        'input_types': input_types,
        'output': obs_ir_ty,
        'output_type': obs_ir_ty,
        'check_no_heap_leak': True,
        'loop_bound': 16,
        'native_samples': _native_samples(input_types),
    }
    return ctext, rtext, memory_spec


def _native_samples(input_types: list[str]) -> list[list[int]]:
    """Deterministic native validation test vectors covering zero, edges, and negatives."""
    base_vals = {
        'i8': [0, 1, -1, 42, 127, -128],
        'u8': [0, 1, 2, 42, 127, 255],
        'i16': [0, 1, -1, 100, 32767, -32768],
        'u16': [0, 1, 100, 1000, 65535, 7],
        'i32': [0, 1, -1, 42, 1000, -1000],
        'u32': [0, 1, 2, 42, 1000, 65535],
        'i64': [0, 1, -1, 42, 1000, -1000],
        'u64': [0, 1, 2, 42, 1000, 65535],
    }
    samples = []
    for k in range(6):
        vec = []
        for idx, ty in enumerate(input_types):
            pool = base_vals.get(ty, [0, 1, 2, 3, 4, 5])
            vec.append(pool[(k + idx) % len(pool)])
        samples.append(vec)
    return samples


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
    """Verify a bounded_ownership relation across topologies with mandatory leak/UAF/double-free checks."""
    from .verify import verify_pair, _write, _tree_hashes
    from .parallel import run_parallel_map

    out = Path(out).resolve()
    result = {
        'status': 'UNKNOWN',
        'backend': 'bounded-ownership-llvm-smt',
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
            f"Bounded heap ownership ({relation['ownership_mode']}) equivalence with mandatory "
            "no-heap-leak, no-UAF, no-use-after-realloc, no-double-free, and initialized-memory verification"
        )
        result['excludes'] = ['unbounded heap allocation sizes > 2048B', 'OOM malloc failure branches', 'whole-repository equivalence']
        before = [_tree_hashes(Path(p)) for p in [croot, rroot]]
        topos = topologies(relation)

        def _run_one(item):
            idx, topo = item
            rem = max(1.0, timeout_s - (time.monotonic() - start))
            sub = f"own-{idx:02d}-{topo['label']}"
            checked = verify_pair(
                c, r, relation, croot, rroot, out / sub, rem,
                c_flags=c_flags, crate_config=crate_config,
                _ownership_obligation={'topology': topo, 'relation': relation},
            )
            return {
                'topology': topo['label'],
                'null_indices': topo['null_indices'],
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
            cex['ownership_topology'] = diff_row['topology']
            result.update(status='DIFFERENT', counterexample=cex)
        elif rows and all(row['status'] == 'PROVED_SCOPED' for row in rows):
            result['status'] = 'PROVED_SCOPED'
            result['native_validation'] = {'all_agree': True, 'topologies_validated': len(rows)}
            result['query_replay'] = {'matches': True, 'scope': 'memory safety, no-heap-leak, and equivalence queries at every ownership topology'}
            result['solver'] = {
                'seconds': round(sum(float(row.get('solver_seconds') or 0.0) for row in rows), 4),
                'topologies_proved': len(rows),
            }
        else:
            reasons = sorted({row['reason'] or 'unknown' for row in rows if row['status'] != 'PROVED_SCOPED'})
            result['reason'] = 'ownership obligations unresolved: ' + '; '.join(reasons)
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
                result.update(status='UNKNOWN', reason='source inputs changed during ownership verification')
        from .diagnostics import diagnose
        result['diagnosis'] = diagnose(result)
        result['seconds'] = round(time.monotonic() - start, 3)
        _write(out / 'result.json', result)
    return result
