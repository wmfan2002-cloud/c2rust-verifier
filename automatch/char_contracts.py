"""Explicit plain-C-char bit-pattern relations, without guessing signedness.

The harness accepts canonical u8 bits. A fixed memcpy constructs each actual
C char object, so the selected compiler and flags determine its interpretation.
Rust u8/i8 receive the same bits through an explicit integer bit cast. This is
an opt-in relation, not a change to the generic scalar type descriptor.
"""
from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import re


def _plain_char(value):
    if not isinstance(value, dict):
        return False
    nominal = value.get('type', '')
    desugared = value.get('desugared_type', '')
    if not isinstance(nominal, str) or not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_ ]*', nominal):
        return False
    normalize = lambda text: ' '.join(re.sub(r'\b(?:const|volatile)\b', '', text).split())
    return normalize(nominal) == 'char' or (isinstance(desugared, str) and normalize(desugared) == 'char')


def _return(fn):
    text = fn.get('return_type', '')
    if not isinstance(text, str):
        raise ValueError('missing C return type')
    return {'type': text.split('(', 1)[0].strip(), 'desugared_type': fn.get('return_desugared_type', '')}


def c_shape(fn):
    """Scheduling hint only; no signedness, behavior or relation is inferred."""
    try:
        return any(_plain_char(p) for p in fn.get('params', [])) or _plain_char(_return(fn))
    except (TypeError, AttributeError, ValueError):
        return False


def plan(c, r, relation, crate_context=False):
    from .verify import _signature, _scalar_type
    if not isinstance(relation, dict) or set(relation) != {'kind', 'scalars', 'loop_bound'} or relation.get('kind') != 'plain_char_bits':
        raise ValueError('invalid plain-char bit relation schema')
    if type(relation['loop_bound']) is not int or not 1 <= relation['loop_bound'] <= 64:
        raise ValueError('invalid plain-char execution bound')
    if not c_shape(c):
        raise ValueError('plain-char relation requires an original plain C char parameter or return')
    cp, rp = c.get('params'), r.get('params')
    if not isinstance(cp, list) or not isinstance(rp, list):
        raise ValueError('both parameter inventories are required')
    mapping = relation['scalars']
    if not isinstance(mapping, list) or any(not isinstance(x, dict) or set(x) != {'c_arg', 'rust_arg'} for x in mapping):
        raise ValueError('plain-char scalars require a complete identifier bijection')
    # Validate names, scopes, all remaining types and the complete bijection via
    # the existing signature checker. Only explicit char positions are viewed
    # as canonical u8 in these private validation copies. Inventories stay intact.
    cf, rf = copy.deepcopy(c), copy.deepcopy(r)
    char_indices = [i for i, p in enumerate(cp) if _plain_char(p)]
    char_names = {cp[i].get('name') for i in char_indices}
    for i in char_indices:
        cf['params'][i] = {**cf['params'][i], 'type': 'uint8_t', 'desugared_type': 'unsigned char'}
    for item in mapping:
        if item['c_arg'] not in char_names:
            continue
        found = [i for i, p in enumerate(rp) if p.get('name') == item['rust_arg']]
        if len(found) != 1 or rp[found[0]].get('type') not in {'i8', 'u8'}:
            raise ValueError('plain C char inputs require explicit Rust i8 or u8, not Unicode char')
        rf['params'][found[0]] = {**rf['params'][found[0]], 'type': 'u8'}
    char_output = _plain_char(_return(c))
    if char_output:
        if r.get('return_type') not in {'i8', 'u8'}:
            raise ValueError('plain C char return requires explicit Rust i8 or u8')
        cf['return_type'], cf['return_desugared_type'] = 'uint8_t', 'unsigned char'
        rf['return_type'] = 'u8'
    c_types, _, output, permutation = _signature(cf, rf, mapping, crate_context=crate_context)
    r_types = [_scalar_type(p.get('type'), 'Rust') for p in rp]
    return {'c_types': c_types, 'r_types': r_types, 'output': output, 'permutation': permutation,
            'char_input_indices': char_indices, 'char_output': char_output}


def proposals(c, r, limit=6, loop_bound=16, crate_context=True):
    """Bounded name/type-guided argument hypotheses, checked again by plan()."""
    from .correspondence import argument_maps
    if type(limit) is not int or limit < 0:
        raise ValueError('invalid plain-char proposal limit')
    if not limit or not c_shape(c):
        return []
    try:
        cf, rf = copy.deepcopy(c), copy.deepcopy(r)
        for p in cf.get('params', []):
            if _plain_char(p):
                p['type'], p['desugared_type'] = 'uint8_t', 'unsigned char'
        # Proposal scores are hints only; plan() checks each original typed pair.
        for p in rf.get('params', []):
            if p.get('type') == 'i8':
                p['type'] = 'u8'
        answers = []
        for mapping in argument_maps(cf, rf, max_permutations=max(limit, min(64, limit * 4))):
            relation = {'kind': 'plain_char_bits', 'scalars': mapping, 'loop_bound': loop_bound}
            try:
                plan(c, r, relation, crate_context)
            except (ValueError, TypeError, KeyError):
                continue
            answers.append(relation)
            if len(answers) == limit:
                break
        return answers
    except (ValueError, TypeError, KeyError, AttributeError):
        return []


def contract(relation):
    value = {'schema_version': 3, 'kind': 'plain_char_bits', 'inputs': 'all_c_defined',
             'input_representation': {
                 'plain_char': 'all 256 eight-bit object representations, copied into actual C char objects',
                 'other_scalars': 'all values of the recorded exact scalar kinds',
                 'rust_bytes': 'same bits in explicit u8 or i8 values',
                 'signedness': 'determined by actual C compilation and recorded flags; never guessed',
                 'ascii_restriction': False},
             'observations': ['return'], 'memory': {'policy': 'no_observable_access'},
             'return_representation': 'plain char returns compare all eight object bits; other scalar returns preserve exact kind',
             'termination': {'policy': 'bounded_compiled_execution', 'block_repeat_bound': relation['loop_bound']},
             'relation': copy.deepcopy(relation),
             'enforcement': 'all declared input representations satisfy supported operation safety and bounded termination'}
    value['sha256'] = hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()
    return value


def adapters(c, r, cpath, rpath, relation, crate_context=False):
    from .verify import C_CANONICAL
    spec = plan(c, r, relation, crate_context)
    cp, rp = c['params'], r['params']
    nominal_output = _return(c)['type']
    nominals = [p['type'] for p in cp] + [nominal_output]
    if any(not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_ ]*', value) for value in nominals):
        raise ValueError('unsupported plain-char scalar nominal spelling')
    signature = ', '.join(p['type'] for p in cp) or 'void'
    ctext = '#include <stdint.h>\n#include <stdbool.h>\n#include <limits.h>\n#include ' + json.dumps(str(cpath)) + '\n'
    ctext += '_Static_assert(CHAR_BIT == 8, "plain-char contract requires eight-bit bytes");\n'
    ctext += f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{c["name"]}), {nominal_output} (*)({signature})), "C signature differs from inventory");\n'
    for i, (nominal, ty) in enumerate(zip(nominals, spec['c_types'] + [spec['output']])):
        is_char = i in spec['char_input_indices'] if i < len(cp) else spec['char_output']
        if is_char:
            ctext += f'_Static_assert(__builtin_types_compatible_p({nominal}, char), "plain-char nominal mismatch");\n'
        else:
            ctext += f'_Static_assert(sizeof({nominal}) == sizeof({C_CANONICAL[ty]}), "alias width mismatch");\n'
            if ty in {'bool', 'f64'}:
                ctext += f'_Static_assert(__builtin_types_compatible_p({nominal}, {C_CANONICAL[ty]}), "scalar kind mismatch");\n'
            else:
                ctext += f'_Static_assert(__builtin_classify_type(({nominal})0) == 1 && !__builtin_types_compatible_p({nominal}, _Bool), "integer kind mismatch");\n'
                comparison = '<' if ty.startswith('i') else '>'
                ctext += f'_Static_assert((({nominal})-1) {comparison} 0, "alias signedness mismatch");\n'
        if ty not in {'bool', 'f64'}:
            ctext += f'_Static_assert(sizeof({C_CANONICAL[ty]}) * CHAR_BIT == {ty[1:]}, "integer width mismatch");\n'
    cparams = ', '.join(f'{C_CANONICAL[ty]} arg{i}' for i, ty in enumerate(spec['c_types'])) or 'void'
    ctext += f'{C_CANONICAL[spec["output"]]} automatch_entry({cparams}) {{\n'
    cargs = []
    for i, p in enumerate(cp):
        if i in spec['char_input_indices']:
            ctext += f'char char_arg{i};\n__builtin_memcpy(&char_arg{i}, &arg{i}, 1);\n'
            cargs.append(f'char_arg{i}')
        else:
            cargs.append(f'({p["type"]})(arg{i})')
    call = c['name'] + '(' + ', '.join(cargs) + ')'
    if spec['char_output']:
        ctext += f'{nominal_output} result = {call};\nuint8_t result_bits;\n__builtin_memcpy(&result_bits, (const void*)&result, 1);\nreturn result_bits;\n}}\n'
    else:
        ctext += f'return {call};\n}}\n'
    rparams = ', '.join(f'arg{i}: {ty}' for i, ty in enumerate(spec['c_types']))
    rtext = 'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n#[no_mangle]\n'
    rtext += f'pub extern "C" fn automatch_entry({rparams}) -> {spec["output"]} {{\n'
    rtext += 'let target: fn(' + ', '.join(p['type'] for p in rp) + ') -> ' + r['return_type'] + ' = ' + r['name'] + ';\n'
    rargs = []
    for i, p in zip(spec['permutation'], rp):
        value = f'arg{i}'
        if i in spec['char_input_indices'] or p['type'] in {'usize', 'isize'}:
            value += ' as ' + p['type']
        if p['type'] in {'usize', 'isize'}:
            rtext += f'const _: () = assert!(core::mem::size_of::<{p["type"]}>() * 8 == {spec["c_types"][i][1:]});\n'
        rargs.append(value)
    rtext += 'target(' + ', '.join(rargs) + ')'
    if spec['char_output'] or r['return_type'] in {'usize', 'isize'}:
        rtext += ' as ' + spec['output']
    if r['return_type'] in {'usize', 'isize'}:
        # The return cast is compiler checked; the C canonical width is asserted.
        # Bind a target-dependent Rust return alias as well.
        rtext = rtext.replace('let target:', f'const _: () = assert!(core::mem::size_of::<{r["return_type"]}>() * 8 == {spec["output"][1:]});\nlet target:', 1)
    rtext += '\n}\n}\n'
    return ctext, rtext


def verify(c, r, relation, croot, rroot, out, timeout_s=30, c_flags=None, crate_config=None):
    """Dispatch the checked relation without replacing either source inventory."""
    from .verify import verify_pair, _write
    try:
        plan(c, r, relation, crate_config is not None or (Path(rroot) / 'Cargo.toml').is_file())
        return verify_pair(c, r, relation, croot, rroot, out, timeout_s,
                           c_flags=c_flags, crate_config=crate_config, _char_obligation=True)
    except (ValueError, TypeError, KeyError, OSError) as exc:
        result = {'status': 'UNKNOWN', 'backend': 'plain-char-bitpattern-llvm-smt',
                  'reason': str(exc), 'candidate': {'c': c, 'rust': r, 'argument_mapping': relation},
                  'coverage_discharged': False}
        path = Path(out).resolve()
        if not path.exists() or (path.is_dir() and not any(path.iterdir())):
            path.mkdir(parents=True, exist_ok=True)
            _write(path / 'result.json', result)
        return result
