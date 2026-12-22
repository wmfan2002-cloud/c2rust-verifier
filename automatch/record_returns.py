"""Source-bound, layout-independent observations of flat records returned by value.

Only scalar value inputs and 1..8 fixed integer/bool return fields are supported.
The output buffer is an adapter observation, not a source pointer parameter.
All mappings are hypotheses; the existing LLVM/memory backend checks behavior.
"""
from __future__ import annotations

import copy
import hashlib
import itertools
import json
from pathlib import Path
import re
from .process_env import native_environment
import subprocess
import time

from .records import INTEGER_TYPES, IDENTIFIER, PATH, _walk

FIELD_TYPES = INTEGER_TYPES | {'bool'}
ADV_FIELD_TYPES = FIELD_TYPES | {'f64', 'ptr_option'}


def _c_return(fn):
    return fn.get('return_type', '').split('(', 1)[0].strip()


def _c_return_info(fn, advanced_memory=False):
    val = _c_return(fn)
    if advanced_memory:
        m = re.fullmatch(r'((?:struct\s+)?[A-Za-z_]\w*)\s*\*', val)
        if m and m.group(1) != 'void':
            return m.group(1), True
    return val, False


def _rust_return_info(fn, advanced_memory=False):
    value = fn.get('return_type', '').strip()
    if advanced_memory:
        bm = re.fullmatch(r'(?:(?:alloc|std)::boxed::)?Box<\s*((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>', value)
        if bm and bm.group(1) not in FIELD_TYPES | {'usize', 'isize', 'f64'}:
            return bm.group(1), True
    if value == 'Self':
        if fn.get('scope_kinds') != ['impl']:
            raise ValueError('Self return requires a plain inherent impl')
        parts = fn.get('qualified_name', '').split('::')
        if len(parts) != 2 or not all(IDENTIFIER.fullmatch(p) for p in parts):
            raise ValueError('Self return requires one plain inherent impl type')
        return parts[0], False
    if not PATH.fullmatch(value) or value in FIELD_TYPES | {'usize', 'isize', 'f64'}:
        raise ValueError('Rust return must be a plain named record, inherent Self, or Box<Record>')
    return value, False


def _rust_return(fn, advanced_memory=False):
    return _rust_return_info(fn, advanced_memory=advanced_memory)[0]


def c_shape(fn, advanced_memory=True):
    """Scheduling hint; declaration discovery and compiled checking are mandatory."""
    from .verify import _c_type
    base, is_ptr = _c_return_info(fn, advanced_memory=advanced_memory)
    if not re.fullmatch(r'(?:struct\s+)?[A-Za-z_]\w*', base) or base == 'void':
        return False
    try:
        _c_type(base, '' if is_ptr else fn.get('return_desugared_type', ''))
        return False
    except ValueError:
        return True


def associated_scope(source, fn, *, method_location=False):
    """Locate an exact nongeneric file-level inherent impl for a static function.

    Returned offsets are source character offsets, used to insert a bridge after
    the impl rather than inside it. Traits, generics and receivers are refused.
    """
    from .extract import _mask_trivia, _match_brace
    if fn.get('scope_kinds') != ['impl'] or (not method_location and (fn.get('receiver') or fn.get('is_method'))):
        raise ValueError('only receiver-free functions in a file-level inherent impl are supported')
    parts = fn.get('qualified_name', '').split('::')
    if len(parts) != 2 or parts[1] != fn.get('name') or not all(IDENTIFIER.fullmatch(p) for p in parts):
        raise ValueError('associated function must have a plain inherent type and name')
    lines = source.splitlines(keepends=True)
    line, column = fn.get('line'), fn.get('column', 1)
    if not isinstance(line, int) or not 1 <= line <= len(lines) or not isinstance(column, int) or column < 1:
        raise ValueError('invalid associated function source position')
    position = sum(map(len, lines[:line-1])) + column - 1
    masked = _mask_trivia(source)
    matches = []
    for match in re.finditer(r'\bimpl\b([^{}]*)\{', masked):
        opening = match.end()-1
        closing = _match_brace(source, opening)
        if not opening < position < closing:
            continue
        # The top-level requirement avoids inserting a bridge into another
        # lexical scope or interpreting generic/trait context as a plain impl.
        if masked[:match.start()].count('{') != masked[:match.start()].count('}'):
            raise ValueError('nested inherent impl scopes are unsupported')
        if match[1].strip() != parts[0]:
            raise ValueError('generic, trait or qualified impl context is unsupported')
        matches.append({'type': parts[0], 'opening': opening, 'closing': closing,
                        'call': parts[0] + '::' + fn['name']})
    if len(matches) != 1:
        raise ValueError('inherent impl source context is missing or ambiguous')
    return matches[0]


def _c_record(fn, root, c_flags=None, advanced_memory=False, allow_nested_heap=False):
    from .verify import _source, _c_type, _hash
    root = Path(root).resolve()
    source = _source(root, fn)
    if fn.get('source_sha256') != _hash(source):
        raise ValueError('return-record C source hash is stale or missing')
    command = ['clang', '-I', str(root), '-I', str(source.parent),
               *fn.get('compile_flags', []), *(c_flags or []),
               '-Xclang', '-ast-dump=json', '-fsyntax-only', str(source)]
    try:
        proc = subprocess.run(command, env=native_environment(), capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError('return-record C declaration compiler unavailable') from exc
    if proc.returncode:
        raise ValueError('return-record C declaration compilation failed: ' + proc.stderr[-2000:])
    nodes = list(_walk(json.loads(proc.stdout)))
    raw = source.read_bytes()
    bound = False
    for node in nodes:
        if node.get('kind') != 'FunctionDecl' or node.get('name') != fn.get('name'):
            continue
        location = node.get('loc', {})
        offset = location.get('offset')
        if not isinstance(offset, int) or raw[offset:offset+len(fn['name'])] != fn['name'].encode():
            continue
        if raw[:offset].count(b'\n')+1 != fn.get('line'):
            continue
        prefix = raw[:offset].decode(errors='replace')
        column = len(prefix) - prefix.rfind('\n')
        if column != fn.get('column'):
            continue
        for body in node.get('inner', []):
            if body.get('kind') != 'CompoundStmt':
                continue
            start = body.get('range', {}).get('begin', {}).get('offset')
            end = body.get('range', {}).get('end', {})
            stop = end.get('offset')
            if isinstance(start, int) and isinstance(stop, int):
                finish = stop+end.get('tokLen', 1)
                before_finish = raw[:finish].decode(errors='replace')
                end_line = before_finish.count('\n')+1
                end_column = len(before_finish)-before_finish.rfind('\n')
                bound = (raw[start:finish].decode(errors='replace') == fn.get('body')
                         and (end_line, end_column) == (fn.get('end_line'), fn.get('end_column')))
    if not bound:
        raise ValueError('return-record C body inventory is stale or not source bound')
    base, is_ptr = _c_return_info(fn, advanced_memory=advanced_memory)
    if not is_ptr and not allow_nested_heap:
        try:
            from .aggregate_shapes import c_fields
            return {'type': base, 'fields': c_fields(base, nodes)}
        except ValueError:
            if not advanced_memory:
                raise
    from .state_shapes import c_record as state_c_record
    rec = state_c_record(fn, root, base, c_flags or (), allow_pointer_tags=True, allow_nested_heap=allow_nested_heap)
    extra_keys = ('via_box', 'box_root')
    return {'type': base, 'fields': [{'name': f['name'], 'type': f['type'], **{k: f[k] for k in extra_keys if k in f}} for f in rec['fields']]}


def _rust_record(fn, root, advanced_memory=False):
    from .extract import extract_rust, _mask_trivia, _match_brace, split_top_level, _excluded_file
    from .verify import _source, _hash
    root = Path(root).resolve()
    path = _source(root, fn)
    if fn.get('source_sha256') != _hash(path):
        raise ValueError('return-record Rust source hash is stale or missing')
    fresh = [f.to_dict() for f in extract_rust(root) if f.file == fn.get('file') and f.line == fn.get('line') and f.name == fn.get('name')]
    keys = ['body', 'params', 'return_type', 'qualified_name', 'scope_kinds', 'receiver',
            'column', 'end_line', 'end_column']
    if len(fresh) != 1 or any(fresh[0].get(k) != fn.get(k) for k in keys):
        raise ValueError('return-record Rust body/signature inventory is stale or not source bound')
    source_text = path.read_text()
    source_masked = _mask_trivia(source_text)
    source_lines = source_text.splitlines(keepends=True)
    position = sum(map(len, source_lines[:fn['line']-1])) + fn.get('column', 1)-1
    header = source_masked[position:]
    if re.match(r'fn\s+' + re.escape(fn['name']) + r'\s*<', header):
        raise ValueError('generic return-record functions unsupported')
    scopes = fn.get('scope_kinds', [])
    if scopes == ['impl']:
        associated_scope(source_text, fn)
    elif any(kind != 'mod' for kind in scopes):
        raise ValueError('return-record trait, nested or generic scopes unsupported')
    if fn.get('receiver') or fn.get('is_method'):
        raise ValueError('return-record receivers unsupported')
    nominal, is_boxed = _rust_return_info(fn, advanced_memory=advanced_memory)
    if not advanced_memory:
        from .aggregate_shapes import rust_fields
        return {'type': nominal, 'fields': rust_fields(root, nominal)}
    try:
        from .aggregate_shapes import rust_fields
        return {'type': nominal, 'fields': rust_fields(root, nominal)}
    except ValueError:
        from .state_shapes import rust_record as state_rust_record
        rec = state_rust_record(root, nominal, allow_option_tags=True, advanced_memory=True, allow_nested_heap=True)
        extra_keys = ('option_inner', 'option_kind', 'vec_role', 'vec_inner', 'vec_canonical', 'via_box', 'box_root')
        return {'type': nominal, 'fields': [{'name': f['name'], 'type': f['type'], **{k: f[k] for k in extra_keys if k in f}} for f in rec['fields']]}


def _field_width(ty):
    return 1 if ty in {'bool', 'ptr_option'} else int(ty[1:]) // 8


def plan(c, r, relation, crate_context):
    from .verify import _signature
    from .aggregate_shapes import LEAF
    req = {'kind', 'c_record', 'rust_record', 'fields', 'scalars', 'loop_bound'}
    opt = {'c_return_heap_pointer', 'rust_return_boxed', 'nested_heap_fields'}
    if not isinstance(relation, dict) or not req.issubset(set(relation)) or not set(relation).issubset(req | opt) or relation['kind'] != 'record_return':
        raise ValueError('invalid record-return relation schema')
    if type(relation['loop_bound']) != int or not 1 <= relation['loop_bound'] <= 64:
        raise ValueError('invalid record-return loop bound')
    is_heap = bool(relation.get('c_return_heap_pointer', False))
    is_rbox = bool(relation.get('rust_return_boxed', False))
    adv = is_heap or is_rbox or bool(relation.get('nested_heap_fields')) or any(f.get('type') in {'f64', 'ptr_option'} or f.get('vec_role') or f.get('via_box') for f in relation['fields'])
    allowed_fields = ADV_FIELD_TYPES if adv else FIELD_TYPES
    scopes = r.get('scope_kinds', [])
    if scopes == ['impl']:
        if r.get('receiver') or r.get('is_method') or not re.fullmatch(r'[A-Za-z_]\w*::' + re.escape(r.get('name', '')), r.get('qualified_name', '')):
            raise ValueError('record-return associated function requires a plain inherent impl')
        if not crate_context:
            raise ValueError('record-return associated functions require a Cargo module bridge')
    elif any(kind != 'mod' for kind in scopes):
        raise ValueError('record-return trait or generic scopes unsupported')
    c_expected, c_is_ptr = _c_return_info(c, advanced_memory=is_heap)
    if is_heap and not c_is_ptr:
        raise ValueError('c_return_heap_pointer requires pointer-to-record C return type')
    leaf_pat = re.compile(r'[A-Za-z_]\w*(?:@[a-z]+|\.[A-Za-z_]\w*|\[\d+\])*') if adv else LEAF
    for declaration, expected, rust in [(relation['c_record'], c_expected, False),
                                        (relation['rust_record'], _rust_return(r, advanced_memory=adv), True)]:
        if not isinstance(declaration, dict) or set(declaration) != {'type', 'fields'} or declaration['type'] != expected:
            raise ValueError('record-return declaration type mismatch')
        if not (PATH.fullmatch(expected) if rust else re.fullmatch(r'(?:struct )?[A-Za-z_]\w*', expected)):
            raise ValueError('record-return types must be plain names or paths')
        fields = declaration['fields']
        if not isinstance(fields, list) or not 1 <= len(fields) <= 12:
            raise ValueError('return records require 1..12 fields')
        for f in fields:
            if not isinstance(f, dict) or 'name' not in f or 'type' not in f or not leaf_pat.fullmatch(str(f['name'])) or f['type'] not in allowed_fields:
                raise ValueError('return-record fields must be supported types')
        if len({f['name'] for f in fields}) != len(fields):
            raise ValueError('duplicate return-record fields')
    fields = relation['fields']
    if not isinstance(fields, list) or any(not isinstance(f, dict) or not {'c_field', 'rust_field', 'type'}.issubset(set(f)) for f in fields):
        raise ValueError('invalid return-record field relation')
    for side, declaration in [('c', relation['c_record']), ('rust', relation['rust_record'])]:
        if sorted((f.get(side+'_field'), f.get('type')) for f in fields) != sorted((f['name'], f['type']) for f in declaration['fields']):
            raise ValueError('return-record relation must bijectively cover every field with matching types')
    cf, rf = copy.deepcopy(c), copy.deepcopy(r)
    cf.update(return_type='uint8_t', return_desugared_type='unsigned char')
    rf.update(return_type='u8')
    if scopes == ['impl']:
        rf.update(qualified_name=rf['name'], scope_kinds=[])
    ct, rt, output, permutation = _signature(cf, rf, relation['scalars'], crate_context=crate_context)
    allowed_inputs = (FIELD_TYPES | {'f64'}) if adv else FIELD_TYPES
    if any(ty not in allowed_inputs for ty in ct):
        raise ValueError('record-return inputs must be supported scalar types')
    return {'c_types': ct, 'r_types': rt, 'output': output, 'permutation': permutation,
            'logical_bytes': sum(_field_width(f['type']) for f in fields)}


def proposals(c, r, croot, rroot, limit=8, loop_bound=16, c_flags=None, advanced_memory=True):
    try:
        if not c_shape(c, advanced_memory=advanced_memory) or len(c.get('params', [])) != len(r.get('params', [])):
            return []
        _, is_rbox = _rust_return_info(r, advanced_memory=advanced_memory)
        _, is_ptr = _c_return_info(c, advanced_memory=advanced_memory)
        rd = _rust_record(r, rroot, advanced_memory=advanced_memory)
        has_nested = any(f.get('via_box') for f in rd['fields'])
        cd = _c_record(c, croot, c_flags, advanced_memory=advanced_memory, allow_nested_heap=has_nested)
        if len(cd['fields']) != len(rd['fields']):
            return []
        from .state_records import field_maps
        possible = field_maps(cd['fields'], rd['fields'], max(limit, 8))
        c_by_name = {f['name']: f for f in cd['fields']}
        answers = []
        for fields in possible:
            enriched = []
            for fld in fields:
                cf_meta = c_by_name.get(fld['c_field'], {})
                item = dict(fld)
                if cf_meta.get('via_box'):
                    item['c_via_box'] = True
                    item['c_box_root'] = cf_meta.get('box_root', fld['c_field'].split('.', 1)[0])
                enriched.append(item)
            for scalar_order in itertools.islice(itertools.permutations(r['params']), max(1, limit)):
                relation = {'kind': 'record_return', 'c_record': cd, 'rust_record': rd,
                            'fields': enriched, 'scalars': [{'c_arg': a['name'], 'rust_arg': b['name']}
                                                         for a, b in zip(c['params'], scalar_order)],
                            'loop_bound': loop_bound}
                if is_ptr:
                    relation['c_return_heap_pointer'] = True
                if is_rbox:
                    relation['rust_return_boxed'] = True
                if has_nested:
                    relation['nested_heap_fields'] = True
                try:
                    plan(c, r, relation, (Path(rroot) / 'Cargo.toml').is_file())
                except (ValueError, TypeError, KeyError):
                    continue
                answers.append(relation)
                if len(answers) >= limit:
                    return answers
        return answers
    except (ValueError, TypeError, KeyError, OSError):
        return []


def validate_sources(c, r, relation, croot, rroot, c_flags=None):
    plan(c, r, relation, (Path(rroot) / 'Cargo.toml').is_file())
    adv = bool(relation.get('c_return_heap_pointer')) or bool(relation.get('rust_return_boxed')) or bool(relation.get('nested_heap_fields')) or any(f.get('type') in {'f64', 'ptr_option'} or f.get('vec_role') for f in relation['fields'])
    has_nested = bool(relation.get('nested_heap_fields'))
    if _c_record(c, croot, c_flags, advanced_memory=adv, allow_nested_heap=has_nested) != relation['c_record'] or _rust_record(r, rroot, advanced_memory=adv) != relation['rust_record']:
        raise ValueError('return-record declaration relation is stale or incomplete')


def contract(relation):
    is_heap = bool(relation.get('c_return_heap_pointer'))
    value = {'schema_version': 4 if is_heap else 3, 'kind': 'logical_record_return',
             'inputs': 'every declared scalar input bit pattern; no source pointer inputs',
             'observations': ['all_logical_return_record_fields'],
             'memory': {'policy': 'heap_constructor_return_and_adapter_output' if is_heap else 'adapter_output_only', 'nonnull': True,
                        'layout': 'named fields read independently in C and Rust; bool/ptr_option serialized as 0 or 1; f64 serialized as IEEE-754 little-endian bits',
                        'padding': 'excluded from return observation',
                        'caller_satisfaction': 'source function has scalar value inputs only'},
             'termination': {'policy': 'all inputs terminate within bounded CFG exploration',
                             'block_repeat_bound': relation['loop_bound']},
             'relation': relation}
    value['sha256'] = hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()
    return value


def adapters(c, r, cpath, rpath, relation, crate_context):
    from .verify import C_CANONICAL
    spec = plan(c, r, relation, crate_context)
    ctype, rtype = relation['c_record']['type'], relation['rust_record']['type']
    is_heap = bool(relation.get('c_return_heap_pointer'))
    ct = spec['c_types']
    args = ['arg' + str(i) for i in range(len(ct))]
    ctext = '#include <stdint.h>\n#include <stdbool.h>\n#include <stdlib.h>\n#include ' + json.dumps(str(cpath)) + '\n'
    signature = ', '.join(p['type'] for p in c['params']) or 'void'
    c_ret_sig = f'{ctype} *' if is_heap else ctype
    ctext += f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{c["name"]}), {c_ret_sig} (*)({signature})), "return-record signature mismatch");\n'
    for param, ty in zip(c['params'], ct):
        if ty in {'bool', 'f64'}:
            ctext += f'_Static_assert(__builtin_types_compatible_p({param["type"]}, {C_CANONICAL[ty]}), "return-record input type mismatch");\n'
        else:
            w = _field_width(ty)
            cmp = '<' if ty[0] == 'i' else '>'
            ctext += f'_Static_assert(sizeof({param["type"]})=={w} && __builtin_classify_type(({param["type"]})0)==1 && !__builtin_types_compatible_p({param["type"]}, _Bool) && (({param["type"]})-1 {cmp} 0), "return-record input type mismatch");\n'
    for field in relation['fields']:
        cf = field['c_field']; fty = field['type']
        if field.get('c_via_box'):
            broot = field.get('c_box_root', cf.split('.', 1)[0])
            sub = cf[len(broot)+1:]
            nom = f'__typeof__((({ctype}*)0)->{broot}->{sub})'
        else:
            nom = f'__typeof__((({ctype}*)0)->{cf})'
        if fty == 'ptr_option':
            ctext += f'_Static_assert(__builtin_classify_type(({nom})0)==5, "return-record ptr field mismatch");\n'
        elif fty in {'bool', 'f64'}:
            ctext += f'_Static_assert(__builtin_types_compatible_p({nom}, {C_CANONICAL[fty]}), "return-record field type mismatch");\n'
        else:
            w = _field_width(fty)
            cmp = '<' if fty[0] == 'i' else '>'
            ctext += f'_Static_assert(sizeof({nom})=={w} && __builtin_classify_type(({nom})0)==1 && !__builtin_types_compatible_p({nom},_Bool) && (({nom})-1 {cmp} 0), "return-record field type mismatch");\n'
    params = ['uint8_t *logical'] + [C_CANONICAL[ty] + ' ' + arg for ty, arg in zip(ct, args)]
    ctext += 'uint8_t automatch_entry(' + ', '.join(params) + ') {\n'
    ccall = ', '.join('(' + p['type'] + ')(' + arg + ')' for p, arg in zip(c['params'], args))
    c_box_roots = list(dict.fromkeys(f.get('c_box_root', f['c_field'].split('.', 1)[0]) for f in relation['fields'] if f.get('c_via_box')))
    if is_heap:
        ctext += f'{ctype} *record_ptr = {c["name"]}({ccall});\n'
        ctext += 'if (!record_ptr) { return 1; }\n'
        for br in c_box_roots:
            ctext += f'if (!record_ptr->{br}) {{ return 1; }}\n'
        def c_acc(fld):
            cf = fld['c_field']
            if fld.get('c_via_box'):
                br = fld.get('c_box_root', cf.split('.', 1)[0])
                return f'record_ptr->{br}->{cf[len(br)+1:]}'
            return f'record_ptr->{cf}'
    else:
        ctext += f'{ctype} record = {c["name"]}({ccall});\n'
        def c_acc(fld):
            return f'record.{fld["c_field"]}'
    is_rbox = bool(relation.get('rust_return_boxed', False))
    r_ret_ty = f'Box<{rtype}>' if is_rbox else rtype
    rtext = 'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n#[no_mangle]\npub extern "C" fn automatch_entry('
    rtext += ', '.join(['logical: *mut u8'] + [arg + ': ' + ty for arg, ty in zip(args, ct)]) + ') -> u8 {\n'
    target = r['qualified_name'] if r.get('scope_kinds') == ['impl'] else r['name']
    rtext += 'let target: fn(' + ', '.join(p['type'] for p in r['params']) + ') -> ' + r_ret_ty + ' = ' + target + ';\n'
    rargs = [args[i] + (' as ' + p['type'] if p['type'] in {'usize', 'isize'} else '')
             for i, p in zip(spec['permutation'], r['params'])]
    rtext += ('let record = *target(' if is_rbox else 'let record = target(') + ', '.join(rargs) + ');\n'
    offset = 0
    free_sub_ptrs = list(c_box_roots)
    for field in relation['fields']:
        ty, cf, rf = field['type'], field['c_field'], field['rust_field']
        vrole = field.get('vec_role')
        width = _field_width(ty)
        if ty == 'bool':
            ctext += f'logical[{offset}] = {c_acc(field)} ? 1 : 0;\n'
            rtext += f'unsafe {{core::ptr::write_unaligned(logical.add({offset}), if record.{rf} {{1u8}} else {{0u8}});}}\n'
        elif ty == 'ptr_option':
            ctext += f'logical[{offset}] = ({c_acc(field)} != NULL) ? 1 : 0;\n'
            if vrole == 'ptr':
                vbase = rf.split('@', 1)[0]
                rtext += f'unsafe {{core::ptr::write_unaligned(logical.add({offset}), if record.{vbase}.capacity() > 0 {{1u8}} else {{0u8}});}}\n'
                free_sub_ptrs.append(cf)
            else:
                rtext += f'unsafe {{core::ptr::write_unaligned(logical.add({offset}), if record.{rf}.is_some() {{1u8}} else {{0u8}});}}\n'
        elif ty == 'f64':
            ctext += f'__builtin_memcpy(logical+{offset}, &{c_acc(field)}, 8);\n'
            rtext += f'unsafe {{core::ptr::write_unaligned(logical.add({offset}).cast::<u64>(), record.{rf}.to_bits());}}\n'
        elif vrole == 'cap':
            vbase = rf.split('@', 1)[0]
            ctext += f'__builtin_memcpy(logical+{offset}, &{c_acc(field)}, {width});\n'
            rtext += f'unsafe {{core::ptr::write_unaligned(logical.add({offset}).cast::<u64>(), record.{vbase}.capacity() as u64);}}\n'
        elif vrole == 'len':
            vbase = rf.split('@', 1)[0]
            ctext += f'__builtin_memcpy(logical+{offset}, &{c_acc(field)}, {width});\n'
            rtext += f'unsafe {{core::ptr::write_unaligned(logical.add({offset}).cast::<u64>(), record.{vbase}.len() as u64);}}\n'
        else:
            ctext += f'__builtin_memcpy(logical+{offset}, &{c_acc(field)}, {width});\n'
            rtext += f'unsafe {{core::ptr::write_unaligned(logical.add({offset}).cast::<{ty}>(), record.{rf} as {ty});}}\n'
        offset += width
    if is_heap:
        for sp in free_sub_ptrs:
            ctext += f'free(record_ptr->{sp});\n'
        ctext += 'free(record_ptr);\n'
    ctext += 'return 0;\n}\n'
    rtext += '0\n}\n}\n'
    spec['allocations'] = [{'bytes': offset, 'elements': offset, 'element': 'u8', 'mutable': True}]
    return ctext, rtext, spec


def verify(c, r, relation, croot, rroot, out, timeout_s=30, c_flags=None, crate_config=None):
    from .verify import verify_pair, _write, _tree_hashes, _hash
    out = Path(out).resolve()
    result = {'status': 'UNKNOWN', 'backend': 'logical-record-return-llvm-smt',
              'candidate': {'c': c, 'rust': r, 'argument_mapping': relation}, 'coverage_discharged': False}
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        return {**result, 'reason': 'nonempty output directory'}
    started = time.monotonic()
    try:
        before = [_tree_hashes(Path(root)) for root in (croot, rroot)]
        validate_sources(c, r, relation, croot, rroot, c_flags)
        remaining = timeout_s - (time.monotonic() - started)
        if remaining <= 0:
            raise ValueError('return-record declaration validation timeout')
        result = verify_pair(c, r, relation, croot, rroot, out, remaining, c_flags=c_flags,
                             crate_config=crate_config, _record_return_obligation=True)
        witness = result.get('counterexample', {})
        if result.get('status') == 'DIFFERENT' and witness.get('confirmed'):
            cbytes = witness['c_observation']['region_bytes'][0]
            rbytes = witness['rust_observation']['region_bytes'][0]
            rows, offset = [], 0
            for field in relation['fields']:
                ty = field['type']
                width = _field_width(ty)
                values = [int.from_bytes(bytes(data[offset:offset+width]), 'little', signed=ty.startswith('i'))
                          for data in (cbytes, rbytes)]
                if ty in {'bool', 'ptr_option'}:
                    if any(v not in (0, 1) for v in values):
                        raise ValueError('noncanonical bool/ptr_option in replayed record observation')
                    values = [bool(v) for v in values]
                rows.append({**field, 'c_value': values[0], 'rust_value': values[1],
                             'equal': values[0] == values[1]})
                offset += width
            if len(cbytes) != offset or len(rbytes) != offset:
                raise ValueError('replayed return-record observation extent mismatch')
            witness['returned_record_fields'] = rows
            witness['field_interpretation'] = 'under the hypothesized field bijection; intended translation identity remains unestablished'
            _write(out/'result.json', result)
            _write(out/'artifact-sha256.json', {str(p.relative_to(out)): _hash(p) for p in sorted(out.rglob('*'))
                                               if p.is_file() and p.name != 'artifact-sha256.json'})
        if before != [_tree_hashes(Path(root)) for root in (croot, rroot)]:
            result.update(status='UNKNOWN', source_inputs_unchanged=False,
                          reason='return-record source/build inputs changed during verification')
            from .diagnostics import diagnose
            result['diagnosis'] = diagnose(result)
            _write(out/'result.json', result)
            _write(out/'artifact-sha256.json', {str(p.relative_to(out)): _hash(p) for p in sorted(out.rglob('*'))
                                               if p.is_file() and p.name != 'artifact-sha256.json'})
    except (ValueError, TypeError, KeyError, OSError) as exc:
        out.mkdir(parents=True, exist_ok=True)
        result.update(status='UNKNOWN', reason=str(exc))
        from .diagnostics import diagnose
        result['diagnosis'] = diagnose(result)
        _write(out/'result.json', result)
        if (out/'artifact-sha256.json').exists():
            _write(out/'artifact-sha256.json', {str(p.relative_to(out)): _hash(p) for p in sorted(out.rglob('*'))
                                               if p.is_file() and p.name != 'artifact-sha256.json'})
    return result


def external_adapter(c,r,relation):
    """Safe logical field projection inside a crate which may forbid unsafe code."""
    from .external_crate import NAME
    spec=plan(c,r,relation,True);ct=spec['c_types'];args=['arg'+str(i) for i in range(len(ct))]
    params=', '.join(arg+': '+ty for arg,ty in zip(args,ct))
    target=r['qualified_name'] if r.get('scope_kinds')==['impl'] else r['name']
    rargs=[args[i]+(' as '+p['type'] if p['type'] in {'usize','isize'} else '') for i,p in zip(spec['permutation'],r['params'])]
    is_rbox = bool(relation.get('rust_return_boxed', False))
    r_ret_ty = f"Box<{relation['rust_record']['type']}>" if is_rbox else relation['rust_record']['type']
    safe='pub fn '+NAME+'('+params+') -> [u8; '+str(spec['logical_bytes'])+'] {\n'
    safe+='let target: fn('+', '.join(p['type'] for p in r['params'])+') -> '+r_ret_ty+' = '+target+';\n'
    safe+=('let record=*target(' if is_rbox else 'let record=target(')+', '.join(rargs)+');\nlet mut bytes=[0u8; '+str(spec['logical_bytes'])+'];\n'
    offset=0
    for f in relation['fields']:
        ty, rf = f['type'], f['rust_field']
        vrole = f.get('vec_role')
        width = _field_width(ty)
        if ty == 'bool':
            safe += f'bytes[{offset}]=u8::from(record.{rf});\n'
        elif ty == 'ptr_option':
            if vrole == 'ptr':
                vbase = rf.split('@', 1)[0]
                safe += f'bytes[{offset}]=if record.{vbase}.capacity()>0 {{1u8}} else {{0u8}};\n'
            else:
                safe += f'bytes[{offset}]=if record.{rf}.is_some() {{1u8}} else {{0u8}};\n'
        elif ty == 'f64':
            safe += f'bytes[{offset}..{offset+8}].copy_from_slice(&record.{rf}.to_bits().to_le_bytes());\n'
        elif vrole == 'cap':
            vbase = rf.split('@', 1)[0]
            safe += f'bytes[{offset}..{offset+8}].copy_from_slice(&(record.{vbase}.capacity() as u64).to_le_bytes());\n'
        elif vrole == 'len':
            vbase = rf.split('@', 1)[0]
            safe += f'bytes[{offset}..{offset+8}].copy_from_slice(&(record.{vbase}.len() as u64).to_le_bytes());\n'
        else:
            safe += f'bytes[{offset}..{offset+width}].copy_from_slice(&(record.{rf} as {ty}).to_le_bytes());\n'
        offset += width
    box_none_checks = [f'record.{f["rust_field"]}.is_none()' for f in relation['fields'] if f['type'] == 'ptr_option' and not f.get('vec_role')]
    if box_none_checks:
        safe += 'if ' + ' && '.join(box_none_checks) + ' { core::mem::forget(record); }\n'
    safe += 'bytes\n}\n'
    outer='#[no_mangle]\npub extern "C" fn automatch_entry(logical: *mut u8'+(', '+params if params else '')+') -> u8 {\n'
    outer+='let bytes=subject::'+NAME+'('+', '.join(args)+');\n'
    outer+='unsafe {core::ptr::copy_nonoverlapping(bytes.as_ptr(),logical,bytes.len());}\n0\n}\n'
    return {'safe_bridge':safe,'outer_bridge':outer}
