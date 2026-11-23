"""Independent flat-record relations with logical input/output state contracts.

Records are reconstructed through their declared fields. No C/Rust ABI layout,
field order, padding or transpiler provenance is assumed to match. Every proposed
field bijection is a hypothesis and must pass compiled SMT and native replay.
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

INTEGER_TYPES = {s + str(n) for s in ('i', 'u') for n in (8, 16, 32, 64)}
IDENTIFIER = re.compile(r'[A-Za-z_]\w*\Z')
PATH = re.compile(r'(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*\Z')
_DISCOVERY_CACHE = {}


def _c_pointer(param):
    from .memory import c_pointer
    text = ' '.join(param.get('type', '').split())
    match = re.fullmatch(r'(const\s+)?((?:struct\s+)?[A-Za-z_]\w*)\s*\*', text)
    if not match or c_pointer(param):
        return None
    return {'type': match[2], 'const': bool(match[1])}


def _rust_reference(param):
    text = ' '.join(param.get('type', '').split())
    match = re.fullmatch(r'&\s*(?:\x27[A-Za-z_]\w*\s+)?(mut\s+)?((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)', text)
    if not match or match[2] in INTEGER_TYPES | {'usize', 'isize', 'bool'}:
        return None
    return {'type': match[2], 'mutable': bool(match[1])}


def c_shape(fn):
    """Scheduling hint, not evidence that a record definition is supported."""
    return sum(bool(_c_pointer(p)) for p in fn.get('params', [])) == 1


def _walk(node):
    yield node
    for child in node.get('inner', []):
        yield from _walk(child)


def _c_record(fn, root, pointer, c_flags=None):
    """Use the C compiler's declarations, independently of the translator."""
    from .verify import _c_type, _source
    root = Path(root).resolve()
    source = _source(root, fn)
    cmd = ['clang', '-I', str(root), '-I', str(source.parent),
           *fn.get('compile_flags', []), *(c_flags or []), '-Xclang', '-ast-dump=json', '-fsyntax-only', str(source)]
    try:
        proc = subprocess.run(cmd, env=native_environment(), capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise ValueError('record declaration compiler unavailable: ' + str(exc)) from exc
    if proc.returncode:
        raise ValueError('record declaration compilation failed: ' + proc.stderr[-2000:])
    ast = json.loads(proc.stdout)
    nodes = list(_walk(ast))
    # A hypothesis cannot replace the body guard with a fabricated body string.
    # Bind it back to the actual compiler-located definition in the source file.
    raw = source.read_bytes()
    bound = False
    for node in nodes:
        if node.get('kind') != 'FunctionDecl' or node.get('name') != fn.get('name'):
            continue
        loc = node.get('loc', {})
        offset = loc.get('offset')
        if not isinstance(offset, int) or raw[offset:offset+len(fn['name'])].decode(errors='replace') != fn['name']:
            continue
        if raw[:offset].count(b'\n')+1 != fn.get('line'):
            continue
        for body in node.get('inner', []):
            if body.get('kind') != 'CompoundStmt':
                continue
            start = body.get('range', {}).get('begin', {}).get('offset')
            finish = body.get('range', {}).get('end', {})
            stop = finish.get('offset')
            if isinstance(start, int) and isinstance(stop, int):
                bound = raw[start:stop+finish.get('tokLen', 1)].decode(errors='replace') == fn.get('body')
    if not bound:
        raise ValueError('record C body inventory is stale or not source bound')
    records = {n.get('id'): n for n in nodes if n.get('kind') == 'RecordDecl' and n.get('completeDefinition')}
    base = pointer['type']
    if base.startswith('struct '):
        matches = [n for n in records.values() if n.get('name') == base[7:]]
    else:
        aliases = [n for n in nodes if n.get('kind') == 'TypedefDecl' and n.get('name') == base]
        ids = {ch.get('decl', {}).get('id') or ch.get('ownedTagDecl', {}).get('id')
               for alias in aliases for ch in _walk(alias)}
        matches = [n for key, n in records.items() if key in ids]
    if len(matches) != 1:
        raise ValueError('record declaration missing or ambiguous: ' + base)
    record = matches[0]
    if record.get('tagUsed') != 'struct' or any(n.get('kind') in {'PackedAttr', 'AlignedAttr', 'MaxFieldAlignmentAttr'} for n in record.get('inner', [])):
        raise ValueError('unions, packed records and explicit alignment are unsupported')
    fields = []
    for node in record.get('inner', []):
        if node.get('kind') != 'FieldDecl':
            continue
        if node.get('isBitfield') or not IDENTIFIER.fullmatch(node.get('name', '')):
            raise ValueError('anonymous and bit fields are unsupported')
        nominal = node.get('type', {}).get('qualType', '')
        if re.search(r'\b(?:const|volatile|_Atomic|restrict)\b', nominal):
            raise ValueError('qualified record fields are unsupported')
        try:
            ty = _c_type(nominal, node.get('type', {}).get('desugaredQualType', ''))
        except ValueError as exc:
            raise ValueError('record fields must be flat integers: ' + nominal) from exc
        if ty not in INTEGER_TYPES:
            raise ValueError('record fields must be initialized fixed-width integers')
        fields.append({'name': node['name'], 'type': ty})
    if not 1 <= len(fields) <= 8:
        raise ValueError('records require 1..8 flat integer fields')
    return {'type': base, 'fields': fields}


def _rust_record(fn, root, reference):
    """Conservative declaration scan; the typed constructor is compiler checked."""
    from .extract import _mask_trivia, _match_brace, split_top_level
    from .extract import extract_rust
    fresh = [f for f in extract_rust(Path(root)) if f.file == fn.get('file') and f.line == fn.get('line') and f.name == fn.get('name')]
    if len(fresh) != 1 or fresh[0].body != fn.get('body'):
        raise ValueError('record Rust body inventory is stale or not source bound')
    name = reference['type'].split('::')[-1]
    definitions = []
    for path in sorted(Path(root).rglob('*.rs')):
        if any(p in {'target', '.git'} for p in path.parts):
            continue
        text = path.read_text()
        masked = _mask_trivia(text)
        for match in re.finditer(r'\bstruct\s+' + re.escape(name) + r'\s*\{', masked):
            opening = masked.find('{', match.start())
            closing = _match_brace(text, opening)
            if closing >= len(text):
                continue
            # Representation-dependent packed accesses need a different policy.
            preceding = masked[max(0, match.start()-300):match.start()]
            if re.search(r'repr\s*\([^)]*(?:packed|align)', preceding):
                raise ValueError('packed or explicitly aligned Rust records unsupported')
            fields = []
            for field in split_top_level(masked[opening+1:closing]):
                fm = re.fullmatch(r'\s*(?:pub(?:\s*\([^)]*\))?\s+)?([A-Za-z_]\w*)\s*:\s*([iu](?:8|16|32|64))\s*', field)
                if not fm:
                    raise ValueError('Rust record fields must be plain fixed-width integers')
                fields.append({'name': fm[1], 'type': fm[2]})
            if not 1 <= len(fields) <= 8:
                raise ValueError('records require 1..8 flat integer fields')
            definitions.append({'type': reference['type'], 'fields': fields})
    if len(definitions) != 1:
        raise ValueError('Rust record declaration missing or ambiguous: ' + reference['type'])
    return definitions[0]


def _field_access_only(fn, argument, fields, language):
    """Exclude representation reads and escaping record addresses conservatively.

    Logical fields can be read/written in expressions and branches. Address
    taking, raw casts, copying whole records and pointer escapes need richer
    contracts and are rejected, including when a matched body never executes.
    """
    from .extract import _mask_trivia
    body = _mask_trivia(fn.get('body', ''))
    if not body:
        raise ValueError('record verification requires a source-bound function body')
    if re.search(r'\b(?:sizeof|_Alignof|alignof|offsetof|size_of|align_of|transmute|addr_of|addr_of_mut|addressof|__builtin_addressof|asm|union|memcpy|memcmp|memmove|memset)\b', body):
        raise ValueError('record representation or padding observations unsupported')
    if language == 'rust' and re.search(r'\bunsafe\b|\bas\s+\*|\bextern\b', body):
        raise ValueError('unsafe record representation operations unsupported')
    names = '|'.join(map(re.escape, [f['name'] for f in fields]))
    arg = re.escape(argument)
    access = (r'(?:\b' + arg + r'\s*->|\(\s*\*\s*' + arg + r'\s*\)\s*\.)\s*(?:' + names + r')\b') if language == 'c' else (r'\b' + arg + r'\s*\.\s*(?:' + names + r')\b')
    # Exclude taking a field's address: it can escape independently of the record.
    if re.search(r'&\s*(?:mut\s+)?(?:\(\s*)*(?:' + access + ')', body):
        raise ValueError('record field addresses may not escape')
    remainder = re.sub(access, 'automatch_logical_field', body)
    if re.search(r'\b' + arg + r'\b', remainder):
        raise ValueError('record pointer/reference is used outside direct logical field access')


def _score_fields(rows):
    return sum(a['c_field'].lower() == a['rust_field'].lower() for a in rows)


def proposals(c, r, croot, rroot, limit=8, loop_bound=16, c_flags=None):
    """Return bounded structural hypotheses; no field match is trusted as true."""
    try:
        cp = [(p, _c_pointer(p)) for p in c['params'] if _c_pointer(p)]
        rp = [(p, _rust_reference(p)) for p in r['params'] if _rust_reference(p)]
        if len(cp) != 1 or len(rp) != 1:
            return []
        (ca, cs), (ra, rs) = cp[0], rp[0]
        # Proposal caching is only a scheduling optimization. Verification always
        # rediscovers declarations and bodies without this cache before proving.
        ckey = ('c', str(Path(croot).resolve()), c.get('file'), c.get('source_sha256'), cs['type'], tuple(c.get('compile_flags', [])), tuple(c_flags or []))
        rkey = ('r', str(Path(rroot).resolve()), r.get('file'), r.get('source_sha256'), r.get('line'), rs['type'])
        if len(_DISCOVERY_CACHE) > 256:
            _DISCOVERY_CACHE.clear()
        if ckey not in _DISCOVERY_CACHE:
            _DISCOVERY_CACHE[ckey] = _c_record(c, croot, cs, c_flags)
        if rkey not in _DISCOVERY_CACHE:
            _DISCOVERY_CACHE[rkey] = _rust_record(r, rroot, rs)
        cd, rd = copy.deepcopy(_DISCOVERY_CACHE[ckey]), copy.deepcopy(_DISCOVERY_CACHE[rkey])
        _field_access_only(c, ca['name'], cd['fields'], 'c')
        _field_access_only(r, ra['name'], rd['fields'], 'rust')
        if len(cd['fields']) != len(rd['fields']):
            return []
        cscalar = [p for p in c['params'] if p['name'] != ca['name']]
        rscalar = [p for p in r['params'] if p['name'] != ra['name']]
        if len(cscalar) != len(rscalar):
            return []
        field_relations = []
        # Eight fields cap the complete hypothesis space at 40320 mappings.
        for perm in itertools.permutations(rd['fields']):
            if all(a['type'] == b['type'] for a, b in zip(cd['fields'], perm)):
                field_relations.append([{'c_field': a['name'], 'rust_field': b['name'], 'type': a['type']} for a, b in zip(cd['fields'], perm)])
        field_relations.sort(key=lambda rows: -_score_fields(rows))
        answers = []
        for fields in field_relations:
            for perm in itertools.islice(itertools.permutations(rscalar), max(1, limit)):
                value = {'kind': 'flat_record', 'c_arg': ca['name'], 'rust_arg': ra['name'],
                         'c_record': cd, 'rust_record': rd, 'fields': fields,
                         'scalars': [{'c_arg': a['name'], 'rust_arg': b['name']} for a, b in zip(cscalar, perm)],
                         'mutable': rs['mutable'], 'loop_bound': loop_bound}
                try:
                    plan(c, r, value, True)
                except (ValueError, TypeError, KeyError):
                    continue
                answers.append(value)
                if len(answers) >= limit:
                    return answers
        return answers
    except (ValueError, TypeError, KeyError, OSError):
        return []


def plan(c, r, relation, crate_context):
    from .verify import _signature
    keys = {'kind', 'c_arg', 'rust_arg', 'c_record', 'rust_record', 'fields', 'scalars', 'mutable', 'loop_bound'}
    if not isinstance(relation, dict) or set(relation) != keys or relation['kind'] != 'flat_record':
        raise ValueError('invalid flat record relation schema')
    if type(relation['mutable']) != bool or type(relation['loop_bound']) != int or not 1 <= relation['loop_bound'] <= 64:
        raise ValueError('invalid record mutability or loop bound')
    cp = next((p for p in c['params'] if p['name'] == relation['c_arg']), None)
    rp = next((p for p in r['params'] if p['name'] == relation['rust_arg']), None)
    cs, rs = _c_pointer(cp or {}), _rust_reference(rp or {})
    if not cs or not rs or rs['mutable'] != relation['mutable']:
        raise ValueError('record parameter shape mismatch')
    for declaration, expected, path in [(relation['c_record'], cs['type'], False), (relation['rust_record'], rs['type'], True)]:
        if not isinstance(declaration, dict) or set(declaration) != {'type', 'fields'} or declaration['type'] != expected:
            raise ValueError('record declaration type mismatch')
        if not (PATH.fullmatch(expected) if path else re.fullmatch(r'(?:struct )?[A-Za-z_]\w*', expected)):
            raise ValueError('record type must be a plain source identifier/path')
        fields = declaration['fields']
        if not isinstance(fields, list) or not 1 <= len(fields) <= 8:
            raise ValueError('record fields missing or excessive')
        names = []
        for field in fields:
            if not isinstance(field, dict) or set(field) != {'name', 'type'} or not IDENTIFIER.fullmatch(str(field['name'])) or field['type'] not in INTEGER_TYPES:
                raise ValueError('record fields must have unique names and fixed integer types')
            names.append(field['name'])
        if len(set(names)) != len(names):
            raise ValueError('duplicate record fields')
    fields = relation['fields']
    cfields = relation['c_record']['fields']
    rfields = relation['rust_record']['fields']
    if not isinstance(fields, list) or len(fields) != len(cfields) or len(fields) != len(rfields):
        raise ValueError('logical field mapping must be a complete bijection')
    if any(not isinstance(f, dict) or set(f) != {'c_field', 'rust_field', 'type'} for f in fields):
        raise ValueError('invalid logical field relation')
    if sorted((f['c_field'], f['type']) for f in fields) != sorted((f['name'], f['type']) for f in cfields) or sorted((f['rust_field'], f['type']) for f in fields) != sorted((f['name'], f['type']) for f in rfields):
        raise ValueError('logical fields must bijectively preserve integer widths and signedness')
    cf, rf = copy.deepcopy(c), copy.deepcopy(r)
    cf['params'] = [p for p in c['params'] if p['name'] != relation['c_arg']]
    rf['params'] = [p for p in r['params'] if p['name'] != relation['rust_arg']]
    cvoid = c['return_type'].split('(', 1)[0].strip() == 'void'
    rvoid = r['return_type'] == '()'
    if cvoid != rvoid:
        raise ValueError('record return kinds differ')
    if cvoid:
        cf['return_type'] = 'uint8_t'
        cf['return_desugared_type'] = 'unsigned char'
        rf['return_type'] = 'u8'
    ct, rt, output, permutation = _signature(cf, rf, relation['scalars'], crate_context=crate_context)
    if any(t not in INTEGER_TYPES | {'bool'} for t in ct):
        raise ValueError('record scalar inputs must be integers or bool')
    return {'c_scalar': cf['params'], 'r_scalar': rf['params'], 'c_types': ct, 'r_types': rt,
            'output': output, 'permutation': permutation, 'void': cvoid,
            'logical_bytes': sum(int(f['type'][1:]) // 8 for f in fields)}


def validate_sources(c, r, relation, croot, rroot, c_flags=None):
    """Do not allow supplied hypotheses to omit hidden fields or invent layouts."""
    plan(c, r, relation, (Path(rroot) / 'Cargo.toml').is_file())
    cp = next(p for p in c['params'] if p['name'] == relation['c_arg'])
    rp = next(p for p in r['params'] if p['name'] == relation['rust_arg'])
    if _c_record(c, croot, _c_pointer(cp), c_flags) != relation['c_record']:
        raise ValueError('record C declaration is stale or incomplete')
    if _rust_record(r, rroot, _rust_reference(rp)) != relation['rust_record']:
        raise ValueError('record Rust declaration is stale or incomplete')
    _field_access_only(c, relation['c_arg'], relation['c_record']['fields'], 'c')
    _field_access_only(r, relation['rust_arg'], relation['rust_record']['fields'], 'rust')


def contract(relation):
    value = {'schema_version': 3, 'kind': 'logical_flat_record',
             'inputs': 'every initialized bit pattern in every recorded integer field and every scalar input',
             'observations': ['return', 'all_final_logical_integer_fields'],
             'memory': {'policy': 'one_live_record_with_flat_integer_fields', 'nonnull': True,
                        'layout': 'C and Rust constructed independently through typed named fields',
                        'padding': 'excluded; source representation/escape operations refused',
                        'caller_satisfaction': 'separate obligation'},
             'termination': {'policy': 'all inputs terminate within bounded CFG exploration', 'block_repeat_bound': relation['loop_bound']},
             'relation': relation}
    value['sha256'] = hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()
    return value


def adapters(c, r, cpath, rpath, relation, crate_context):
    """Marshal canonical little-endian logical bytes through fixed field access."""
    from .verify import C_CANONICAL
    spec = plan(c, r, relation, crate_context)
    ct, output = spec['c_types'], spec['output']
    cin = {p['name']: f'arg{i}' for i, p in enumerate(spec['c_scalar'])}
    rin = {p['name']: f'arg{j}' for p, j in zip(spec['r_scalar'], spec['permutation'])}
    cin[relation['c_arg']] = '&record'
    rin[relation['rust_arg']] = '&mut record' if relation['mutable'] else '&record'
    ctext = '#include <stdint.h>\n#include <stdbool.h>\n#include ' + json.dumps(str(cpath)) + '\n'
    nominal_return = c['return_type'].split('(', 1)[0].strip()
    ctext += f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{c["name"]}), {nominal_return} (*)(' + ', '.join(p['type'] for p in c['params']) + ')), "record signature mismatch");\n'
    ctype, rtype = relation['c_record']['type'], relation['rust_record']['type']
    cinit, rinit, cfinal, rfinal = [], [], [], []
    offset = 0
    for f in relation['fields']:
        ty, cf, rf = f['type'], f['c_field'], f['rust_field']
        width = int(ty[1:]) // 8
        ctext += f'_Static_assert(__builtin_types_compatible_p(__typeof__((({ctype}*)0)->{cf}), {C_CANONICAL[ty]}), "record field type mismatch");\n'
        # Marshal only the named field bytes. This is fixed adapter code, not
        # permission for either original function to observe record padding.
        # The existing memory worker independently requires a little-endian host.
        cinit.append(f'__builtin_memcpy(&record.{cf}, logical+{offset}, {width});')
        rinit.append(f'{rf}: unsafe {{core::ptr::read_unaligned(logical.add({offset}).cast::<{ty}>())}}')
        cfinal.append(f'__builtin_memcpy(logical+{offset}, &record.{cf}, {width});')
        rfinal.append(f'unsafe {{core::ptr::write_unaligned(logical.add({offset}).cast::<{ty}>(), record.{rf});}}')
        offset += width
    # The C assertions below bind nominal scalar aliases to their canonical ABI.
    from .verify import _c_type
    scalar_specs = list(spec['c_scalar']) + ([] if spec['void'] else [{'type': nominal_return, 'desugared_type': c.get('return_desugared_type', '')}])
    for p in scalar_specs:
        nominal = p['type']
        ty = _c_type(nominal, p.get('desugared_type', ''))
        if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_ ]*', nominal):
            raise ValueError('unsupported record scalar nominal spelling')
        ctext += f'_Static_assert(__builtin_types_compatible_p({nominal}, {C_CANONICAL[ty]}), "record scalar alias mismatch");\n'
    cparams = ['uint8_t *logical'] + [f'{C_CANONICAL[t]} arg{i}' for i, t in enumerate(ct)]
    rparams = ['logical: *mut u8'] + [f'arg{i}: {t}' for i, t in enumerate(ct)]
    cargs = [f'({p["type"]})({cin[p["name"]]})' for p in c['params']]
    ccall = c['name'] + '(' + ', '.join(cargs) + ')'
    ctext += f'{C_CANONICAL[output]} automatch_entry(' + ', '.join(cparams) + ') {\n' + ctype + ' record;\n' + '\n'.join(cinit) + '\n'
    ctext += ccall + ';\n' if spec['void'] else C_CANONICAL[output] + ' result = ' + ccall + ';\n'
    ctext += '\n'.join(cfinal) + '\nreturn ' + ('0' if spec['void'] else 'result') + ';\n}\n'
    rtext = 'mod original {\ninclude!(' + json.dumps(str(rpath)) + ');\n#[no_mangle]\npub extern "C" fn automatch_entry(' + ', '.join(rparams) + f') -> {output} {{\n'
    rtext += f'let mut record = {rtype} {{' + ', '.join(rinit) + '};\n'
    rtext += 'let target: fn(' + ', '.join(p['type'] for p in r['params']) + ') -> ' + r['return_type'] + ' = ' + r['name'] + ';\n'
    rargs = [rin[p['name']] + (' as ' + p['type'] if p['type'] in {'usize', 'isize'} else '') for p in r['params']]
    rcall = 'target(' + ', '.join(rargs) + ')'
    rtext += rcall + ';\n' if spec['void'] else 'let result = ' + rcall + ';\n'
    rtext += '\n'.join(rfinal) + '\n' + ('0' if spec['void'] else 'result' + (' as ' + output if r['return_type'] in {'usize', 'isize'} else '')) + '\n}\n}\n'
    spec['allocations'] = [{'bytes': spec['logical_bytes'], 'elements': spec['logical_bytes'], 'element': 'u8', 'mutable': True}]
    return ctext, rtext, spec


def verify(c, r, relation, croot, rroot, out, timeout_s=30, c_flags=None, crate_config=None):
    from .verify import verify_pair, _write, _tree_hashes, _hash
    out = Path(out).resolve()
    result = {'status': 'UNKNOWN', 'backend': 'logical-flat-record-llvm-smt',
              'candidate': {'c': c, 'rust': r, 'argument_mapping': relation}, 'coverage_discharged': False}
    if out.exists() and any(out.iterdir()):
        return {**result, 'reason': 'nonempty output directory'}
    started = time.monotonic()
    before = None
    try:
        before = [_tree_hashes(Path(root)) for root in (croot, rroot)]
        validate_sources(c, r, relation, croot, rroot, c_flags)
        remaining = timeout_s - (time.monotonic() - started)
        if remaining <= 0:
            raise ValueError('record declaration validation timeout')
        result = verify_pair(c, r, relation, croot, rroot, out, remaining, c_flags=c_flags,
                             crate_config=crate_config, _record_obligation=True)
        if before != [_tree_hashes(Path(root)) for root in (croot, rroot)]:
            result.update(status='UNKNOWN', source_inputs_unchanged=False,
                          reason='record source/build inputs changed during declaration or behavior verification')
            from .diagnostics import diagnose
            result['diagnosis'] = diagnose(result)
            _write(out/'result.json', result)
            _write(out/'artifact-sha256.json', {str(p.relative_to(out)): _hash(p) for p in sorted(out.rglob('*'))
                                               if p.is_file() and p.name != 'artifact-sha256.json'})
    except (ValueError, TypeError, KeyError, OSError) as exc:
        out.mkdir(parents=True, exist_ok=True)
        result['reason'] = str(exc)
        from .diagnostics import diagnose
        result['diagnosis'] = diagnose(result)
        _write(out / 'result.json', result)
    return result
