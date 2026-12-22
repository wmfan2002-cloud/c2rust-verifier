"""Diagnose signed record updates using full-domain safety counterexamples.

A diagnosis never authorizes proof reuse or changes a contract.  The LLVM
safety query asks whether *any* safety obligation can fail. A matching input
alone does not establish that the failure set is exactly a field boundary.
When available, Z3 checks both the concrete witness and the independent XOR
against the complete failure predicate, leaving all other fields symbolic.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys


def _explain_boundary(smt, inp, start, width, expected, timeout_ms):
    """Check equivalence to a boundary predicate, with no overflow exclusions."""
    import z3
    ctx = z3.Context()  # Per-call context, also for parallel verification.
    try:
        # Only the single-obligation byte-vector grammar emitted by our worker.
        program = re.sub(r';[^\n]*', '', smt.decode('utf-8')).strip()
        body = program.split('(assert ', 1)
        if len(body) != 2 or not body[1].endswith('(check-sat)'):
            return None
        header = body[0].strip().splitlines()
        expected_header = ['(set-logic ALL)', '(set-option :produce-models true)'] + [
            f'(declare-fun buffer0_byte{i} () (_ BitVec 8))' for i in range(len(inp))]
        if [line.strip() for line in header] != expected_header:
            return None
        expr = body[1][:-len('(check-sat)')].rstrip()
        # Refuse alternate commands injected after the assertion, including
        # options affecting other solver sessions. No quoted symbols needed.
        if not re.fullmatch(r'[\w\s()+.#=<>*:/-]+', expr, re.ASCII):
            return None
        balance = 1
        for t in expr[:-1]:
            if t == '(':
                balance += 1
            if t == ')':
                balance -= 1
            if balance < 1:
                return None
        if not expr.endswith(')') or balance != 1:
            return None
        declarations = '\n'.join(expected_header[2:])
        parsed = z3.parse_smt2_string(declarations + '\n(assert ' + expr, ctx=ctx)
        if len(parsed) != 1:
            return None
        xs = [z3.BitVec(f'buffer0_byte{i}', 8, ctx=ctx) for i in range(len(inp))]
        witness = z3.Solver(ctx=ctx)
        witness.set(timeout=timeout_ms)
        witness.add(parsed[0], *[x == b for x,b in zip(xs,inp)])
        if witness.check() != z3.sat:
            return None
        field = z3.Concat(*reversed(xs[start:start+width]))
        residual = z3.Solver(ctx=ctx)
        residual.set(timeout=timeout_ms)
        residual.add(z3.Xor(parsed[0], field == expected))
        answer = str(residual.check())
        return {'solver': 'z3', 'version': z3.get_version_string(), 'witness': 'sat',
                'failure_xor_boundary': answer, 'exact_for_saved_safety_query': answer == 'unsat'}
    except z3.Z3Exception:
        return None


def boundary_diagnosis(result, artifact_dir, timeout_ms=1000):
    """Return additional evidence only for a directly witnessed signed update."""
    if sys.byteorder != 'little' or not isinstance(result, dict):
        return None
    try:
        if result.get('status') != 'UNKNOWN' or result.get('source_inputs_unchanged') is not True:
            return None
        solver = result['solver']
        if (solver['memory_safety_query'] != 'sat' or solver['c_safe'] is not False
                or solver['rust_safe'] is not True or solver['cutoff_paths'] != 0):
            return None
        candidate = result['candidate']
        rel, c = candidate['argument_mapping'], candidate['c']
        if (rel['kind'] != 'logical_state' or rel.get('scalars') or rel.get('byte_constraints')
                or rel.get('aux_strings') or len(rel['records']) != 1 or len(c['params']) != 1):
            return None
        rec = rel['records'][0]
        if rec.get('c_by_value') or rec['c_arg'] != c['params'][0]['name']:
            return None
        m = re.fullmatch(r'\s*\{\s*' + re.escape(rec['c_arg']) +
                         r'\s*->\s*(\w+)\s*(\+\+|--)\s*;\s*\}\s*', c['body'])
        if not m:
            return None
        field, operation = m.groups()
        shape, = [f for f in rec['c_record']['tree']['fields'] if f['name'] == field]
        ty = shape['shape']
        if (ty['kind'] != 'scalar' or ty['type'] not in {'i32','i64'}
                or ty.get('nominal') not in {'int','long','long long'}):
            return None
        width = int(ty['type'][1:]) // 8
        path = Path(artifact_dir)
        adapter = (path/'adapter.c').read_text()
        offset, = re.findall(r'__builtin_memcpy\(&record0\.' + re.escape(field) +
                             r',logical\+(\d+),' + str(width) + r'\);', adapter)
        start = int(offset)
        bits = solver['unsafe_input_bits']
        if (not 0 <= start <= len(bits)-width or len(bits)>4096
                or any(type(b) != int or not 0 <= b < 256 for b in bits)):
            return None
        limit = (1 << (width * 8 - 1))
        boundary = limit-1 if operation == '++' else -limit
        if int.from_bytes(bytes(bits[start:start+width]), 'little', signed=True) != boundary:
            return None
        smt = path/'memory-safety.smt2'
        if smt.stat().st_size > 4*1024*1024:
            return None
        raw = smt.read_bytes()
        details = {'field': field, 'type': ty['type'], 'operation': operation,
                   'input_value': boundary, 'logical_byte_offset': start,
                   'safety_sha256': sha256(raw).hexdigest(),
                   'adapter_sha256': sha256(adapter.encode()).hexdigest()}
        try:
            replay = _explain_boundary(raw,bits,start,width,boundary,timeout_ms)
        except (ImportError, OSError):
            replay = None
        if replay:
            details['independent_replay'] = replay
        exact = replay and replay['exact_for_saved_safety_query']
        return dict(category='contract_safety_or_termination_unestablished',
                    detail='signed_field_boundary_verified' if exact else 'signed_field_boundary_candidate',
                    signed_boundary=details, reason=result.get('reason'),
                    next_step='Check the C update with a signed-overflow sanitizer. Keep the original domain and UNKNOWN.')
    except (ValueError,TypeError,KeyError,AttributeError,IndexError,OSError,OverflowError):
        return None

