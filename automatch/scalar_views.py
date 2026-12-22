"""Lift read-cursor contracts through scalar wrappers.

The call graph proposes a shared view and maps the request by data flow.
The actual wrappers and their callees are compiled together. No callee's
answer, frame condition or arithmetic is assumed by the solver.
"""
from pathlib import Path
import re

from . import bit_reader
from .extract import _mask_trivia, extract_rust


def _dependencies(c, r):
    """Recover a direct stateful call on both sides and its request argument."""
    if (not c.get('is_static') or len(c['params']) != 3 or
            not re.fullmatch(r'struct \w+ \*', c['params'][0]['type']) or
            [p['type'] for p in c['params'][1:]] != ['int', 'int'] or
            c['return_type'] != 'unsigned int' or
            (r.get('receiver') or {}).get('type') != '&mut self' or
            r.get('scope_kinds') != ['impl'] or
            [p['type'] for p in r['params']] != ['i32', 'i32'] or
            r['return_type'] not in ('u32', 'i32')):
        return None
    cb = _mask_trivia(c['body'])
    rb = _mask_trivia(r['body'])
    owner = re.escape(c['params'][0]['name'])
    ccalls = re.findall(r'\b(\w+)\s*\(\s*'+owner+r'\s*,\s*(\w+)\s*\)', cb)
    rcalls = re.findall(r'\bself\s*\.\s*(\w+)\s*\(\s*(\w+)\s*\)', rb)
    if len(ccalls) != 1 or len(rcalls) != 1:
        return None
    (cf, ca), (rf, ra) = ccalls[0], rcalls[0]
    if set(c['callees']) != {cf} or set(r['callees']) != {rf}:
        return None
    cp = [p['name'] for p in c['params'][1:]]
    rp = [p['name'] for p in r['params']]
    if ca not in cp or ra not in rp or len(set(cp)) != 2 or len(set(rp)) != 2:
        return None
    # Avoid silently mapping an unused scalar or rebinding the request.
    if not re.search(r'\b'+re.escape(cp[1-cp.index(ca)])+r'\b', cb):
        return None
    if not re.search(r'\b'+re.escape(rp[1-rp.index(ra)])+r'\b', rb):
        return None
    return cf, rf, cp.index(ca), rp.index(ra)


def proposals(c, r, croot, rroot, loop_bound, c_flags=None):
    deps = _dependencies(c, r)
    if deps is None or type(loop_bound) is not int or not 1 <= loop_bound <= 64:
        return []
    cf, rf, ci, ri = deps
    from .verify import _source
    try:
        src = _mask_trivia(_source(Path(croot).resolve(), c).read_text())
        _source(Path(rroot).resolve(), r)
        # Only a unique local helper on the identical state type can supply
        # the input grammar. Its body must pass the reader shape recognizer.
        ct = c['params'][0]['type'].split()[1]
        matches = re.findall(
            r'\bstatic\s+unsigned\s+int\s+'+re.escape(cf)+r'\s*\(\s*struct\s+'+
            re.escape(ct)+r'\s*\*\s*(\w+)\s*,\s*int\s+(\w+)\s*\)\s*(\{.*?^\})',
            src, re.M | re.S)
        if len(matches) != 1:
            return []
        obj, req, body = matches[0]
        static_helper = dict(c, name=cf, body=body, params=[
            dict(c['params'][0], name=obj), dict(c['params'][ci+1], name=req)])
        owner = r['qualified_name'].rsplit('::', 1)[0]
        methods = [f.to_dict() for f in extract_rust(Path(rroot))
                   if f.file == r['file'] and f.qualified_name == owner+'::'+rf]
        if len(methods) != 1:
            return []
        relations = bit_reader.proposals(static_helper, methods[0], croot, rroot,
                                         loop_bound, c_flags)
    except (ValueError, KeyError, OSError):
        return []
    out = []
    for m in relations:
        if m['operation'] not in ('consume', 'refill_consume'):
            continue
        out.append(dict(m, family='scalar_views', c_helper=cf, rust_helper=rf,
                        c_request_index=ci, rust_request_index=ri,
                        scalar_input='all i32 bit patterns',
                        result_relation={'c': 'unsigned int', 'rust':r['return_type'],
                                         'equality':'all 32 result bits'},
                        domain=m['domain']+' Independent signed 32-bit scalar, all values. '
                               'The compiled Cargo profile determines checked arithmetic.',
                        observations=m['observations']+' Compare the 32-bit result as an '
                                     'unsigned word. No claim about wider signed conversions.'))
    return out


def topologies(m):
    return bit_reader.topologies(m)


def _replace(template, old, new):
    if template.count(old) != 1:
        raise ValueError('reader bridge no longer has a unique insertion site')
    return template.replace(old, new)


def adapters(c, r, cpath, rpath, m, t, crate):
    deps = _dependencies(c, r)
    if deps != (m['c_helper'], m['rust_helper'], m['c_request_index'], m['rust_request_index']):
        raise ValueError('stale scalar data flow')
    if not crate or m['operation'] not in ('consume', 'refill_consume'):
        raise ValueError('invalid scalar cursor contract')
    # Reuse every input and output byte of the established cursor bridge.
    # Only the entry ABI and the direct invocation acquire an extra scalar.
    cs, rs, spec = bit_reader.adapters(c, r, cpath, rpath, m, t, crate)
    def arguments(index):
        return 'k,scalar' if index == 0 else 'scalar,k'
    cs = _replace(cs, 'uint8_t *dest,uint8_t *p){',
                  'uint8_t *dest,uint8_t *p,int32_t scalar){')
    rs = _replace(rs, 'dest:*mut u8,meta:*mut u8)->u64',
                  'dest:*mut u8,meta:*mut u8,scalar:i32)->u64')
    cs = _replace(cs, f"{c['name']}(&x,k)",
                  f"{c['name']}(&x,{arguments(m['c_request_index'])})")
    rs = _replace(rs, f"x.{r['name']}(k)",
                  f"x.{r['name']}({arguments(m['rust_request_index'])}) as u32")
    spec['inputs'].append('i32')
    return cs, rs, spec
