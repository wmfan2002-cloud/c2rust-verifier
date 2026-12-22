"""Scoped relations for signed subranges and joins of owned byte views.

Both bridges construct real owners, check the complete source and output
footprints and release all live owners. Capacity and address are private.
"""
from itertools import product
from pathlib import Path
import json
import re

from .extract import _mask_trivia
from .owned_bytes import IDENT, flat, _unique


def proposals(c, r, croot, rroot, loop_bound):
    cp = [p['type'] for p in c['params']]
    rp = [p['type'] for p in r['params']]
    if not cp or not re.fullmatch(IDENT, r['name']):
        return []
    if (r.get('scope_kinds') == ['impl'] and (r.get('receiver') or {}).get('type') == '&mut self'
            and rp == ['isize', 'isize'] and r['return_type'] == '()' and c['return_type'] == 'void'
            and cp[1:] == ['ssize_t', 'ssize_t']):
        handle = cp[0]
        owner = r['qualified_name'].partition('::')[0]
        mode = 'signed_span'
    elif (not r.get('scope_kinds') and not r.get('receiver') and
          rp == ['&[' + r['return_type'] + ']', '&[u8]']):
        owner = r['return_type']
        handle = c['return_type']
        if cp == ['char **', 'int', 'char *']:
            mode = 'string_join'
        elif cp == [handle + ' *', 'int', 'const char *', 'size_t']:
            mode = 'binary_join'
        else:
            return []
    else:
        return []
    if (not all(re.fullmatch(IDENT, name) for name in [handle, owner, c['name']])
            or flat(handle) != flat(owner)):
        return []
    prefix = flat(owner)
    operations = {flat(r['name']), prefix + flat(r['name'])}
    if mode == 'binary_join':
        operations |= {op + prefix for op in operations}
    if flat(c['name']) not in operations:
        return []
    rust = _mask_trivia((Path(rroot) / r['file']).read_text())
    fields = re.findall(r'\bstruct\s+' + owner + r'\s*\{\s*(?:pub\s+)?(' + IDENT +
                        r')\s*:\s*Vec\s*<\s*u8\s*>\s*,?\s*\}', rust)
    if len(fields) != 1:
        return []
    ctor = _unique(re.findall(r'\bfn\s+(' + IDENT + r')\s*\(', rust),
                   {'newlen', 'frombytes', 'newbytes'})
    unit = Path(croot) / c['file']
    if unit.suffix != '.c':
        return []
    src = _mask_trivia(unit.read_text())
    headers = '\n'.join(_mask_trivia(p.read_text(errors='replace')) for p in sorted(unit.parent.glob('*.h')))
    if not re.search(r'\btypedef\s+char\s*\*\s*'+handle+r'\s*;', headers + '\n' + src):
        return []
    new = _unique(re.findall(r'\b' + handle + r'\s+(' + IDENT + r')\s*\([^;{}()]*\)\s*\{', src),
                  {prefix + x for x in ('newlen', 'frombytes', 'newbytes')})
    free = _unique(re.findall(r'\bvoid\s+(' + IDENT + r')\s*\(\s*'+handle+r'\s+'+IDENT+r'\s*\)\s*\{', src),
                   {prefix + x for x in ('free', 'release', 'destroy')})
    length = _unique(re.findall(r'\bsize_t\s+(' + IDENT + r')\s*\(', headers + '\n' + src),
                     {prefix + x for x in ('len', 'length')})
    if not all((ctor, new, free, length)):
        return []
    domain = ('Actual constructors, successful allocation, no concurrent access. '
              'All input and output storage disjoint. ')
    if mode == 'signed_span':
        domain += ('Binary owners of lengths 0 through 3. Both offsets independently range '
                   'over all integers from -128 to 127 inclusive.')
    else:
        domain += ('Sequences of 0 through 2 parts, each part and separator independently 0 or 1 byte. '
                   + ('NUL-terminated payloads without interior NUL.' if mode == 'string_join' else
                      'Arbitrary octets including NUL.'))
    return [dict(kind='composite_contract', family='view_state', mode=mode, c_handle=handle,
                 c_new=new, c_free=free, c_len=length, rust_owner=owner, rust_new=ctor,
                 rust_field=fields[0], loop_bound=loop_bound, domain=domain,
                 observations='Exact length and live result bytes, C terminator, immutable inputs, '
                              'disjoint join result, no live allocations after destruction. '
                              'Capacity and numeric addresses are private.')]


def topologies(m):
    if m['mode'] == 'signed_span':
        return [dict(label=f'span_{n}', n=n) for n in range(4)]
    if m['mode'] not in ('binary_join', 'string_join'):
        raise ValueError('unknown view mode')
    return [dict(label='parts_' + ''.join(map(str, lengths)) + f'_sep_{sep}',
                 lengths=list(lengths), sep=sep)
            for k in range(3) for lengths in product(range(2), repeat=k) for sep in range(2)]


def adapters(c, r, cpath, rpath, m, t, crate):
    if not crate or t not in topologies(m):
        raise ValueError('unsupported view shape')
    owner, field, ctor = m['rust_owner'], m['rust_field'], m['rust_new']
    ty, new, free, length = m['c_handle'], m['c_new'], m['c_free'], m['c_len']
    mode = m['mode']
    cap = 3
    bindings = []
    constraints = []
    ccode = []
    rcode = []
    cleanup = []

    def bind(name, size, cstring=False):
        if cstring:
            constraints.append(dict(kind='cstring', allocation=len(bindings), payload_length=size))
        bindings.append((name, max(1, size + int(cstring)), False))
        rcode.append(f'let b_{name}=unsafe{{core::slice::from_raw_parts({name},{size})}};')

    def make(name, n):
        x = 'owned_' + name
        check = f'if (!{x} || {length}({x})!={n} || {x}[{n}]!=0 || memcmp({x},{name},{n})!=0) return 301;'
        # Constructor pointers must have provenance distinct from global
        # sentinel addresses. Require all source bytes and the guard unchanged.
        ccode.extend([f'uint8_t init_{name}[{n+1}]={{0}}; memcpy(init_{name},{name},{n});',
                      f'{ty} {x}={new}(init_{name},{n});', check])
        cleanup.append(f'if(init_{name}[{n}] || memcmp(init_{name},{name},{n})!=0)return 305;')
        return check

    if mode == 'signed_span':
        n = t['n']
        bind('src', n)
        bind('offsets', 2)
        make('src', n)
        ccode.append(f'{ty} x=owned_src; {c["name"]}(x,(int8_t)offsets[0],(int8_t)offsets[1]);')
        rcode.extend([f'let mut x={owner}::{ctor}(b_src);',
                      f'if x.{field}.as_slice()!=b_src {{return 401;}}',
                      f'x.{r["name"]}(b_offsets[0] as i8 as isize,b_offsets[1] as i8 as isize);'])
    else:
        strings = mode == 'string_join'
        k = len(t['lengths'])
        parts = []
        inputs = []
        for i, n in enumerate(t['lengths']):
            name = f'p{i}'
            bind(name, n, strings)
            if strings:
                inputs.append(f'(char*){name}')
            else:
                check = make(name,n)
                inputs.append('owned_'+name)
                cleanup.extend([check, f'{free}(owned_{name});'])
            parts.append(f'{owner}::{ctor}(b_{name})')
        bind('separator', t['sep'], strings)
        entries = ','.join(inputs) or 'NULL'
        ccode.append(f'{"char *" if strings else ty} parts[{max(1,k)}]={{{entries}}};')
        sep = '(char*)separator' if strings else f'(const char*)separator,{t["sep"]}'
        ccode.append(f'{ty} x={c["name"]}(parts,{k},{sep});')
        for i, val in enumerate(inputs):
            ccode.append(f'if (parts[{i}]!={val} || x==parts[{i}]) return 302;')
        rcode.append(f'let parts:[{owner};{k}]=[{",".join(parts)}];')
        matches = [f'if parts[{i}].{field}.as_slice()!=b_p{i} {{return 402;}}' for i in range(k)]
        rcode.extend(matches)
        rcode.append(f'let x={r["name"]}(&parts,b_separator);')
        rcode.extend(matches)
        rcode.append('drop(parts);')
    bindings.append(('out',cap,True))
    carg = ','.join(f'uint8_t *{name}' for name,_,_ in bindings)
    rarg = ','.join(f'{name}:*mut u8' for name,_,_ in bindings)
    cs = f'''#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include {json.dumps(str(cpath))}
_Static_assert(sizeof(size_t)==8 && (int8_t)255==-1, "unsupported host");
__attribute__((visibility("default"))) uint64_t automatch_entry({carg}) {{
    {' '.join(ccode)}
    if (!x) return 303;
    size_t n={length}(x);
    if (n>{cap} || x[n]!=0) return 304;
    for(size_t i=0;i<n;i++)out[i]=(uint8_t)x[i];
    {free}(x);
    {' '.join(cleanup)}
    return n;
}}
'''
    rs = f'''mod subject {{
include!({json.dumps(str(rpath))});
#[no_mangle]
pub unsafe extern "C" fn automatch_entry({rarg})->u64 {{
    {' '.join(rcode)}
    let n=x.{field}.len();
    if n>{cap} {{return 404;}}
    for i in 0..n {{unsafe {{*out.add(i)=x.{field}[i];}}}}
    drop(x);
    n as u64
}}
}}
'''
    alloc = [dict(bytes=n, elements=n, element='u8', mutable=mut) for _,n,mut in bindings]
    return cs,rs,dict(inputs=['ptr']*len(bindings), output='u64', allocations=alloc,
                     check_no_heap_leak=True, byte_constraints=constraints, loop_bound=m['loop_bound'])

