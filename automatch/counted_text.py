"""Read-only counted text views classified into corresponding enums."""
import json
import re
from .extract import _mask_trivia
from .state_shapes import c_record


def proposals(c, r, croot, loop_bound):
    if len(c['params']) != 1 or [p['type'] for p in r['params']] != ['&str']:
        return []
    arg = c['params'][0]
    record = re.fullmatch(r'const (struct [A-Za-z_]\w*) \*', arg['type'])
    values = c.get('enum_types', {}).get(c['return_type'])
    variants = r.get('enum_types', {}).get(r['return_type'])
    if not record or not values or not variants or len(values) != len(variants):
        return []
    if not 2 <= len(values) <= 16 or set(c.get('callees', ())) != {'strncmp'}:
        return []
    states = []
    for rv in variants:
        matches = [cv for cv in values if cv['value'] == rv['value'] and
                   cv['name'].split('_')[-1].lower() == rv['name'].lower()]
        if len(matches) != 1:
            return []
        states.append(dict(c=matches[0]['name'], rust=rv['name'], value=rv['value']))
    if len({v['value'] for v in states}) != len(states):
        return []
    try:
        fields = c_record(c, croot, record[1], allow_opt_strings=True,
                          readonly_text=True)['tree']['fields']
    except (ValueError, OSError, KeyError):
        return []
    owners = [x['name'] for x in fields if x['shape'].get('nominal') == 'const char *']
    lengths = [x['name'] for x in fields if x['shape'].get('nominal') == 'size_t']
    if len(lengths) != 1 or len(owners)+1 != len(fields):
        return []
    # All actual uses of the view must be the pointer and byte count passed
    # to strncmp. Unused view fields are initialized and checked on return.
    body = re.sub(r'\s+', '', _mask_trivia(c['body']))
    access = re.escape(arg['name']) + r'->'
    call = r'strncmp\(' + access + r'(\w+),,' + access + lengths[0] + r'\)'
    projections = set(re.findall(call, body))
    if len(projections) != 1 or access in re.sub(call, '', body):
        return []
    start = projections.pop()
    if start not in owners or start in ('end','limit','stop'):
        return []
    ends = [n for n in owners if n in ('end','limit','stop')]
    return [dict(kind='composite_contract', family='enum_context', mode='counted_text',
                 record=record[1], rust_type=r['return_type'], states=states,
                 starts=[n for n in owners if n not in ends], ends=ends,
                 data=start, count=lengths[0], max_length=4, loop_bound=loop_bound,
                 domain='One live immutable text view. Each base pointer points to the same UTF-8 string, end pointers to its terminator. Exact byte count from 0 through max_length, no interior NUL.',
                 observations='Enum discriminant, all text bytes including NUL, every view field unchanged.')]


def adapters(c, r, cpath, rpath, m, n):
    checks = []
    init = []
    for field, expr in ([(k,'base') for k in m['starts']] +
                        [(k,'limit') for k in m['ends']] + [(m['count'],str(n))]):
        init.append(f'.{field}={expr}')
        checks.append(f'view.{field}=={expr}')
    cenum = ' && '.join(f"({s['c']}=={s['value']})" for s in m['states'])
    renum = ' && '.join(f"({m['rust_type']}::{s['rust']} as i64=={s['value']})" for s in m['states'])
    cs=f"""#include <stdint.h>
#include <stddef.h>
#include {json.dumps(str(cpath))}
_Static_assert(sizeof(size_t)==8 && {cenum}, "classification layout mismatch");
uint64_t automatch_entry(uint8_t *a, uint8_t *unchanged) {{
    const char *base=(const char*)a;
    const char *limit=base+{n};
    (void)limit;
    {m['record']} view={{{','.join(init)}}};
    uint64_t result={c['name']}(&view);
    *unchanged=({' && '.join(checks)});
    return result;
}}
"""
    rs=f"""mod subject {{
include!({json.dumps(str(rpath))});
#[no_mangle]
pub unsafe extern "C" fn automatch_entry(a:*mut u8, unchanged:*mut u8)->u64 {{
    const _: () = assert!({renum});
    // Native replay and the symbolic input grammar require valid UTF-8.
    let text=unsafe {{ core::str::from_utf8_unchecked(core::slice::from_raw_parts(a,{n})) }};
    let result={r['name']}(text);
    unsafe {{ *unchanged=1; }}
    result as u64
}}
}}
"""
    spec=dict(inputs=['ptr','ptr'], output='u64', loop_bound=m['loop_bound'],
              allocations=[dict(bytes=n+1,elements=n+1,element='u8',mutable=False),
                           dict(bytes=1,elements=1,element='u8',mutable=True)],
              byte_constraints=[dict(kind='utf8_cstring',allocation=0,payload_length=n)])
    return cs,rs,spec
