"""Relate a translation-unit-local C enum to an explicit Rust context.

Only a compiler-specialized, read-only context is accepted. No assumption that
a persistent global has its initial value, no elision of an observable write.
The return, input bytes, NUL and context postcondition are independent outputs.
"""
import json
import re
from pathlib import Path
from .extract import _mask_trivia


def _byte_name(c,r):
    # Compare predicate tokens after namespace removal and byte specialization.
    words=r.removesuffix('_byte').split('_')
    names=c.split('_')
    if len(words)<2 or len(names)<len(words):return False
    return all(a==b or (len(b)>=3 and a.startswith(b))
               for a,b in zip(names[-len(words):],words))


def _related_operation(c,r):
    """Suggest a renamed context operation when substantive name tokens survive."""
    def words(name):
        split=re.sub(r'(?<=[a-z0-9])(?=[A-Z])','_',name).lower().split('_')
        return {w for w in split if len(w)>2 and w not in
                {'get','set','with','for','from','mode','context','style','the'}}
    shared=words(c['name']) & words(r['name'])
    return c['name']==r['name'] or (len(shared)>=2 and words(r['name'])<=words(c['name']))


def proposals(c, r, croot, loop_bound):
    if (r.get('receiver') or r.get('scope_kinds') or not c.get('enum_types')
            or not r.get('params')):
        return []
    if c['return_type'] in c['enum_types'] and c['params'] and 'struct ' in c['params'][0]['type']:
        from .counted_text import proposals as counted
        return counted(c,r,croot,loop_bound)
    ps = [x['type'] for x in c['params']]
    rp = [x['type'] for x in r['params']]
    from . import borrowed_slice, paired_text
    ty=rp[0]
    boolean=c['return_type'] in ('bool','_Bool') and r['return_type']=='bool'
    same=c['name']==r['name']
    if same and ps==['const char *'] and rp==['&str'] and c['return_type'] in c['enum_types']:
        mode='enum_result'
        ty=r['return_type']
    elif paired_text.compatible(c,r):
        mode='paired_text'
    elif borrowed_slice.recognizes(c,r):
        mode='borrowed_text'
    elif (ps==['const char *'] and rp[1:]==['&str'] and c['return_type'] in c['enum_types']
          and ty==r['return_type'] and (same or r['name'] in
              {c['name']+suffix for suffix in ('_with_context','_with_style','_with_mode')})):
        mode='context_enum_result'
    elif same and ps==['const char *'] and rp[1:]==['&str'] and boolean:
        mode='predicate'
    elif ps==['const char *'] and rp[1:]==['u8'] and boolean and (same or _byte_name(c['name'],r['name'])):
        mode='byte_predicate'
    elif (ps==['const char *','size_t'] and rp[1:]==['&str','usize'] and boolean and
          (same or c['name'].endswith('_'+r['name']))):
        mode='prefix_predicate'
    elif (_related_operation(c,r) and ps==['const char *','size_t *'] and rp[1:]==['&str']
          and c['return_type']=='void' and r['return_type']=='usize'):
        mode='out_size'
    else:
        return []
    variants=r.get('enum_types',{}).get(ty)
    if not variants or not 1<len(variants)<=8:
        return []
    domain='Every declared enum value, NUL-terminated valid UTF-8 with no embedded NUL through max_length bytes. Single threaded.'
    if mode=='byte_predicate':
        domain='Every declared mode and every possible pointed byte (0..255), one live input byte. Single threaded.'
    if mode=='prefix_predicate':
        domain+=' Every prefix count from zero to the byte length, including offsets inside UTF-8 scalars.'
    src=_mask_trivia((Path(croot)/c['file']).read_text())
    globals_=set(re.findall(r'\bstatic\s+(enum\s+\w+)\s+(\w+)\s*(?:=|;)',src))
    matches=[]
    for cty, name in sorted(globals_):
        if mode in ('enum_result','context_enum_result') and cty!=c['return_type']:continue
        values=c['enum_types'].get(cty,[])
        if len(values)!=len(variants):continue
        states=[]
        for rv in variants:
            cv=[e for e in values if e['value']==rv['value'] and
                e['name'].lower().split('_')[-1]==rv['name'].lower()]
            if len(cv)!=1:break
            states.append(dict(c=cv[0]['name'],rust=rv['name'],value=rv['value']))
        if len(states)!=len(variants) or len({v['value'] for v in states})!=len(states):continue
        matches.append(dict(kind='composite_contract', family='enum_context', c_global=name,
            c_type=cty,rust_type=ty,states=states,mode=mode,max_length=0 if mode=='byte_predicate' else 4,loop_bound=loop_bound,
            domain=domain,
            observations='Return or disjoint size_t output, complete input buffer, unchanged context.'))
    if mode=='paired_text':
        for m in matches:
            m.update(max_length=3,domain='All enum states. Independently chosen lengths 0..3 with disjoint NUL terminated nonzero ASCII bytes, C locale, exact byte counts, single thread.',
                     observations='Boolean result, entire contents of both inputs and unchanged context.')
    if mode=='borrowed_text' and len(matches)==1:
        borrowed_slice.specialize(c,matches[0])
    return matches if len(matches)==1 else []


def topologies(rel):
    if rel.get('mode')=='paired_text':
        from .paired_text import cases
        return cases(rel)
    if rel.get('mode')=='borrowed_text':
        from .borrowed_slice import cases
        return cases(rel)
    if rel.get('mode')=='counted_text':
        return [dict(label=f'view_length_{n}',n=n) for n in range(rel['max_length']+1)]
    if rel.get('mode')=='prefix_predicate':
        return [dict(label=f'state_{i}_length_{n}_prefix_{k}',state=v,n=n,k=k)
                for i,v in enumerate(rel['states']) for n in range(rel['max_length']+1) for k in range(n+1)]
    return [dict(label=f'state_{i}_length_{n}',state=v,n=n)
            for i,v in enumerate(rel['states']) for n in range(rel['max_length']+1)]


def adapters(c,r,cpath,rpath,rel,t,crate):
    if not crate or t not in topologies(rel):
        raise ValueError('unknown context specialization')
    if rel['mode']=='paired_text':
        from .paired_text import generate
        return generate(c,r,cpath,rpath,rel,t)
    n=t['n']
    if rel['mode']=='counted_text':
        from .counted_text import adapters as counted
        return counted(c,r,cpath,rpath,rel,n)
    g=rel['c_global']
    mode=t['state']['c']
    ty=rel['rust_type']
    v=t['state']['rust']
    byte=rel['mode']=='byte_predicate'
    argument=f'{ty}::{v}, text'
    encode_result=''
    if rel['mode']=='borrowed_text':
        from .borrowed_slice import encode
        invoke,encode_result=encode(c,t)
    elif rel['mode']=='prefix_predicate':
        invoke=f"uint64_t ans={c['name']}((const char *)a,{t['k']});"
        argument+=f", {t['k']}"
    elif rel['mode'] in ('enum_result','context_enum_result'):
        invoke=f"uint64_t ans={c['name']}((const char *)a);"
        if rel['mode']=='enum_result':argument='text'
    elif byte or rel['mode']=='predicate':
        invoke=f"uint64_t ans={c['name']}((const char *)a);"
    else:
        invoke=f"size_t ans; {c['name']}((const char *)a,&ans);"
    cs=f"""#include <stddef.h>
#include <stdint.h>
#include {json.dumps(str(cpath))}
_Static_assert(sizeof(size_t)==8 && {mode}=={t['state']['value']}, "enum or target changed");
uint64_t automatch_entry(uint8_t *a, uint8_t *unchanged) {{
    {rel['c_type']} save = {g};
    {g} = {mode};
    {invoke}
    *unchanged = ({g} == {mode});
    {g} = save;
    return ans;
}}
"""
    # SAFETY: The only callers are the isolated replay and prefilter workers.
    # Both independently decode the domain bytes before every native call.
    # The symbolic path constrains them with the exact UTF-8 scalar grammar.
    decode='*a' if byte else f'core::str::from_utf8_unchecked(core::slice::from_raw_parts(a,{n}))'
    rs=f"""mod subject {{
include!({json.dumps(str(rpath))});
#[no_mangle]
pub unsafe extern "C" fn automatch_entry(a: *mut u8, unchanged: *mut u8) -> u64 {{
    const _: () = assert!({ty}::{v} as i64 == {t['state']['value']});
    // SAFETY: caller supplies a disjoint flag and n+1 bytes. The first n are valid UTF-8.
    let text=unsafe {{ {decode} }};
    let ans={r['name']}({argument});{encode_result}
    unsafe {{ *unchanged=1; }}
    ans as u64
}}
}}
"""
    return cs,rs,dict(inputs=['ptr','ptr'],output='u64',loop_bound=rel['loop_bound'],
        allocations=[dict(bytes=n+1,elements=n+1,element='u8',mutable=False),
                     dict(bytes=1,elements=1,element='u8',mutable=True)],
        context_frame=dict(symbol=g,value=t['state']['value']),
        byte_constraints=[] if byte else [dict(kind='utf8_cstring',allocation=0,payload_length=n)])
