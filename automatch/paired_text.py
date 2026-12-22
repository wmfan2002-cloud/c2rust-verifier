"""Two independent counted ASCII inputs. Cover every size cross-product."""
import json


def compatible(c,r):
    return (not r.get('receiver') and not r.get('scope_kinds') and
            [p['type'] for p in c.get('params',[])]==['const char *','const char *','size_t','size_t']
            and len(r.get('params',[]))==3 and [p['type'] for p in r['params'][1:]]==['&str','&str']
            and r['params'][0]['type'] in r.get('enum_types',{}) and c.get('enum_types')
            and c.get('return_type') in ('bool','_Bool') and r['return_type']=='bool')


def cases(m):
    return [dict(label=f'ctx_{i}_left_{a}_right_{b}',state=s,n=a,right=b)
            for i,s in enumerate(m['states']) for a in range(m['max_length']+1)
            for b in range(m['max_length']+1)]


def generate(c,r,cp,rp,m,t):
    a,b=t['n'],t['right']
    g=m['c_global']; st=t['state'];ev=st['c'];tv=m['rust_type']+'::'+st['rust']
    def octets(length,start):
        return ','.join(f'(1+input[{j+start}]%127)' for j in range(length))
    width=max(1,a+b)
    cs=f'''#include <stdint.h>
#include <string.h>
#include {json.dumps(str(cp))}
_Static_assert(sizeof(size_t)==8 && {ev}=={st['value']},"context ABI");
uint64_t automatch_entry(uint8_t *input, uint8_t *obs) {{
    char left[{a+1}]={{{octets(a,0)+',' if a else ''}0}};
    char right[{b+1}]={{{octets(b,a)+',' if b else ''}0}};
    char l0[{a+1}],r0[{b+1}];
    memcpy(l0,left,{a+1});memcpy(r0,right,{b+1});
    {m['c_type']} saved={g};{g}={ev};
    uint64_t answer={c['name']}(left,right,{a},{b});
    *obs=({g}=={ev});{g}=saved;
    if(memcmp(l0,left,{a+1})||memcmp(r0,right,{b+1}))return 3;
    return answer;
}}'''
    rs=f'''mod subject {{
include!({json.dumps(str(rp))});
#[no_mangle]
pub unsafe extern "C" fn automatch_entry(input:*mut u8,obs:*mut u8)->u64 {{
    const _: ()=assert!({tv} as i64=={st['value']});
    let input=unsafe{{core::slice::from_raw_parts(input,{width})}};
    let a:[u8;{a}]=[{octets(a,0)}];let b:[u8;{b}]=[{octets(b,a)}];
    // Every byte is in 1..=127 by construction, including at length zero.
    let (l,r)=unsafe{{(core::str::from_utf8_unchecked(&a),core::str::from_utf8_unchecked(&b))}};
    let ans={r['name']}({tv},l,r);
    unsafe{{*obs=1;}}
    ans as u64
}}
}}'''
    return cs,rs,dict(inputs=['ptr','ptr'],output='u64',loop_bound=m['loop_bound'],
        allocations=[dict(bytes=width,elements=width,element='u8',mutable=False),
                     dict(bytes=1,elements=1,element='u8',mutable=True)],
        context_frame=dict(symbol=g,value=st['value']))

