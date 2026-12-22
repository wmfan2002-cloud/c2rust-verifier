"""Array record transformations with a checked signed-to-size index conversion."""
import json
import re
from .extract import _mask_trivia
from .state_shapes import c_record,rust_record


def proposals(c,r,croot,rroot,loop_bound,c_flags=None):
    if (r.get('receiver') or r.get('scope_kinds') or c['return_type']!='void'
          or r['return_type']!='()' or not 2<=len(c['params'])==len(r['params'])<=3
          or not c['name'].lstrip('_').endswith(r['name'])):return []
    cp,rp=c['params'],r['params']
    if cp[-1]['type']!='int' or rp[-1]['type']!='usize':return []
    # Constrain only a directly asserted nonnegative input. Never infer a
    # convenient maximum from the array length or from a failing query.
    pattern=r'^\s*\{\s*(?:(?:require|assert)\([^;]*\);\s*)*?(?:require|assert)\(\s*'+re.escape(cp[-1]['name'])+r'\s*>=\s*0\s*[,)]'
    if not re.search(pattern,_mask_trivia(c['body'])):return []
    cm=re.fullmatch(r'((?:struct )?\w+) \*',cp[0]['type'])
    rm=re.fullmatch(r'&mut (\w+)',rp[-2]['type'])
    if not cm or not rm:return []
    if len(cp)==3 and (cp[0]['type']!=cp[1]['type'] or rp[0]['type']!='&'+rm[1]):return []
    try:
        cf=c_record(c,croot,cm[1],c_flags or [])['fields']
        rf=rust_record(rroot,rm[1])['fields']
    except (OSError,ValueError):return []
    if not len(cf)==len(rf)==1 or cf[0]!=rf[0] or cf[0].get('bulk_elem')!='u32':return []
    if not 1<=cf[0]['bulk_count']<=64:return []
    return [dict(kind='composite_contract',family='array_count',loop_bound=max(loop_bound,cf[0]['bulk_count']+1),
        count=cf[0]['bulk_count'],field=cf[0]['name'],arity=len(cp)-1,c_type=cm[1],rust_type=rm[1],
        domain='Every asserted nonnegative C int (0..INT_MAX) widened to usize. Disjoint live records with every u32 lane arbitrary, including initial output.',
        observations='Complete input and output records after return, no heap leaks.')]


def topologies(m):
    # A total cover of [0, INT_MAX], with a separate overflow-safe last
    # interval. Each two-record tile spans exactly the bit width of one lane.
    step=32 if m['arity']==2 else 1
    end=m['count']*step
    return [dict(label=f'counts_{i}_{i+step-1}',lo=i,hi=i+step-1)
            for i in range(0,end,step)]+[dict(label=f'counts_ge_{end}',lo=end,hi=2**31-1)]


def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m):raise ValueError('invalid fixed-array obligation')
    size=m['count']*4
    width=size*m['arity']
    field=m['field']
    if t['hi']==2**31-1:
        c_index=f"(arg & INT_MAX) < {t['lo']} ? {t['lo']} : (arg & INT_MAX)"
        r_index=f"index.max({t['lo']})"
    else:
        mask=t['hi']-t['lo']
        if mask&(mask+1):raise ValueError('non-dyadic count interval')
        c_index=f"{t['lo']} + (arg & {mask})"
        r_index=f"{t['lo']} + (index & {mask})"
    cs=[];rs=[];ca=[];ra=[];cw=[];rw=[]
    for i in range(m['arity']):
        off=i*size
        cs.append(f"{m['c_type']} x{i}; memcpy(x{i}.{field},input+{off},{size});")
        ca.append(f'&x{i}')
        cw.append(f'memcpy(obs+{off},x{i}.{field},{size});')
        rs.append(f"let mut x{i}={m['rust_type']}{{{field}:[0;{m['count']}]}};")
        # No transmutation or dependence on repr(Rust). Only u32 arrays are copied.
        rs.append(f"unsafe {{core::ptr::copy_nonoverlapping(input.add({off}),x{i}.{field}.as_mut_ptr().cast::<u8>(),{size});}}")
        ra.append(('&mut ' if i==m['arity']-1 else '&')+f'x{i}')
        rw.append(f"unsafe {{core::ptr::copy_nonoverlapping(x{i}.{field}.as_ptr().cast::<u8>(),obs.add({off}),{size});}}")
    ctext=f"""#include <stdint.h>
#include <limits.h>
#include <string.h>
#include {json.dumps(str(cpath))}
_Static_assert(INT_MAX==2147483647 && sizeof((({m['c_type']}*)0)->{field})=={size},"wrong target");
uint64_t automatch_entry(uint8_t *input,uint8_t *obs) {{
    {' '.join(cs)}
    uint32_t arg;memcpy(&arg,input+{width},4);
    int index={c_index};
    {c['name']}({','.join(ca)},index);
    {' '.join(cw)}
    return 0;
}}
"""
    rtext=f"""mod subject {{
include!({json.dumps(str(rpath))});
#[no_mangle]
pub unsafe extern "C" fn automatch_entry(input:*mut u8,obs:*mut u8)->u64 {{
    {' '.join(rs)}
    let index=(unsafe {{ core::ptr::read_unaligned(input.add({width}).cast::<u32>()) }} & 0x7fff_ffff) as usize;
    let index={r_index};
    {r['name']}({','.join(ra)},index);
    {' '.join(rw)}
    0
}}
}}
"""
    return ctext,rtext,dict(inputs=['ptr','ptr'],output='u64',loop_bound=m['loop_bound'],
             check_no_heap_leak=True,allocations=[dict(element='u8',bytes=w,elements=w,mutable=mutable)
             for w,mutable in [(width+4,False),(width,True)]])

