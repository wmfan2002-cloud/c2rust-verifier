"""Relate a C data/capacity/length/cursor record to Vec<usize> + cursor."""
import json
import re
from pathlib import Path
from .extract import _mask_trivia

ID=r'[A-Za-z_]\w*'


def proposals(c,r,croot,rroot,loop_bound):
    if (len(c['params'])!=1 or c['return_type']!='size_t' or r['return_type']!='Option<usize>'
            or r.get('params') or (r.get('receiver') or {}).get('type')!='&mut self'
            or r.get('scope_kinds')!=['impl'] or not re.fullmatch(ID+'::'+ID,r['qualified_name'])):
        return []
    ct=re.fullmatch('('+ID+r')\s*\*',c['params'][0]['type'])
    if not ct:return []
    owner=r['qualified_name'].split('::')[0]
    rust=_mask_trivia((Path(rroot)/r['file']).read_text())
    decls=re.findall(r'\bstruct\s+'+owner+r'\s*\{([^{}]*)\}',rust)
    if len(decls)!=1:return []
    data=re.findall('('+ID+r')\s*:\s*Vec<usize>\s*,',decls[0])
    cursor=re.findall('('+ID+r')\s*:\s*usize\s*,',decls[0])
    if len(data)!=1 or len(cursor)!=1:return []
    path=Path(croot)/c['file']
    cdecls=[]
    for f in [path,*sorted(path.parent.glob('*.h'))]:
        cdecls+=re.findall(r'typedef\s+struct(?:\s+\w+)?\s*\{([^{}]*)\}\s*'+ct[1]+r'\s*;',
                        _mask_trivia(f.read_text(errors='replace')))
    if len(cdecls)!=1:return []
    fields=re.fullmatch(r'\s*size_t\s*\*\s*('+ID+r')\s*;\s*'+
             (r'size_t\s+('+ID+r')\s*;\s*')*3,cdecls[0])
    if not fields or cursor[0] not in fields.groups()[1:]:return []
    names=set(fields.groups()[1:])-{cursor[0]}
    lens=names & {'size','length','len','count'}
    caps=names & {'capacity','cap','allocated'}
    if len(lens)!=1 or len(caps)!=1:return []
    size=lens.pop();cap=caps.pop()
    p=c['params'][0]['name']
    pattern=(r'\{if\('+p+'->'+cursor[0]+'=='+p+'->'+size+r'\)return('+ID+r');return'+p+
        '->'+fields[1]+r'\['+p+'->'+cursor[0]+r'\+\+\];\}')
    sentinel=re.fullmatch(pattern,re.sub(r'\s+','',_mask_trivia(c['body'])))
    if not sentinel:return []
    return [dict(kind='composite_contract',family='vector_cursor',c_type=ct[1],rust_type=owner,
        c_data=fields[1],rust_data=data[0],length=size,capacity=cap,cursor=cursor[0],
        sentinel=sentinel[1],max_length=3,loop_bound=loop_bound,
        domain='Successful allocation. Exclusive live dense sequence of arbitrary machine words, length equals capacity, initial position in 0..=length.',
        observations='All words, cursor, buffer identity, length and capacity. Presence distinguishes exhaustion from a live word equal to the C sentinel.')]


def topologies(m):
    return [dict(label=f'n{n}_p{i}',n=n,i=i) for n in range(m['max_length']+1) for i in range(n+1)]


def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m):raise ValueError('invalid owner cursor topology')
    n,i=t['n'],t['i']
    d,v,it,length,cap=(m[k] for k in ('c_data','rust_data','cursor','length','capacity'))
    expected=i+int(i<n)
    cs=f"""#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include {json.dumps(str(cpath))}
_Static_assert(sizeof(size_t)==8 && {m['sentinel']}==SIZE_MAX,"invalid size/sentinel");
uint64_t automatch_entry(uint8_t *input, uint8_t *obs) {{
    size_t items[{max(n,1)}]={{0}};
    memcpy(items,input,{8*n});
    {m['c_type']} x={{.{d}=items,.{it}={i},.{cap}={n},.{length}={n}}};
    size_t ans={c['name']}(&x);
    obs[0]=(x.{it}=={expected} && x.{cap}=={n} && x.{length}=={n} && x.{d}==items)?1:2;
    obs[1]=({i}<{n});
    memcpy(obs+2,items,{n*8});
    return ans;
}}
"""
    width=max(1,8*n)
    output=2+8*n
    body=f"""
    let mut buffer=Vec::<usize>::with_capacity({n});
    for j in 0..{n} {{
        let mut bytes=[0u8;8];
        bytes.copy_from_slice(&input[8*j..8*j+8]);
        buffer.push(usize::from_le_bytes(bytes));
    }}
    let mut x={m['rust_type']}{{{v}:buffer,{it}:{i}}};
    let address=x.{v}.as_ptr();
    let result=x.{r['name']}();
    let ok=x.{it}=={expected} && x.{v}.len()=={n} && x.{v}.capacity()=={n} && x.{v}.as_ptr()==address;
    obs[0]=if ok {{1}} else {{3}};
    obs[1]=result.is_some() as u8;
    if ok {{
        for j in 0..{n} {{obs[2+8*j..10+8*j].copy_from_slice(&x.{v}[j].to_le_bytes());}}
    }}
    result.unwrap_or(usize::MAX) as u64
"""
    rs,external=observation_bridge(width,output,body)
    return cs,rs,dict(inputs=['ptr','ptr'],output='u64',loop_bound=m['loop_bound'],
           check_no_heap_leak=True,external=external,allocations=[dict(element='u8',bytes=k,elements=k,mutable=w)
           for k,w in [(max(1,n*8),False),(2+n*8,True)]])


def observation_bridge(width,output,body):
    """The original crate sees only safe array references. No lint overrides."""
    from .external_crate import NAME
    safe=f"pub fn {NAME}(input:&[u8;{width}],obs:&mut [u8;{output}])->u64 {{\n{body}\n}}"
    outer=f"""#[no_mangle]
pub unsafe extern "C" fn automatch_entry(input:*mut u8,obs:*mut u8)->u64 {{
    // SAFETY: the memory spec requires two valid disjoint byte arrays.
    unsafe {{subject::{NAME}(&*(input as *const [u8;{width}]),&mut *(obs as *mut [u8;{output}]))}}
}}
"""
    return 'mod subject {\n'+safe+'\n}\n'+outer,dict(safe_bridge=safe,outer_bridge=outer)
