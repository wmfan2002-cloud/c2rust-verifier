"""Single mutable record with an enum field, enum input and scalar arguments.

Selectors are total maps onto the declared variants. Extra target-only integers
are framed using the same symbolic pre-state on the source side.
"""
import json
from pathlib import Path
import re
from .extract import _mask_trivia, _excluded_file
from .state_shapes import c_record
from .finite_contracts import rust_enums
from .vector_cursor import observation_bridge

ID=r'[A-Za-z_]\w*'


def proposals(c,r,croot,rroot,loop_bound,c_flags=None):
    if (c['return_type']!='void' or r['return_type']!='()' or r.get('receiver')
            or r.get('scope_kinds') or not c.get('enum_types') or not 2<=len(c['params'])<=8
            or len(c['params'])!=len(r['params'])):return []
    cp=[x['type'].removeprefix('const ') for x in c['params']]
    rp=[x['type'] for x in r['params']]
    ct=re.fullmatch(r'((?:struct )?'+ID+r')\s*\*',cp[0])
    rt=re.fullmatch(r'&mut ('+ID+r')',rp[0])
    if not ct or not rt or cp[1] not in c['enum_types'] or not re.fullmatch(ID,rp[1]):return []
    if any(pair!=('int','i32') for pair in zip(cp[2:],rp[2:])):return []
    cv=c['enum_types'][cp[1]]
    rv=rust_enums(rroot).get(rp[1],[])
    if not 2<=len(cv)==len(rv)<=32:return []
    values=[]
    for x in cv:
        match=[y for y in rv if y['value']==x['value'] and x['name'].lower().endswith(y['name'].lower())]
        if len(match)!=1 or not 0<=x['value']<2**31:return []
        values.append(dict(c=x['name'],rust=match[0]['name'],value=x['value']))
    if len(set(v['value'] for v in values))!=len(values):return []
    try:record=c_record(c,croot,ct[1],c_flags or [],enum_field=cp[1])
    except ValueError:return []
    fields=record['fields']
    if any(f['type'] not in ('i32','enum') or not re.fullmatch(ID,f['name']) for f in fields):return []
    tags=[f['name'] for f in fields if f['type']=='enum']
    if len(tags)!=1:return []
    types=[]
    for f in Path(rroot).rglob('*.rs'):
        if not _excluded_file(f,Path(rroot)):
            types.extend(re.findall(r'\bstruct\s+'+rt[1]+r'\s*\{([^{}]*)\}',_mask_trivia(f.read_text())))
    if len(types)!=1:return []
    rf={}
    for part in types[0].strip().removesuffix(',').split(','):
        decl=re.fullmatch(r'\s*(?:pub\s+)?('+ID+r')\s*:\s*('+ID+r')\s*',part)
        if not decl or decl[1] in rf or decl[2] not in ('i32',rp[1]):return []
        rf[decl[1]]=decl[2]
    rtags=[name for name,t in rf.items() if t==rp[1]]
    if len(rtags)!=1:return []
    ints=[f['name'] for f in fields if f['type']=='i32']
    if any(rf.get(n)!='i32' for n in ints):return []
    extra=sorted(set(rf)-set(ints)-set(rtags))
    if len(rf)>16:return []
    return [dict(kind='composite_contract',family='tagged_state',c_type=ct[1],rust_type=rt[1],
        c_enum=cp[1],rust_enum=rp[1],c_tag=tags[0],rust_tag=rtags[0],shared=ints,framed=extra,
        variants=values,scalar_count=len(cp)-2,loop_bound=loop_bound,
        domain='Every declared initial and argument enum value independently, all i32 bit patterns in all scalar slots, one live exclusive record.',
        observations='Entire final logical record including tag. Target-only fields must remain unchanged.')]


def topologies(m):
    return [dict(label='all_tags')]


def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m):raise ValueError('invalid tag obligation')
    width=2+4*(len(m['shared'])+len(m['framed'])+m['scalar_count'])
    size=4*(1+len(m['shared'])+len(m['framed']))
    vs=m['variants']
    def ctag(i):
        return ''.join(f'input[{i}]=={k}?{v["c"]}:' for k,v in enumerate(vs[:-1]))+vs[-1]['c']
    def rtag(i):
        arms=', '.join(f'{k}=>{m["rust_enum"]}::{v["rust"]}' for k,v in enumerate(vs[:-1]))
        return f'match input[{i}] {{{arms}, _=>{m["rust_enum"]}::{vs[-1]["rust"]}}}'
    cb=[f'_Static_assert({v["c"]}=={v["value"]},"enum changed");' for v in vs]
    rb=[f'const _: ()=assert!({m["rust_enum"]}::{v["rust"]} as i64=={v["value"]});' for v in vs]
    cf=[f'.{m["c_tag"]}={ctag(0)}'];rf=[f'{m["rust_tag"]}:{rtag(0)}']
    ca=['&x',ctag(1)];ra=['&mut x',rtag(1)]
    names=m['shared']+m['framed']
    for k in range(len(names)+m['scalar_count']):
        off=2+4*k
        cb.append(f'int a{k};memcpy(&a{k},input+{off},4);')
        rb.append(f'let a{k}=i32::from_ne_bytes([input[{off}],input[{off+1}],input[{off+2}],input[{off+3}]]);')
        if k>=len(names):
            ca.append(f'a{k}');ra.append(f'a{k}')
        else:
            if k<len(m['shared']):cf.append(f'.{names[k]}=a{k}')
            rf.append(f'{names[k]}:a{k}')
    cb.extend([f'{m["c_type"]} x={{{",".join(cf)}}};',f'{c["name"]}({",".join(ca)});',
               f'int tag=x.{m["c_tag"]};memcpy(obs,&tag,4);'])
    rb.extend([f'let mut x={m["rust_type"]}{{{",".join(rf)}}};',f'{r["name"]}({",".join(ra)});',
               f'obs[..4].copy_from_slice(&(x.{m["rust_tag"]} as i32).to_ne_bytes());'])
    for k,name in enumerate(names):
        var=f'x.{name}' if name in m['shared'] else f'a{k}'
        off=4+4*k
        cb.append(f'memcpy(obs+{off},&{var},4);')
        rb.append(f'obs[{off}..{off+4}].copy_from_slice(&x.{name}.to_ne_bytes());')
    cs=f"""#include <stdint.h>
#include <string.h>
#include {json.dumps(str(cpath))}
_Static_assert(sizeof(int)==4,"unsupported int width");
uint64_t automatch_entry(uint8_t *input,uint8_t *obs) {{
    {' '.join(cb)}
    return 0;
}}
"""
    rs,external=observation_bridge(width,size,'\n'.join(rb+['0u64']))
    return cs,rs,dict(inputs=['ptr','ptr'],output='u64',loop_bound=m['loop_bound'],
             external=external,check_no_heap_leak=True,allocations=[dict(element='u8',bytes=w,
             elements=w,mutable=mutable) for w,mutable in [(width,False),(size,True)]])

