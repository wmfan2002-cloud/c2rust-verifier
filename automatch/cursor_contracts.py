"""C interior pointer pair vs Rust borrowed slice and indices.

The caller owns an arena of n payload bytes followed by an accessible zero.
The base is shared. C's extent counts from start, the Rust length from base.
All legal alias orders 0 <= start <= pos <= n are included, even EOF.
"""
import json
import re
from pathlib import Path
from .extract import _mask_trivia

IDENT=r'[A-Za-z_]\w*'


def proposals(c,r,croot,rroot,loop_bound):
    if r.get('scope_kinds')!=['impl'] or not re.fullmatch(IDENT,r['name']):return []
    receiver=(r.get('receiver') or {}).get('type')
    init=(len(c['params'])==3 and c['return_type']=='void' and
          c['params'][1]['type']=='const char *' and c['params'][2]['type'] in ('int','const int') and
          c['name'].endswith(('_init','_initialize')) and r['name']=='new' and not receiver and
          r['return_type']=='Self' and len(r['params'])==1 and
          re.fullmatch(r"&(?:'\w+\s*)?\[u8\]",r['params'][0]['type']))
    if not init and (len(c['params'])!=1 or c['return_type']!='int' or
          (receiver,r['return_type']) not in {('&mut self','i32'),('&self','bool')} or r['params'] or
          not (c['name']==r['name'] or c['name'].endswith('_'+r['name']))):return []
    cp=c['params'][0]
    ct=re.fullmatch(r'(?:const )?('+IDENT+r')\s*\*',cp['type'])
    rt=re.fullmatch('('+IDENT+r")<'\w+>::"+re.escape(r['name']), r['qualified_name'])
    if not ct or not rt:return []
    rust=_mask_trivia((Path(rroot)/r['file']).read_text())
    declarations=re.findall(r'\bstruct\s+'+rt[1]+r"\s*<'\w+>\s*\{([^{}]*)\}",rust)
    if len(declarations)!=1:return []
    fields=re.findall(r'('+IDENT+r")\s*:\s*(&\s*'\w+\s*\[u8\]|usize)\s*,",declarations[0])
    buf=[n for n,t in fields if t.startswith('&')]
    indexes={n for n,t in fields if t=='usize'}
    # The compiler will reject an incomplete initializer or mismatched receiver.
    if len(buf)!=1 or len(indexes)!=3:return []
    def role(names, choices):
        result=names & set(choices)
        return next(iter(result)) if len(result)==1 else None
    start=role(indexes,['start','begin','origin'])
    pos=role(indexes,['cursor','pos','offset','index'])
    length=role(indexes,['length','len','size'])
    if not all((start,pos,length)):return []
    cfile=Path(croot)/c['file']
    decls=[]
    for path in [cfile,*sorted(cfile.parent.glob('*.h'))]:
        decls+=re.findall(r'typedef\s+struct(?:\s+\w+)?\s*\{([^{}]*)\}\s*'+ct[1]+r'\s*;',
                         _mask_trivia(path.read_text(errors='replace')))
    if len(decls)!=1:return []
    pointers=set(re.findall(r'\bconst\s+char\s*\*\s*('+IDENT+r')\s*;',decls[0]))
    ints=set(re.findall(r'\bint\s+('+IDENT+r')\s*;',decls[0]))
    first=role(pointers,['start','begin','origin'])
    count=role(ints,['length','len','size'])
    if len(pointers)!=2 or not first or not count:return []
    cur=next(iter(pointers-{first}))
    # Additional metadata may be framed only when the C receiver cannot escape
    # and only the mapped slots occur in the body. No pointer-valued results.
    body=_mask_trivia(c['body'])
    uses=re.sub(r'\b'+re.escape(cp['name'])+r'\s*->\s*(?:'+cur+'|'+first+'|'+count+r')\b','',body)
    uses=re.sub(r'\bassert\s*\(\s*'+re.escape(cp['name'])+r'\s*\)\s*;','',uses)
    if not init and re.search(r'\b'+re.escape(cp['name'])+r'\b',uses):return []
    mode={}
    if init:
        # Framing extra fields is insufficient on an output object. Require a
        # complete field list, and check each C-only field is initialized to zero.
        rest=re.sub(r'(?:const\s+char\s*\*|void\s*\*|int\s+)'+IDENT+r'\s*;', '',decls[0])
        if rest.strip():return []
        extras=sorted((ints-{count})|set(re.findall(r'\bvoid\s*\*\s*('+IDENT+r')\s*;',decls[0])))
        mode=dict(operation='initialize',extra_zero=extras)
    elif r['return_type']=='bool':mode=dict(operation='predicate')
    return [dict(kind='composite_contract',family='borrowed_cursor',loop_bound=loop_bound,**mode,
                 c_type=ct[1],rust_type=rt[1],c_current=cur,c_start=first,c_extent=count,
                 rust_data=buf[0],rust_start=start,rust_position=pos,rust_length=length,
                 max_length=3,domain='Arbitrary octets plus readable NUL guard, C extent from start, Rust length from base',
                 observation=('Both offsets, length, owner identity, arena including guard. Extra C fields zero.' if init else
                    'Exact i32 or Boolean 0/1, both offsets, length, owner identity, arena including guard. Other C fields framed.'))]


def topologies(rel):
    if rel.get('operation')=='initialize':
        return [dict(label=f'new{n}',n=n,start=0,pos=0) for n in range(rel['max_length']+1)]
    return [dict(label=f'n{n}_s{start}_p{pos}',n=n,start=start,pos=pos)
            for n in range(rel['max_length']+1) for pos in range(n+1) for start in range(pos+1)]


def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m):raise ValueError('cursor requires an exact crate topology')
    if m.get('operation')=='predicate':
        # Clang may fold ctype into arithmetic before its source precondition
        # reaches LLVM. A signed char promoted to int is not necessarily a
        # valid unsigned-char value or EOF. Keep this obligation unresolved.
        body=_mask_trivia(c['body'])
        if re.search(r'\b(?:is(?:alnum|alpha|blank|cntrl|digit|graph|lower|print|punct|space|upper|xdigit)|to(?:lower|upper))\s*\(',body):
            raise ValueError('ctype argument domain unestablished for arbitrary signed bytes')
    n,start,pos=t['n'],t['start'],t['pos']
    # Return and position tags are disjoint bit fields. Different escape tags
    # ensure even simultaneous out-of-arena mutations cannot pass by coincidence.
    cur,first,count=m['c_current'],m['c_start'],m['c_extent']
    buf,idx,origin,length=m['rust_data'],m['rust_position'],m['rust_start'],m['rust_length']
    if m.get('operation')=='initialize':
        extra=''.join(f' && !x.{field}' for field in m['extra_zero'])
        cs=f"""#include <stdint.h>
#include <stddef.h>
#include {json.dumps(str(cpath))}
uint64_t automatch_entry(uint8_t *data) {{
    const char *base=(const char *)data;
    {m['c_type']} x;
    {c['name']}(&x,base,{n});
    return (x.{cur}==base && x.{first}==base && x.{count}=={n}{extra})?1:2;
}}
"""
        rs=f"""mod subject {{
include!({json.dumps(str(rpath))});
#[no_mangle]
pub extern "C" fn automatch_entry(data: *mut u8) -> u64 {{
    let arena = unsafe {{ core::slice::from_raw_parts(data, {n}) }};
    let x={m['rust_type']}::{r['name']}(arena);
    if x.{idx}==0 && x.{origin}==0 && x.{length}=={n} &&
       x.{buf}.len()=={n} && x.{buf}.as_ptr()==arena.as_ptr() {{1}} else {{3}}
}}
}}
"""
        return cs,rs,dict(inputs=['ptr'],output='u64',loop_bound=m['loop_bound'],
                    allocations=[dict(bytes=n+1,elements=n+1,element='u8',mutable=False)],
                    byte_constraints=[dict(kind='byte_eq',allocation=0,index=n,value=0)])
    def tag(field):
        return ''.join(f'x.{field} == base+{i} ? {i} : ' for i in range(n+1))+'254'
    cs=f"""#include <stdint.h>
#include <stddef.h>
#include {json.dumps(str(cpath))}
uint64_t automatch_entry(uint8_t *data) {{
    const char *base=(const char *)data;
    {m['c_type']} x={{ .{cur}=base+{pos}, .{first}=base+{start}, .{count}={n-start} }};
    int v={c['name']}(&x);
    uint64_t p=({tag(cur)}), s=({tag(first)});
    uint64_t ok=(x.{count}=={n-start});
    return (uint32_t)v | (p<<32) | (s<<40) | (ok<<48);
}}
"""
    # The contract requires unchanged start/extent metadata on both sides.
    # C uses 0 for invalid metadata and Rust uses 2, preventing joint invalidity.
    cs=cs.replace(f'x.{count}=={n-start}',f'x.{count}=={n-start} && x.{first}==base+{start}')
    rs=f"""mod subject {{
include!({json.dumps(str(rpath))});
#[no_mangle]
pub extern "C" fn automatch_entry(data: *mut u8) -> u64 {{
    let arena = unsafe {{ core::slice::from_raw_parts(data, {n}) }};
    let mut x={m['rust_type']} {{ {buf}:arena, {idx}:{pos}, {origin}:{start}, {length}:{n} }};
    let v: i32=x.{r['name']}() as i32;
    let p=if x.{idx}<={n} {{ x.{idx} as u64 }} else {{ 255 }};
    let s=if x.{origin}<={n} {{ x.{origin} as u64 }} else {{ 255 }};
    let ok=if x.{length}=={n} && x.{origin}=={start} && x.{buf}.len()=={n} &&
        x.{buf}.as_ptr()==arena.as_ptr() {{1u64}} else {{2u64}};
    v as u32 as u64 | (p<<32) | (s<<40) | (ok<<48)
}}
}}
"""
    return cs,rs,dict(inputs=['ptr'],output='u64',loop_bound=m['loop_bound'],
               allocations=[dict(bytes=n+1,elements=n+1,element='u8',mutable=False)],
               byte_constraints=[dict(kind='byte_eq',allocation=0,index=n,value=0)])
