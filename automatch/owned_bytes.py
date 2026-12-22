"""Infer a lifecycle for opaque C byte handles and Rust byte-vector owners.

The domain consists of objects built by the two actual constructors.  Construction,
observation and destruction are part of the checked programs.  Neither side is
permitted to assume that the other constructor, length or destructor is correct.
"""
import json
import re
from pathlib import Path
from .extract import _mask_trivia

IDENT=r'[A-Za-z_]\w*'


def flat(s):
    return s.replace('_','').lower()


def _unique(names, keys):
    hits={n for n in names if flat(n) in keys}
    return next(iter(hits)) if len(hits)==1 else None


def proposals(c,r,croot,rroot,loop_bound):
    if r.get('scope_kinds')!=['impl'] or not re.fullmatch(IDENT+'::'+IDENT,r.get('qualified_name','')):
        return []
    owner=r['qualified_name'].split('::')[0]
    prefix=flat(owner)
    cname=flat(c['name'])
    direct=cname in (flat(r['name']),prefix+flat(r['name']))
    delegate=cname+'len'==prefix+flat(r['name']) and 'strlen' in c['body']
    copy=(flat(r['name']) in ('newlen','frombytes') and cname in
          {prefix+x for x in ('dup','copy','clone')})
    if not (direct or delegate or copy):return []
    cp=[x['type'].removeprefix('const ').strip() for x in c['params']]
    rp=[x['type'] for x in r['params']]
    recv=(r.get('receiver') or {}).get('type')
    handle=cp[0] if recv and cp else c['return_type']
    if not re.fullmatch(IDENT,handle) or flat(handle)!=prefix:return []
    rust=_mask_trivia((Path(rroot)/r['file']).read_text())
    fields=re.findall(r'\bstruct\s+'+owner+r'\s*\{\s*(?:pub\s+)?('+IDENT+r')\s*:\s*Vec\s*<\s*u8\s*>\s*,?\s*\}',rust)
    if len(fields)!=1:return []
    file=Path(croot)/c['file']
    # Select a unique implementation unit even when the subject is a header accessor.
    files=[file] if file.suffix=='.c' else sorted(file.parent.glob('*.c'))
    units=[]
    for f in files:
        text=_mask_trivia(f.read_text(errors='replace'))
        funcs=re.findall(r'\b('+IDENT+r')\s*\([^;{}()]*\)\s*\{',text)
        new=_unique(funcs,{prefix+x for x in ['newlen','frombytes','newbytes']})
        destructors=re.findall(r'\bvoid\s+('+IDENT+r')\s*\(\s*'+handle+r'\s+'+IDENT+r'\s*\)\s*\{',text)
        free=_unique(destructors,{prefix+x for x in ['free','destroy','release']})
        if new and free:units.append((f,new,free))
    if len(units)!=1:return []
    f,new,free=units[0]
    all_src='\n'.join(_mask_trivia(p.read_text(errors='replace')) for p in [f,*sorted(file.parent.glob('*.h'))])
    if not re.search(r'\btypedef\s+(?:unsigned\s+)?char\s*\*\s*'+handle+r'\s*;',all_src):return []
    length=_unique(re.findall(r'\bsize_t\s+('+IDENT+r')\s*\(',all_src),{prefix+'len',prefix+'length'})
    ctor=_unique(re.findall(r'\bfn\s+('+IDENT+r')\s*\(',rust),{'newlen','frombytes','newbytes'})
    if not length or not ctor:return []
    if not recv and r['return_type'] in ('Self',owner):
        if copy and cp==[handle] and rp==['&[u8]'] and r['name']==ctor:mode='duplicate'
        elif delegate and cp==['char *'] and rp==['&[u8]'] and r['name']==ctor:mode='from_string'
        elif not cp and not rp:mode='empty'
        elif c['name']==new and r['name']==ctor and len(cp)==2 and cp[0] in ('void *','char *','unsigned char *') and cp[1]=='size_t' and rp==['&[u8]']:mode='construct'
        else:return []
    elif recv=='&self' and cp==[handle,handle] and rp==['&'+owner] and c['return_type']=='int' and r['return_type']=='i32':
        mode='compare'
    elif recv=='&self' and not rp and len(cp)==1 and c['return_type']=='size_t' and r['return_type']=='usize' and c['name']==length:
        mode='length'
    elif recv=='&mut self' and r['return_type']=='()' and c['return_type'] in (handle,'void'):
        if (delegate or (direct and re.search(r'\b(?:strlen|strchr|strstr|strspn|strcspn)\s*\(',_mask_trivia(c['body'])))) and rp==['&[u8]'] and cp[1:]==['char *']:mode='update_string'
        elif not rp and len(cp)==1:mode='mutate'
        elif rp==['&[u8]'] and cp[1:] in (['void *','size_t'],['char *','size_t'],['unsigned char *','size_t']):mode='update'
        elif rp==['usize'] and cp[1:]==['size_t']:mode='resize'
        elif rp==['&[u8]','&[u8]'] and cp[1:]==['char *','char *','size_t']:mode='translate'
        elif rp==['&'+owner] and cp[1:]==[handle]:mode='merge'
        else:return []
    else:return []
    domain='Fresh disjoint owners, successful allocation, arbitrary binary payloads of each declared length, including embedded zero. C handle has a trailing zero. No concurrent access.'
    if mode=='duplicate':
        domain+=' Isolated, freshly initialized translation unit. Hidden sentinel pointers must be read-only throughout the module and point into private constant byte arrays.'
    if mode in ('from_string','update_string'):
        domain+=' The input C string is non-null and ends at its first zero. Its Rust slice excludes the terminator.'
    return [dict(kind='composite_contract',family='owned_bytes',mode=mode,c_handle=handle,
                 c_unit=str(f.relative_to(Path(croot))),c_new=new,c_free=free,c_len=length,
                 rust_owner=owner,rust_field=fields[0],rust_new=ctor,loop_bound=loop_bound,
                 max_length=3,other_bound=2,
                 domain=domain,
                 observations='Logical length, all live bytes, C terminator, unchanged input allocations, no live temporary or owner allocations after release. Capacity and address are private.' + (' Exact i32 return and both complete input payloads unchanged.' if mode=='compare' else ''))]


def topologies(m):
    sizes=range(1 if m['mode']=='empty' else m['max_length']+1)
    others=range(m['other_bound']+1 if m['mode'] in ('resize','translate','merge','compare','update','update_string') else 1)
    return [dict(label=f'len{n}_arg{k}',n=n,k=k) for n in sizes for k in others]


def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m):raise ValueError('invalid owner topology')
    n,k=t['n'],t['k']
    owner,vec,ctor=m['rust_owner'],m['rust_field'],m['rust_new']
    ty,new,free,length=m['c_handle'],m['c_new'],m['c_free'],m['c_len']
    mode=m['mode']
    cap=m['max_length']+m['other_bound']
    unit=Path(cpath).parent/Path(m['c_unit']).name
    cinit=f'{new}(a,{n})'
    rinit=f'{owner}::{ctor}(data)'
    ca=[];ra=[]
    c_pre='';r_pre='';c_post='';r_post=''
    if mode=='empty':
        cinit=f"{c['name']}()"
        rinit=f"{owner}::{r['name']}()"
    elif mode=='from_string':
        cinit=f"{c['name']}((const char*)a)"
    elif mode=='update_string':
        ca=['(const char*)b'];ra=['more']
    elif mode=='duplicate':
        c_pre=f'{ty} y=x;'
        c_post=f'if (x==y || {length}(y)!={n} || y[{n}]!=0) return 301; ' \
               f'for(size_t i=0;i<{n};i++)if((uint8_t)y[i]!=src[i])return 308; {free}(y);'
        ca=[]
    elif mode in ('merge','compare'):
        c_pre=f'{ty} y={new}(b,{k}); if (!y || {length}(y)!={k} || y[{k}]!=0) return 300;'
        r_pre=f'let y={owner}::{ctor}(more); if y.{vec}.len()!={k} {{return 400;}}'
        ca=['y'];ra=['&y']
        c_post=f'if ({length}(y)!={k} || y[{k}]!=0) return 301; ' \
               f'for(size_t i=0;i<{k};i++)if((uint8_t)y[i]!=arg[i])return 308; {free}(y);'
        c_pre+=f' for(size_t i=0;i<{k};i++)if((uint8_t)y[i]!=arg[i])return 312;'
        r_pre+=f' if y.{vec}.as_slice()!=more {{return 407;}}'
        r_post=f'if y.{vec}.as_slice()!=more {{return 408;}} drop(y);'
    elif mode=='translate':
        ca=['(const char*)b','(const char*)z',str(k)];ra=['more','replacement']
    elif mode=='resize':
        ca=ra=[str(k)]
    elif mode=='update':
        ca=['(const void*)b',str(k)];ra=['more']
    if mode=='duplicate':
        cinvoke=f"x={c['name']}(x); if (!x) return 302;"
        rinvoke=''
    elif mode=='compare':
        cinvoke=f"int cmp={c['name']}(x,y); _Static_assert(sizeof(cmp)==4,\"requires i32\"); memcpy(out+{cap},&cmp,4);"
        rinvoke=f"let cmp:i32=x.{r['name']}(&y); unsafe {{core::ptr::write_unaligned(out.add({cap}).cast::<i32>(),cmp);}}"
        c_post+=f' if({length}(x)!={n})return 313; for(size_t i=0;i<{n};i++)if((uint8_t)x[i]!=src[i])return 314;'
        r_post+=f' if x.{vec}.as_slice()!=data {{return 409;}}'
    elif mode in ('empty','construct','length','from_string'):
        cinvoke=rinvoke=''
    else:
        call=f"{c['name']}({', '.join(['x']+ca)})"
        cinvoke=('x='+call+'; if(!x)return 302;') if c['return_type']==ty else call+';'
        rinvoke=f"x.{r['name']}({', '.join(ra)});"
    if mode=='length':
        rust_length=f"x.{r['name']}()"
    else:rust_length=f'x.{vec}.len()'
    # Never assume a correct constructor or infer equality from a shared error.
    # Distinct error codes cannot coincide with the bounded observations.
    check=mode not in ('empty','construct','length','from_string')
    pre_c=(f'if({length}(x)!={n} || x[{n}]!=0) return 304;'
           f'for(size_t i=0;i<{n};i++)if((uint8_t)x[i]!=src[i])return 305;') if check else ''
    pre_r=f'if x.{vec}.as_slice()!=data {{return 405;}}' if check else ''
    cs=f"""#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include {json.dumps(str(unit))}
_Static_assert(sizeof(size_t)==8 && sizeof(*(({ty})0))==1,"unsupported owner layout");
__attribute__((visibility("default"))) uint64_t automatch_entry(uint8_t *src, uint8_t *arg, uint8_t *out) {{
    unsigned char a[{n+1}]={{0}}, b[{k+1}]={{0}}, z[{k+1}]={{0}};
    memcpy(a,src,{n});memcpy(b,arg,{k});memcpy(z,arg+{k},{k});
    {ty} x={cinit}; if(!x)return 303;
    {pre_c}
    {c_pre}
    {cinvoke}
    {c_post}
    for(size_t i=0;i<{n};i++)if(a[i]!=src[i])return 309;
    for(size_t i=0;i<{k};i++)if(b[i]!=arg[i] || z[i]!=arg[i+{k}])return 310;
    if (a[{n}] || b[{k}] || z[{k}])return 311;
    size_t size={length}(x);
    if(size>{cap} || x[size]!=0) return 306;
    for(size_t i=0;i<size;i++)out[i]=(uint8_t)x[i];
    {free}(x);
    return size;
}}
"""
    rs=f"""mod subject {{
include!({json.dumps(str(rpath))});
#[no_mangle]
pub unsafe extern "C" fn automatch_entry(src:*mut u8,arg:*mut u8,out:*mut u8)->u64 {{
    let data=unsafe {{core::slice::from_raw_parts(src,{n})}};
    let more=unsafe {{core::slice::from_raw_parts(arg,{k})}};
    let replacement=unsafe {{core::slice::from_raw_parts(arg.add({k}),{k})}};
    let mut x={rinit};
    {pre_r}
    {r_pre}
    {rinvoke}
    {r_post}
    let size={rust_length};
    if size>{cap} || size!=x.{vec}.len() {{return 406;}}
    for i in 0..size {{unsafe {{ *out.add(i)=x.{vec}[i]; }} }}
    drop(x);
    size as u64
}}
}}
"""
    constraints=[]
    if mode in ('from_string','update_string'):
        first=mode=='from_string'
        constraints=[dict(kind='cstring',allocation=0 if first else 1,payload_length=n if first else k)]
    alloc=[dict(bytes=size,elements=size,element='u8',mutable=mutable)
           for size,mutable in [(max(1,n+(mode=='from_string')),False),
                                (max(1,2*k,k+(mode=='update_string')),False),(cap+(4 if mode=="compare" else 0),True)]]
    return cs,rs,dict(inputs=['ptr']*3,output='u64',allocations=alloc,byte_constraints=constraints,
                      check_no_heap_leak=True,loop_bound=m['loop_bound'])

