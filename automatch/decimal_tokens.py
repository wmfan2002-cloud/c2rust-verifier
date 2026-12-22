"""Infer decimal token grammars from parser bodies, typed outputs and delimiters.

Generator variables cover every decimal digit and every payload octet. Both
sides reconstruct the same input. A successful parse must return the actual
borrow or end pointer, not a byte-equal value in a different allocation.
"""
import json
import re
from pathlib import Path
from .extract import _mask_trivia
from .vector_cursor import observation_bridge


def _cursor(c,r,cr,rr):
    ct=re.fullmatch(r'(\w+) \*',c['params'][0]['type'])
    owner=re.fullmatch(r"(\w+)<'\w+>::\w+",r['qualified_name'])
    if not ct or not owner or r.get('scope_kinds')!=['impl']:return
    f=Path(cr)/c['file']
    sources=[f,*sorted(f.parent.glob('*.h'))]
    raw='\n'.join(_mask_trivia(x.read_text()) for x in sources)
    decl=re.findall(r'typedef\s+struct(?:\s+\w+)?\s*\{([^{}]+)\}\s*'+ct[1]+r'\s*;',raw)
    if len(decl)!=1:return
    fields=re.findall(r'\b(const\s+char\s*\*|void\s*\*|int\s+)\s*(\w+)\s*;',decl[0])
    if len(fields)!=decl[0].count(';') or len(fields)!=5:return
    ptrs={k for t,k in fields if t.startswith('const')}
    ints={k for t,k in fields if t.startswith('int')}
    other=[k for t,k in fields if t.startswith('void')]
    if (len(ptrs),len(ints),len(other))!=(2,2,1):return
    text=_mask_trivia((Path(rr)/r['file']).read_text())
    defs=re.findall(r'\bstruct\s+'+owner[1]+r"\s*<'\w+>\s*\{([^{}]*)\}",text)
    if len(defs)!=1:return
    slots=re.findall(r"(\w+)\s*:\s*(&\s*'\w+\s*\[u8\]|usize)",defs[0])
    bufs=[k for k,t in slots if t.startswith('&')]
    ix={k for k,t in slots if t=='usize'}
    if len(bufs)!=1 or len(ix)!=3:return
    def role(names,choices):
        hit=names.intersection(choices)
        return next(iter(hit)) if len(hit)==1 else None
    start=role(ptrs&ix,['start','begin','origin'])
    n=role(ints&ix,['len','size','length'])
    if not start or not n:return
    return dict(ct=ct[1],rt=owner[1],start=start,length=n,buf=bufs[0],
                pos=next(iter(ix-{start,n})),cur=next(iter(ptrs-{start})),
                extra=next(iter(ints-{n})),opaque=other[0])


def proposals(c,r,croot,rroot,loop_bound):
    cp=[p['type'] for p in c['params']]
    rp=[p['type'] for p in r['params']]
    if len(cp) not in (2,3) or not r['return_type'].startswith('Option<'):return []
    ret=re.sub(r'\s+','',r['return_type'])
    src=c['body'];rs=r['body']
    m=dict(kind='composite_contract',family='decimal_tokens',loop_bound=loop_bound,max_digits=4)
    if cp[0]=='const char *' and rp==['&[u8]','usize'] and not r.get('receiver'):
        if not (re.search(r'\bisdigit\s*\(',src) and 'is_ascii_digit' in rs and
                re.search(r'\*=\s*10\b',src) and 'checked_mul(10)' in rs):return []
        if cp[1:]==['int *'] and c['return_type']=='const char *' and ret=='Option<(usize,usize)>':
            ds=re.findall(r"==\s*'([^0-9'\\])'",src)
            if len(ds)!=1 or not ds[0].isascii() or ("b'"+ds[0]+"'") not in rs:return []
            m.update(mode='extent',delimiter=ord(ds[0]))
        elif cp[1:]==['const char **','long *'] and c['return_type'] in ('long','int') and ret=='Option<(i64,usize)>' and "'-'" in src and "b'-'" in rs:
            m.update(mode='number',delimiter=0)
        else:return []
    elif (not rp and (r.get('receiver') or {}).get('type') in ('&self','&mut self')
          and c['return_type']=='int' and c['name'].endswith(r['name'])):
        layout=_cursor(c,r,croot,rroot)
        if not layout:return []
        m.update(layout=layout)
        if cp[1:]==['long *'] and ret=='Option<i64>':
            # Derive the opening byte from the guard's definition and closing
            # byte from the checked endpoint, never from an observed output.
            guard=re.search(r'if\s+!self\.(\w+)\(\)',rs)
            close=re.findall(r"==\s*'([^0-9'\\])'",src)
            if not guard or len(close)!=1 or ("b'"+close[0]+"'") not in rs:return []
            text=(Path(rroot)/r['file']).read_text()
            op=re.findall(r'\bfn\s+'+guard[1]+r"\s*\(&self\)\s*->\s*bool\s*\{[^{}]*==\s*Some\(b'(.)'\)",text)
            if len(op)!=1 or not op[0].isascii() or not close[0].isascii():return []
            m.update(mode='wrapped',opening=ord(op[0]),delimiter=ord(close[0]))
        elif cp[1:]==['const char **','int *'] and re.fullmatch(r"Option<&(?:'\w+)?\[u8\]>",ret):
            common=set(c.get('callees',()))-{'__assert_rtn','__builtin_expect'}
            text=(Path(croot)/c['file']).read_text()
            ds=[]
            for name in common:
                bodies=re.findall(r'\b'+re.escape(name)+r'\s*\([^{};]*\)\s*\{([^{}]*)\}',text)
                for body in bodies:
                    if 'isdigit' in body:ds.extend(re.findall(r"==\s*'([^0-9'\\])'",body))
            if len(set(ds))!=1 or not ds[0].isascii() or 'checked_add' not in rs:return []
            m.update(mode='payload',delimiter=ord(ds[0]))
        else:return []
    else:return []
    mode=m['mode']
    m['domain']=('Fresh input starting at offset zero. '+(
        'One ASCII length digit, delimiter and exactly 0..4 arbitrary payload bytes.' if mode=='payload' else
        'One to four ASCII decimal digits including leading zeros, followed by the recorded delimiter. '+
        ('All sign choices (no sign or minus).' if mode in ('number','wrapped') else 'Unsigned.'))+
        (' Cursor starts at the beginning, extent equals input length, remaining metadata zero.' if 'layout' in m else '')+
        ' Successful token grammar only, standard C locale, disjoint outputs. LP64.')
    m['observations']='Require success, exact numeric result or logical borrowed range, exact end where returned, unchanged input bytes and full receiver frame. No escape of local storage.'
    return [m]


def topologies(m):
    if m['mode']=='payload':
        return [dict(label=f'payload_{n}',n=n,neg=False) for n in range(5)]
    return [dict(label=f'width_{n}_negative_{int(neg)}',n=n,neg=neg)
            for n in range(1,m['max_digits']+1)
            for neg in ([False,True] if m['mode'] in ('number','wrapped') else [False])]


def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m):raise ValueError('invalid token topology')
    n=t['n'];mode=m['mode']
    if mode=='payload':
        expr=[str(48+n),str(m['delimiter'])]+[f'input[{i}]' for i in range(n)]
    else:
        expr=([str(m['opening'])] if mode=='wrapped' else [])+(['45'] if t['neg'] else [])
        expr.extend(f'(48+input[{i}]%10)' for i in range(n))
        expr.append(str(m['delimiter']))
    k=len(expr)
    cs=[f'uint8_t raw[{k}]={{{",".join(expr)}}};const char *s=(const char *)raw;']
    rs=[f'let raw:[u8;{k}]=[{",".join(expr)}];let s=&raw[..];']
    if 'layout' in m:
        z=m['layout']
        pos=z['pos'];origin=z['start'];cur=z['cur'];ln=z['length'];buf=z['buf']
        cs.append(f'{z["ct"]} x={{.{origin}=s,.{cur}=s,.{ln}={k}}};')
        rs.append(f'let mut x={z["rt"]}{{{pos}:0,{origin}:0,{ln}:{k},{buf}:s}};')
        rc=f'x.{r["name"]}()'
        cscheck=f'if(x.{origin}!=s||x.{cur}!=s||x.{ln}!={k}||x.{z["opaque"]}||x.{z["extra"]}) return 303;'
        rscheck=f'if x.{pos}!=0 || x.{origin}!=0 || x.{ln}!={k} || x.{buf}.as_ptr()!=s.as_ptr() || x.{buf}.len()!={k} {{return 403;}}'
    else:
        rc=f'{r["name"]}(s,0)'
        cscheck=rscheck=''
    rs.append(f'let Some(value)={rc} else {{return 401;}};')
    f=c['name']
    if mode=='wrapped':
        cs.append(f'long v=LONG_MIN;if({f}(&x,&v)!=1)return 301;')
        rval='value'
    elif mode=='payload':
        cs.append(f'int v=-1;const char *p=NULL;if({f}(&x,&p,&v)!=1||p!=s+2||v!={n})return 301;')
        rs.append(f'if value.len()!={n} || value.as_ptr()!=s.as_ptr().wrapping_add(2) {{return 402;}}')
        rval='value.len()'
    elif mode=='extent':
        cs.append(f'int v=-1;const char *p={f}(s,&v);if(p!=s+{k}||v<0)return 301;')
        rs.append(f'if value.0!={k} {{return 402;}}')
        rval='value.1'
    elif mode=='number':
        cs.append(f'long v=LONG_MIN;const char *p=NULL;if({f}(s,&p,&v)!=1||p!=s+{k-1})return 301;')
        rs.append(f'if value.1!={k-1} {{return 402;}}')
        rval='value.0'
    else: raise ValueError('unsupported token mode')
    cs.append(cscheck)
    cs.extend(f'if(raw[{i}]!={a})return 304;' for i,a in enumerate(expr))
    cs.append('uint64_t word=(uint64_t)v; memcpy(obs,&word,8);return 0;')
    rs.extend([rscheck,f'obs.copy_from_slice(&(({rval}) as u64).to_ne_bytes());0'])
    ctext=f'''#include <stdint.h>
#include <limits.h>
#include <string.h>
#include {json.dumps(str(cpath))}
_Static_assert(sizeof(long)==8 && sizeof(int)==4 && sizeof(size_t)==8 && '0'==48,"ABI");
uint64_t automatch_entry(uint8_t *input,uint8_t *obs) {{
    {" ".join(cs)}
}}'''
    rust,external=observation_bridge(max(1,n),8,'\n'.join(rs))
    return ctext,rust,dict(inputs=['ptr','ptr'],output='u64',loop_bound=m['loop_bound'],external=external,
       check_no_heap_leak=True,allocations=[dict(element='u8',bytes=w,elements=w,mutable=mutable)
                                           for w,mutable in [(max(1,n),False),(8,True)]])

