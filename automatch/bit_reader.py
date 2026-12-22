"""Relate a read cursor and writable destination triple to two Rust slices.

The input domain is derived from the source assertions and the C shift width.
The C-only nested integer tables are arbitrary and have an exact frame.
"""
import json
import re
from pathlib import Path
from .extract import _mask_trivia
from .state_shapes import c_record

ID=r'[A-Za-z_]\w*'

def _operation(body,obj,arg,word,count):
    b=re.sub(r'\s+','',_mask_trivia(body))
    cnt=obj+'->'+count
    if (b.startswith('{assert('+arg+'>=0&&'+arg+'<=32);') and
        'while('+cnt+'<'+arg+')' in b and cnt+'+=8;' in b and b.endswith('assert('+cnt+'<=32);}')):
        return 'refill'
    consume=re.sub(r'^\{unsignedint\w+;', '{',b)
    if (consume.startswith('{assert('+arg+'>=0&&'+arg+'<='+cnt+');') and
        obj+'->'+word+'>>='+arg+';' in b and cnt+'-='+arg+';' in b):
        return 'consume'


def _classify(c,source,word,count):
    obj,arg=[p['name'] for p in c['params']]
    kind=_operation(c['body'],obj,arg,word,count)
    if kind:return kind
    # Pure composition of one refill and one consume on the same pair of arguments.
    b=re.sub(r'\s+','',_mask_trivia(c['body']))
    call=r'('+ID+r')\('+obj+','+arg+r'\);'
    steps=re.fullmatch(r'\{'+call+'return'+call+r'\}',b)
    if not steps:return None
    for func,expected in zip(steps.groups(),('refill','consume')):
        definitions=re.findall(r'\b'+func+r'\s*\(\s*struct\s+\w+\s*\*\s*('+ID+
            r')\s*,\s*int\s+('+ID+r')\s*\)\s*(\{.*?^\})',source,re.M|re.S)
        if len(definitions)!=1:return None
        a,b,body=definitions[0]
        if _operation(body,a,b,word,count)!=expected:return None
    return 'refill_consume'


def proposals(c,r,croot,rroot,loop_bound,c_flags=None):
    if (len(c['params'])!=2 or c['params'][1]['type']!='int' or not c.get('is_static')
        or [a['type'] for a in r['params']]!=['i32'] or (r.get('receiver') or {}).get('type')!='&mut self'
        or r.get('scope_kinds')!=['impl'] or (c['return_type'],r['return_type']) not in [('void','()'),('unsigned int','u32')]
        or not (c['name']==r['name'] or c['name'].endswith('_'+r['name']))):return []
    ct=re.fullmatch(r'(struct \w+) \*',c['params'][0]['type'])
    owner=re.fullmatch('('+ID+r")<'\w+>::"+ID,r['qualified_name'])
    if not ct or not owner:return []
    rust=_mask_trivia((Path(rroot)/r['file']).read_text())
    declarations=re.findall(r'\bstruct\s+'+owner[1]+r"\s*<'\w+>\s*\{([^{}]*)\}",rust)
    if len(declarations)!=1:return []
    parts=[s.split(':',1) for s in re.sub(r'\s+','',declarations[0]).rstrip(',').split(',')]
    if len(parts)!=7 or any(len(x)!=2 or not re.fullmatch(ID,x[0]) for x in parts):return []
    names=[x[0] for x in parts]
    if not re.fullmatch(r"&'\w+\[u8\],usize,u32,i32,bool,&'\w+mut\[u8\],usize",','.join(x[1] for x in parts)):return []
    try:record=c_record(c,croot,ct[1],c_flags or [],byte_cursors=True,compact_arrays=True)
    except (OSError,ValueError):return []
    fields=record['tree']['fields']
    if [f['shape'].get('nominal') for f in fields[:8]]!=['const unsigned char *']*2+['unsigned int','int','int']+['unsigned char *']*3:return []
    keys=[f['name'] for f in fields]
    if (keys[2:5]!=names[2:5] or keys[1]!=keys[0]+'_end' or
        keys[5]!=keys[6]+'_start' or keys[7]!=keys[6]+'_end'):return []
    src=_mask_trivia((Path(croot)/c['file']).read_text())
    operation=_classify(c,src,keys[2],keys[3])
    if not operation or (operation=='refill')!=(c['return_type']=='void'):return []
    width=24;frame=[]
    for f in record['fields'][8:]:
        el=f.get('bulk_elem',f['type'])
        if not re.fullmatch(r'[ui](8|16|32|64)',el) or not re.fullmatch(r'\w+(?:\.\w+)*',f['name']):return []
        size=int(el[1:])//8*f.get('bulk_count',1)
        frame.append(dict(name=f['name'],offset=width,size=size))
        width+=size
    if width>2048:return []
    return [dict(kind='composite_contract',family='bit_reader',operation=operation,c_type=ct[1],rust_type=owner[1],
        c_fields=keys[:8],rust_fields=names,frame=frame,width=width,max_length=4,loop_bound=loop_bound,
        domain='Every source length through four bytes and every position including EOF, independent four-byte destination and all positions. Arbitrary u32 accumulator, 0..32 occupied bits, Boolean overflow. Requests satisfy C assertions. Refill adds whole bytes without exceeding 32. Consume requires a defined shift (<32) and enough bits. All additional integer fields arbitrary.',
        observations='Exact result, complete accumulator, count, overflow, both offsets, unchanged slice identities and extents, source and destination bytes and the complete C-only record frame.')]


def topologies(m):
    return [dict(label=f'n{n}_pos{i}',n=n,i=i) for n in range(m['max_length']+1) for i in range(n+1)]


def limits(op):
    # For 0<=b<=32 the largest occupancy attainable by adding whole
    # bytes is 32-((32-b) mod 8). Every smaller request is feasible.
    if op=='consume':return 'b','b',31
    if op in ('refill','refill_consume'):
        return '32-((32-b)&7)','32-((32-b)&7)',32 if op=='refill' else 31
    raise ValueError('unsupported cursor operation')


def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m):raise ValueError('invalid reader topology')
    n,i=t['n'],t['i']
    src,end,tag,count,flag,start,dst,last=m['c_fields']
    s,pos,_,_,_,d,dp=m['rust_fields']
    lc,lr,upper=limits(m['operation'])
    ci=[];cw=[]
    for f in m['frame']:
        field='x.'+f['name'];off=f['offset'];size=f['size']
        ci.append(f'_Static_assert(sizeof({field})=={size},"wrong field width");memcpy(&{field},p+{off},{size});')
        cw.append(f'memcpy(p+{off},&{field},{size});')
    def offset(field,base,n):
        return ''.join(f'x.{field}=={base}+{j}?{j}:' for j in range(n+1))+'UINT32_MAX'
    cv=f"{c['name']}(&x,k)"
    rv=f"x.{r['name']}(k)"
    if m['operation']=='refill':cv='('+cv+',0)';rv='{'+rv+';0u32}'
    # Empty input uses the one-past pointer to a backing byte, avoiding fake payload bytes.
    cs=f"""#include <stdint.h>
#include <string.h>
#include {json.dumps(str(cpath))}
_Static_assert(sizeof(int)==4 && sizeof(unsigned int)==4,"unsupported word width");
uint64_t automatch_entry(uint8_t *input,uint8_t *dest,uint8_t *p){{
    const unsigned char *base=input+{int(n==0)};
    int b=p[4]>32?32:p[4];
    int max={lc}; int k=p[5]>max?max:p[5]; if(k>{upper})k={upper};
    int j=p[7]>4?4:p[7];
    {m['c_type']} x;
    x.{src}=base+{i}; x.{end}=base+{n};
    x.{start}=dest; x.{dst}=dest+j; x.{last}=dest+4;
    memcpy(&x.{tag},p,4); x.{count}=b; x.{flag}=p[6]&1;
    {' '.join(ci)}
    uint32_t result={cv};
    if(x.{end}!=base+{n} || x.{start}!=dest || x.{last}!=dest+4)return 0x100000000ULL;
    uint32_t si={offset(src,'base',n)},di={offset(dst,'dest',4)};
    if(si>{n} || di>4)return 0x100000001ULL;
    memcpy(p,&x.{tag},4);memcpy(p+8,&x.{count},4);memcpy(p+12,&x.{flag},4);
    memcpy(p+16,&si,4);memcpy(p+20,&di,4);
    {' '.join(cw)}
    return result;
}}
"""
    rs=f"""mod subject {{
include!({json.dumps(str(rpath))});
#[no_mangle]
pub unsafe extern "C" fn automatch_entry(input:*mut u8,dest:*mut u8,meta:*mut u8)->u64 {{
    let base=unsafe {{input.add({int(n==0)})}};
    let p=unsafe {{core::slice::from_raw_parts_mut(meta,{m['width']})}};
    let b=(p[4] as i32).min(32); let k=(p[5] as i32).min({lr}).min({upper});
    let mut x={m['rust_type']} {{
        {s}:unsafe {{core::slice::from_raw_parts(base,{n})}}, {pos}:{i},
        {tag}:u32::from_ne_bytes([p[0],p[1],p[2],p[3]]), {count}:b, {flag}:p[6]&1!=0,
        {d}:unsafe {{core::slice::from_raw_parts_mut(dest,4)}}, {dp}:(p[7] as usize).min(4)
    }};
    let result:u32={rv};
    if x.{s}.as_ptr()!=base || x.{s}.len()!={n} || x.{d}.as_ptr()!=dest || x.{d}.len()!=4 ||
        x.{pos}>{n} || x.{dp}>4 {{return 0x200000000;}}
    p[0..4].copy_from_slice(&x.{tag}.to_ne_bytes());
    p[8..12].copy_from_slice(&x.{count}.to_ne_bytes());
    p[12..16].copy_from_slice(&(x.{flag} as i32).to_ne_bytes());
    p[16..20].copy_from_slice(&(x.{pos} as u32).to_ne_bytes());
    p[20..24].copy_from_slice(&(x.{dp} as u32).to_ne_bytes());
    result as u64
}}
}}
"""
    return cs,rs,dict(inputs=['ptr']*3,output='u64',loop_bound=m['loop_bound'],check_no_heap_leak=True,
         allocations=[dict(element='u8',elements=w,bytes=w,mutable=mut) for w,mut in
                      [(max(n,1),False),(4,True),(m['width'],True)]])

