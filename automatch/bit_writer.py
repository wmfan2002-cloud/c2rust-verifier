"""Couple interior write pointers in a single C region to a growable Rust vector.

The pending two-byte tag and end cursor share an allocation. The whole live
prefix is symbolic, including bytes outside the tag. The preallocated spare
pair starts at zero and must agree on the C side even when unused.
"""
from pathlib import Path
import json
import re

from .extract import _mask_trivia
from .state_shapes import c_record
from .vector_cursor import observation_bridge


def proposals(c, r, croot, rroot, loop_bound, c_flags=None):
    cp = [p['type'] for p in c['params']]
    rp = [p['type'] for p in r['params']]
    if (not cp or not c.get('is_static') or r.get('scope_kinds') != ['impl']
            or (r.get('receiver') or {}).get('type') != '&mut self'
            or (c['return_type'], r['return_type']) != ('void','()')):
        return []
    if cp[1:] == ['unsigned int'] and rp == ['u32']:
        mode = 'single'
    elif cp[1:] == ['unsigned long','int'] and rp == ['u32','i32']:
        mode = 'counted'
    else:
        return []
    ct = re.fullmatch(r'(struct \w+) \*', cp[0])
    owner = re.fullmatch(r'(\w+)::\w+', r['qualified_name'])
    if not ct or not owner:
        return []
    rust = _mask_trivia((Path(rroot)/r['file']).read_text())
    defs = re.findall(r'\bstruct\s+'+owner[1]+r'\s*\{([^{}]*)\}',rust)
    if len(defs) != 1:
        return []
    layout = re.fullmatch(r'(\w+):Vec<u8>,(\w+):usize,(\w+):u32,(\w+):i32,?',
                          re.sub(r'\s+','',defs[0]))
    if not layout:
        return []
    try:
        tree = c_record(c,croot,ct[1],c_flags or [],byte_cursors=True,compact_arrays=True)['tree']
    except (ValueError,KeyError,OSError):
        return []
    fields = tree['fields']
    if [x['shape'].get('nominal') for x in fields] != ['unsigned char *']*2+['unsigned int','int']:
        return []
    end, mark, word, left = [x['name'] for x in fields]
    body = re.sub(r'\s+','',_mask_trivia(c['body']))
    if not all(x in body for x in ('->'+end+'+=2;', '->'+mark+'[0]=','->'+mark+'[1]=',
                                     '->'+word, '->'+left)):
        return []
    if mode == 'counted':
        bits, num = [p['name'] for p in c['params'][1:]]
        if not ('assert('+num+'>=0&&'+num+'<=16);' in body and
                'assert(('+bits+'&(~0UL<<'+num+'))==0);' in body):
            return []
    elif not re.search(r'&\s*1\b', _mask_trivia(r['body'])):
        return []
    return [dict(kind='composite_contract', family='bit_writer', mode=mode,
                 c_owner=ct[1], rust_owner=owner[1], c_fields=[end,mark,word,left],
                 rust_fields=list(layout.groups()), loop_bound=loop_bound,
                 domain='One exclusive region with 2 to 4 arbitrary live bytes and two zero spare bytes. '
                        'All valid pending two-byte offsets. Vector capacity equals allocated C extent. '
                        'All u32 accumulator states and 0 through 16 remaining bits. Successful allocation. '
                        + ('One Boolean bit.' if mode=='single' else 'All 0 to 16 bit widths and payloads fitting that width.'),
                 observations='Exact end and pending offsets, accumulator and count, live bytes, '
                              'zero C slack, no leaked allocations. Rust spare storage is private.')]


def topologies(m):
    return [dict(label=f'len_{n}_offset_{i}',n=n,i=i) for n in range(2,5) for i in range(n-1)]


def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m) or m['mode'] not in {'single','counted'}:
        raise ValueError('invalid bit writer contract')
    n,i = t['n'],t['i']
    cap = n+2
    end,mark,word,left = m['c_fields']
    vec,index,acc,count = m['rust_fields']
    single = m['mode']=='single'
    width = n+(6 if single else 8)
    size = cap+10
    def ptr_code(field,stop):
        return ''.join(f's.{field}==a+{j}?{j}:' for j in range(stop+1))+'255'
    ca = 'input[5]&1' if single else '((unsigned)input[5]+256u*input[6]) & ((1u<<k)-1),k'
    ra = '(input[5]&1) as u32' if single else '(u16::from_le_bytes([input[5],input[6]]) as u32)&((1u32<<k)-1),k'
    cs=f'''#include <stdint.h>
#include <string.h>
#include {json.dumps(str(cpath))}
_Static_assert(sizeof(unsigned)==4 && sizeof(unsigned long)==8,"integer ABI");
uint64_t automatch_entry(uint8_t *input,uint8_t *obs) {{
    uint8_t a[{cap}]={{0}};
    memcpy(a,input+{width-n},{n});
    {m['c_owner']} s={{.{end}=a+{n},.{mark}=a+{i},.{left}=input[4]%17}};
    memcpy(&s.{word},input,4);
    {'' if single else 'int k=input[7]%17;'}
    {c['name']}(&s,{ca});
    obs[0]={ptr_code(end,cap)};
    obs[1]={ptr_code(mark,cap-2)};
    memcpy(obs+2,&s.{word},4);
    memcpy(obs+6,&s.{left},4);
    memcpy(obs+10,a,{cap});
    return obs[0]==255 || obs[1]==255 || obs[1]+2>obs[0] || s.{left}<0 || s.{left}>16 ? 301 : 0;
}}'''
    body=f'''let mut bytes=Vec::with_capacity({cap});
    bytes.extend_from_slice(&input[{width-n}..]);
    let mut s={m['rust_owner']}{{{vec}:bytes,{index}:{i},
        {acc}:u32::from_ne_bytes([input[0],input[1],input[2],input[3]]),{count}:(input[4]%17) as i32}};
    {'' if single else 'let k=(input[7]%17) as i32;'}
    s.{r['name']}({ra});
    let len=s.{vec}.len();
    if len>{cap} || s.{index}>{cap-2} || s.{index}+2>len || s.{count}<0 || s.{count}>16 {{return 401;}}
    obs[0]=len as u8;
    obs[1]=s.{index} as u8;
    obs[2..6].copy_from_slice(&s.{acc}.to_ne_bytes());
    obs[6..10].copy_from_slice(&s.{count}.to_ne_bytes());
    obs[10..].fill(0);
    obs[10..10+len].copy_from_slice(&s.{vec});
    drop(s);
    0'''
    rust,external=observation_bridge(width,size,body)
    return cs,rust,dict(inputs=['ptr','ptr'],output='u64',loop_bound=m['loop_bound'],external=external,
        check_no_heap_leak=True,allocations=[dict(element='u8',bytes=w,elements=w,mutable=mutable)
                                            for w,mutable in [(width,False),(size,True)]])

