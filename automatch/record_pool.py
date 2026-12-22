"""Relate a C record pool and cursor to a Rust slice with an optional slot index.

Each slot starts with an independent enum and independent scalar payloads.
Target-only data has a strict frame condition. Every cursor field, unused
slot, returned location and written field participates in one comparison.
"""
import json
import re
from pathlib import Path
from .extract import _excluded_file, _mask_trivia
from .state_shapes import c_record
from .vector_cursor import observation_bridge

_NAME = r'[A-Za-z_]\w*'


def _rust_fields(root, ty):
    rows = []
    for p in Path(root).rglob('*.rs'):
        if not _excluded_file(p, Path(root)):
            rows.extend(re.findall(r'\bstruct\s+' + re.escape(ty) + r'\s*\{([^{}]*)\}',
                                    _mask_trivia(p.read_text())))
    if len(rows) != 1:
        return {}
    result = {}
    for line in rows[0].strip().removesuffix(',').split(','):
        m = re.fullmatch(r'\s*(?:pub(?:\(crate\))?\s+)?('+_NAME+r')\s*:\s*('+_NAME+r')\s*', line)
        if not m or m[1] in result:
            return {}
        result[m[1]] = m[2]
    return result


def proposals(c, r, croot, rroot, loop_bound, c_flags=None):
    cp = [p['type'] for p in c['params']]
    rp = [p['type'] for p in r['params']]
    if (r.get('receiver') or r.get('scope_kinds') or len(cp)!=3 or len(rp)!=2
            or cp[-1].removeprefix('const ')!='size_t' or c['return_type']!=cp[1]
            or r['return_type']!='Option<usize>' or not c.get('enum_types')):
        return []
    ct, elem = [re.fullmatch(r'((?:struct )?'+_NAME+r') \*', t) for t in cp[:2]]
    rt = re.fullmatch(r'&mut ('+_NAME+')', rp[0])
    relem = re.fullmatch(r'&mut \[('+_NAME+r')\]', rp[1])
    if not all((ct,elem,rt,relem)):
        return []
    cursor = _rust_fields(rroot,rt[1])
    dest = _rust_fields(rroot,relem[1])
    try:
        state = c_record(c,croot,ct[1],c_flags or ())['fields']
    except (ValueError, KeyError, OSError):
        return []
    if not state or len(cursor)!=len(state) or len(state)>8 or len(dest)>8:
        return []
    for f in state:
        if (f['type'], cursor.get(f['name'])) not in {('u32','usize'),('u32','u32'),('i32','i32')}:
            return []
    tags = [(k,t) for k,t in dest.items() if t in r.get('enum_types',{})]
    if len(tags)!=1 or any(t!='i32' for k,t in dest.items() if k!=tags[0][0]):
        return []
    rtag, renum = tags[0]
    rv = r['enum_types'][renum]
    matches = []
    for ce, cv in c['enum_types'].items():
        if not 2<=len(cv)==len(rv)<=32 or len(set(v['value'] for v in cv))!=len(cv):
            continue
        variants=[]
        for v in cv:
            pair=[x for x in rv if v['value']==x['value'] and
                  v['name'].lower().endswith(x['name'].lower()) and 0<=v['value']<2**31]
            if len(pair)!=1:
                break
            variants.append(dict(c=v['name'],rust=pair[0]['name'],value=v['value']))
        if len(variants)!=len(cv):
            continue
        try:
            slots=c_record(c,croot,elem[1],c_flags or (),enum_field=ce)['fields']
        except (ValueError, KeyError, OSError):
            continue
        tag=[f['name'] for f in slots if f['type']=='enum']
        common=[f['name'] for f in slots if f['type']=='i32']
        if len(tag)!=1 or len(common)+1!=len(slots) or any(dest.get(k)!='i32' for k in common):
            continue
        extra=sorted(set(dest)-{rtag}-set(common))
        matches.append(dict(kind='composite_contract',family='record_pool',
            c_owner=ct[1],rust_owner=rt[1],c_elem=elem[1],rust_elem=relem[1],
            state=[dict(k,k_rust=cursor[k['name']]) for k in state],
            c_tag=tag[0],rust_tag=rtag,rust_enum=renum,variants=variants,shared=common,
            framed=extra,loop_bound=loop_bound,max_capacity=4,
            domain='Exclusive live cursor and disjoint initialized pool, capacities 0 through 4. '
                   'All 32-bit cursor fields including exhausted and out-of-range counters. '
                   'All declared tags and all 32-bit data independently in every slot.',
            observations='Null versus absence, exact selected slot, final full cursor with lossless widening, '
                         'every slot including unused ones. Additional target fields must stay unchanged.'))
    return matches if len(matches)==1 else []


def topologies(m):
    return [dict(label=f'capacity_{n}',capacity=n) for n in range(m['max_capacity']+1)]


def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m):
        raise ValueError('unknown pool topology or missing crate')
    n=t['capacity']
    cs=[];rs=[];fields_c=[];fields_r=[]
    width=0
    def scalar(ty):
        nonlocal width
        k=width
        width+=4
        a=f'in_{k}'
        cs.append(f'{"int32_t" if ty=="i32" else "uint32_t"} {a};memcpy(&{a},input+{k},4);')
        bs=','.join(f'input[{k+j}]' for j in range(4))
        rs.append(f'let {a}={ty}::from_ne_bytes([{bs}]);')
        return a
    for f in m['state']:
        k=f['name'];a=scalar(f['type'])
        fields_c.append(f'.{k}={a}')
        fields_r.append(f'{k}:{a} as {f["k_rust"]}')
    cs.append(f'{m["c_owner"]} state={{{",".join(fields_c)}}};')
    rs.append(f'let mut state={m["rust_owner"]}{{{",".join(fields_r)}}};')
    for v in m['variants']:
        cs.append(f'_Static_assert({v["c"]}=={v["value"]},"enum changed");')
        rs.append(f'const _: ()=assert!({m["rust_enum"]}::{v["rust"]} as i64=={v["value"]});')
    cslots=[];rslots=[];ghost={}
    for i in range(n):
        vs=m['variants']
        ctag=''.join(f'input[{width}]=={j}?{v["c"]}:' for j,v in enumerate(vs[:-1]))+vs[-1]['c']
        arms=', '.join(f'{j}=>{m["rust_enum"]}::{v["rust"]}' for j,v in enumerate(vs[:-1]))
        rtag=f'match input[{width}] {{{arms}, _=>{m["rust_enum"]}::{vs[-1]["rust"]}}}'
        width+=1
        cf=[f'.{m["c_tag"]}={ctag}'];rf=[f'{m["rust_tag"]}:{rtag}']
        for k in m['shared']+m['framed']:
            a=scalar('i32')
            rf.append(f'{k}:{a}')
            if k in m['shared']:cf.append(f'.{k}={a}')
            else:ghost[i,k]=a
        cslots.append('{'+','.join(cf)+'}')
        rslots.append(m['rust_elem']+'{'+','.join(rf)+'}')
    # A one-past pointer denotes the zero-capacity pool. Initialize the backing
    # object, but never count it as a slot or an admissible returned address.
    cs.append(f'{m["c_elem"]} pool[{max(n,1)}]={{{",".join(cslots) or "{0}"}}};')
    rs.append(f'let mut pool:[{m["rust_elem"]};{n}]=[{",".join(rslots)}];')
    base = 'pool' if n else '(pool+1)'
    cs.append(f'{m["c_elem"]} *p={c["name"]}(&state,{base},{n});')
    rs.append(f'let index={r["name"]}(&mut state,&mut pool);')
    size=0
    def emit(cval,rval,wide=False):
        nonlocal size
        w=8 if wide else 4
        cs.append(f'uint{w*8}_t out_{size}=({cval});memcpy(obs+{size},&out_{size},{w});')
        rs.append(f'obs[{size}..{size+w}].copy_from_slice(&(({rval}) as u{w*8}).to_ne_bytes());')
        size+=w
    for f in m['state']:
        emit('state.'+f['name'],'state.'+f['name'],f['k_rust']=='usize')
    for i in range(n):
        emit(f'pool[{i}].{m["c_tag"]}',f'pool[{i}].{m["rust_tag"]}')
        for k in m['shared']+m['framed']:
            emit(ghost.get((i,k),f'pool[{i}].{k}'),f'pool[{i}].{k}')
    address=''.join(f'p==&pool[{i}]?{i+1}:' for i in range(n))
    cs.append(f'return !p?0:{address}UINT64_MAX;')
    rs.append(f'match index {{None=>0,Some(i) if i<{n}=>i as u64+1,_=>u64::MAX-1}}')
    ctext=f'''#include <stdint.h>
#include <string.h>
#include {json.dumps(str(cpath))}
_Static_assert(sizeof(int)==4 && sizeof(size_t)==8,"unsupported integer ABI");
uint64_t automatch_entry(uint8_t *input,uint8_t *obs) {{
    {' '.join(cs)}
}}
'''
    rust,external=observation_bridge(width,size,'\n'.join(rs))
    return ctext,rust,dict(inputs=['ptr','ptr'],output='u64',loop_bound=m['loop_bound'],external=external,
        check_no_heap_leak=True,allocations=[dict(element='u8',bytes=w,elements=w,mutable=mutable)
                                            for w,mutable in [(width,False),(size,True)]])


def changed_fields(m, witness):
    """Decode divergent pool fields from the actual post-state comparison."""
    if not witness.get('confirmed') or witness.get('difference_kind')!='memory':
        return []
    a=witness['c_observation']['region_bytes'][1]
    b=witness['rust_observation']['region_bytes'][1]
    offset=sum(8 if f['k_rust']=='usize' else 4 for f in m['state'])
    names=[m['rust_tag']]+m['shared']+m['framed']
    if len(a)!=len(b) or len(a)<offset or (len(a)-offset)%(4*len(names)):
        return []
    return sorted({names[((i-offset)//4)%len(names)] for i in range(offset,len(a)) if a[i]!=b[i]})


def preserve_writes(fn, body, m, witness):
    """Propose removal of a witnessed constant reset of a selected slot.

    Treat it as a hypothesis only. Recheck every capacity and all live fields.
    """
    if len(fn['params'])!=2:
        return
    arg=re.escape(fn['params'][1]['name'])
    masked=_mask_trivia(body)
    bindings=re.findall(r'\blet\s+('+_NAME+r')\s*=\s*&mut\s+'+arg+r'\[\w+\]\s*;',masked)
    if len(bindings)!=1:
        return
    for field in changed_fields(m,witness):
        lhs=re.escape(bindings[0])+r'\.'+re.escape(field)
        constant=r'(?:-?\d+|'+re.escape(m['rust_enum'])+'::'+_NAME+')'
        hits=list(re.finditer(r'(?m)^[ \t]*'+lhs+r'\s*=\s*'+constant+r';[ \t]*\n', masked))
        if len(hits)==1:
            yield hits[0].start(),hits[0].end(),'','preserve_slot_field'
