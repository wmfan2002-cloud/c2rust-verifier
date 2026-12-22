"""Field-wise observation of disjoint integer records with fixed-size array members.

Never copy a native record representation. Each logical field gets an exact byte
range shared across the adapters. Padding and Rust field reordering are private.
"""
import json
import re
from .state_shapes import c_record, rust_record, construct

def proposals(c,r,croot,rroot,loop_bound,c_flags=None):
    if (r.get('receiver') or r.get('scope_kinds') or c['return_type']!='void'
          or r['return_type']!='()' or not 1<=len(c['params'])==len(r['params'])<=4
          or not c['name'].endswith(r['name'])):return []
    pairs=[]
    for a,b in zip(c['params'],r['params']):
        ct=re.fullmatch(r'((?:struct )?\w+) \*',a['type'])
        rt=re.fullmatch(r'&mut (\w+)',b['type'])
        if not ct or not rt:return []
        pairs.append((ct[1],rt[1]))
    shapes={};records=[];offset=0;bulk=False
    for ct,rt in pairs:
        if (ct,rt) not in shapes:
            try:
                cr=c_record(c,croot,ct,c_flags or [],compact_arrays=True)
                rr=rust_record(rroot,rt,compact_arrays=True)
            except (ValueError,OSError):return []
            if sorted(cr['fields'],key=lambda x:x['name'])!=sorted(rr['fields'],key=lambda x:x['name']):return []
            shapes[ct,rt]=cr,rr
        cr,rr=shapes[ct,rt]
        fields=[]
        for f in cr['fields']:
            name=f['name']
            elem=f.get('bulk_elem',f['type'])
            if not re.fullmatch(r'\w+(?:\.\w+)*',name) or not re.fullmatch(r'[ui](?:8|16|32|64)',elem):return []
            n=f.get('bulk_count',1)
            bulk|='bulk_count' in f
            length=n*(int(elem[1:])//8)
            fields.append(dict(name=name,offset=offset,length=length,
                               ty=f'[{elem};{n}]' if 'bulk_count' in f else elem))
            offset+=length
        records.append(dict(c_type=ct,rust_tree=rr['tree'],fields=fields))
    if not bulk or offset>2048:return []
    # A pass over a fixed-size member may survive compiler unrolling.
    # Increase the exploration budget only. Any feasible cutoff stays UNKNOWN.
    largest=max((f.get('bulk_count',1) for cr,_ in shapes.values() for f in cr['fields']),default=1)
    loop_bound=max(loop_bound,largest+1)
    return [dict(kind='composite_contract',family='bulk_state',records=records,width=offset,
        loop_bound=loop_bound,domain='Disjoint, live, initialized exclusive records. Every integer field and all array lanes independently arbitrary.',
        observations='All fields of every record after return, including untouched suffixes and full array extents. Padding is not represented.')]

def topologies(m):
    return [dict(label='all_fields')]

def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m):raise ValueError('invalid integer record obligation')
    ca=[];ra=[];ci=[];ri=[];cw=[];rw=[]
    for i,rec in enumerate(m['records']):
        name=f'x{i}'
        ci.append(f"{rec['c_type']} {name};")
        ca.append('&'+name);ra.append('&mut '+name)
        values={}
        for f in rec['fields']:
            key,off,length,ty=f['name'],f['offset'],f['length'],f['ty']
            expr=name+'.'+key
            ci.append(f'_Static_assert(sizeof({expr})=={length},"unexpected target width");')
            ci.append(f'memcpy(&{expr},p+{off},{length});')
            cw.append(f'memcpy(p+{off},&{expr},{length});')
            values[key]=f'unsafe {{ core::ptr::read_unaligned(p.add({off}).cast::<{ty}>()) }}'
            rw.append(f'unsafe {{ core::ptr::write_unaligned(p.add({off}).cast::<{ty}>(),{expr}); }}')
        ri.append(f"let mut {name}={construct(rec['rust_tree'],values)};")
    cs=f"""#include <stdint.h>
#include <string.h>
#include {json.dumps(str(cpath))}
uint64_t automatch_entry(uint8_t *p) {{
    {' '.join(ci)}
    {c['name']}({','.join(ca)});
    {' '.join(cw)}
    return 0;
}}
"""
    rs=f"""mod subject {{
include!({json.dumps(str(rpath))});
#[no_mangle]
pub unsafe extern "C" fn automatch_entry(p:*mut u8)->u64 {{
    {' '.join(ri)}
    {r['name']}({','.join(ra)});
    {' '.join(rw)}
    0
}}
}}
"""
    return cs,rs,dict(inputs=['ptr'],output='u64',loop_bound=m['loop_bound'],
             check_no_heap_leak=True,allocations=[dict(element='u8',bytes=m['width'],elements=m['width'],mutable=True)])

