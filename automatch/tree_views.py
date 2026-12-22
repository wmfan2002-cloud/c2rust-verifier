"""Couple pointer-based binary trees to Rust index arenas.

Each shape denotes a separating conjunction of distinct live node and
payload objects. Child pointers correspond to indices. Parent indices are
backlinks into that same arena, never additional owned nodes. Match on types,
then check compiled programs and every topology using the composite backend.
"""
from pathlib import Path
import json
import re

from .extract import _mask_trivia
from .vector_cursor import observation_bridge


def _fields(text, tag, pattern):
    decl = re.findall(r'\bstruct\s+' + re.escape(tag) + r'\s*\{([^{}]*)\}', text)
    if len(decl) != 1:
        return None
    return re.fullmatch(pattern, re.sub(r'\s+', ' ', decl[0].strip()))


def _schema(c, r, croot, rroot, ty, owner):
    headers = sorted(Path(croot).rglob('*.h'))
    if len(headers) > 256:
        return
    csrc = '\n'.join(_mask_trivia(p.read_text()) for p in [Path(croot)/c['file'], *headers])
    rust = _mask_trivia((Path(rroot)/r['file']).read_text())
    root = _fields(csrc, ty, r'struct (\w+) \* *(\w+); (\w+) (\w+); size_t (\w+); void \* *(\w+);')
    if not root:
        return
    node, first, callback, cmpfield, size, info = root.groups()
    elem = _fields(csrc, node, r'int (\w+); struct '+node+r' \* *(\w+)\[2\]; void \* *(\w+);')
    arena = _fields(rust, owner, r'(\w+): Option<usize>, (\w+): Vec<(\w+)>, (\w+): usize,?')
    if not elem or not arena:
        return
    entry, vector, typ, count = arena.groups()
    record = _fields(rust, typ, r'(\w+): i32, (\w+): bool, (\w+): Option<usize>, '
                               r'(\w+): Option<usize>, (\w+): Option<usize>,?')
    if not record:
        return
    tag, children, data = elem.groups()
    val, flag, left, right, parent = record.groups()
    return dict(c_tree='struct '+ty, c_node='struct '+node, c_root=first, c_callback=callback,
                c_compare=cmpfield, c_count=size, c_frame=info, c_flag=tag, c_links=children,
                c_payload=data, rust_tree=owner, rust_node=typ, rust_root=entry, rust_vec=vector,
                rust_count=count, rust_payload=val, rust_flag=flag, rust_links=[left,right],
                rust_parent=parent)


def proposals(c, r, croot, rroot, loop_bound, c_flags=None):
    if (r.get('scope_kinds') != ['impl'] or not re.fullmatch(r'\w+::\w+', r.get('qualified_name',''))
            or type(loop_bound) is not int or not 1 <= loop_bound <= 64):
        return []
    cp = [p['type'] for p in c['params']]
    rp = [p['type'] for p in r['params']]
    recv = (r.get('receiver') or {}).get('type')
    owner = r['qualified_name'].split('::')[0]
    if (recv == '&self' and len(cp)==2 and cp[1]=='void *' and rp==['i32'] and
            c['return_type']=='void *' and r['return_type']=='Option<i32>'):
        mode, ct = 'lookup', cp[0]
    elif not recv and not rp and r['return_type'] in ('Self',owner) and len(cp) in (1,2):
        ct = c['return_type']
        if len(cp)==2 and cp[0]!=ct:
            return []
        mode = 'initialize' if len(cp)==2 else 'construct'
    else:
        return []
    mt = re.fullmatch(r'struct (\w+) \*',ct)
    if not mt or mt[1].replace('_','').lower()!=owner.lower():
        return []
    try:
        schema = _schema(c,r,croot,rroot,mt[1],owner)
    except (OSError, UnicodeError):
        return []
    if not schema:
        return []
    if mode!='lookup':
        expected = f"int (*)({ct}, {schema['c_node']} *, {schema['c_node']} *)"
        if cp[-1]!=schema['c_callback'] or c['params'][-1].get('desugared_type')!=expected:
            return []
    domain = 'Exclusive state. Signed i32 value order, non-null pure C comparator. Successful allocations. '
    if mode=='lookup':
        # The longest simple path in a three-node tree visits three nodes.
        # Require the solver to prove the tighter CFG visit bound for every
        # input. A reachable cutoff leaves the full contract UNKNOWN.
        loop_bound=min(loop_bound,4)
        domain += ('All ordered binary shapes of zero to three distinctly owned nodes, preorder arena. '
                   'Independent arbitrary signed 32-bit values and key. All Boolean flags. '
                   'No balance or sorting assumption. Live disjoint payloads and private metadata.')
        obs = ('Exact C payload identity for the first successful comparison or NULL, related to Rust '
               'by presence and 32-bit value. All links, parent indices, flags, values, callback, '
               'root, count, arena storage and user data unchanged. No escaped aliases or leaked allocations.')
    else:
        domain += ('Caller-owned non-null header, arbitrary previous size, null callback, empty or singleton '
                   'root and nullable private data. Prior nodes remain caller-owned. '
                   if mode=='initialize' else
                   'Fresh C header from the actual allocator. Uninitialized opaque user storage '
                   'has no specified initial value and is never read by the observer. ')
        domain += 'Two independent arbitrary i32 comparator operands.'
        obs = ('Return identity for in-place initialization or fresh owned allocation. Empty roots, '
               'zero count, empty Rust arena, callback identity and comparator order. '
               'Existing caller data preserved. Release returned storage and check no leak.')
    return [dict(kind='composite_contract',family='tree_views',mode=mode,loop_bound=loop_bound,
                 domain=domain,observations=obs,**schema)]


def _shapes(n):
    if n==0:
        yield None
    for i in range(n):
        for left in _shapes(i):
            for right in _shapes(n-1-i):
                yield (left,right)


def _arena(shape):
    nodes=[]
    def visit(s,parent):
        if s is None:
            return None
        index=len(nodes)
        nodes.append(dict(parent=parent))
        nodes[index].update(children=[visit(c,index) for c in s])
        return index
    visit(shape,None)
    return nodes


def topologies(m):
    if m['mode']=='construct':
        return [dict(label='fresh')]
    if m['mode']=='initialize':
        return [dict(label=f'prior_{n}_userdata_{f}',prior=n,live=f)
                for n in (0,1) for f in (0,1)]
    if m['mode']=='lookup':
        return [dict(label=f'tree_{n}_{i}',nodes=_arena(s))
                for n in range(4) for i,s in enumerate(_shapes(n))]
    raise ValueError('unsupported tree relation')


def _lifetime(c,r,m,t):
    T,N = m['c_tree'],m['c_node']
    tree = m['rust_tree']
    data,flag,edge = m['c_payload'],m['c_flag'],m['c_links']
    root,size,meta,cmp = [m['c_'+k] for k in ('root','count','frame','compare')]
    code = ['int32_t a,b;memcpy(&a,input,4);memcpy(&b,input+4,4);',
            f'{N} x={{.{data}=&a}},y={{.{data}=&b}};']
    drops=[]
    if m['mode']=='initialize':
        width=16
        old='&x' if t['prior'] else 'NULL'
        opaque='&b' if t['live'] else 'NULL'
        code += [f'{T} header={{.{root}={old},.{cmp}=NULL,.{meta}={opaque}}};',
                 f'memcpy(&header.{size},input+8,8);',
                 f'{T} *p={c["name"]}(&header,am_order);',
                 f'if(p!=&header || header.{meta}!={opaque}) return 301;']
    else:
        width=8
        code += [f'{T} *p={c["name"]}(am_order);', 'if(!p) return 302;']
        drops=['free(p);']
    code += [f'if(p->{root} || p->{size} || p->{cmp}!=am_order) return 303;',
             f'if(x.{data}!=&a || x.{edge}[0] || x.{edge}[1] || x.{flag}) return 304;',
             'if(memcmp(&a,input,4)||memcmp(&b,input+4,4)) return 305;',
             f'obs[0]=(uint8_t)(1+p->{cmp}(p,&x,&y));',*drops,'return 0;']
    rust=f'''let a=i32::from_ne_bytes([input[0],input[1],input[2],input[3]]);
    let b=i32::from_ne_bytes([input[4],input[5],input[6],input[7]]);
    let tree={tree}::{r['name']}();
    if tree.{m['rust_root']}.is_some() || tree.{m['rust_count']}!=0 || !tree.{m['rust_vec']}.is_empty() {{return 401;}}
    obs[0]=if a<b {{0}} else if a==b {{1}} else {{2}};
    drop(tree);
    0'''
    return width,'\n    '.join(code),rust


def adapters(c,r,cpath,rpath,m,t,crate):
    if not crate or t not in topologies(m):
        raise ValueError('invalid tree topology or missing crate')
    if m['mode']=='lookup':
        width,code,body=_lookup(c,r,m,t)
    else:
        width,code,body=_lifetime(c,r,m,t)
    N,T,field=m['c_node'],m['c_tree'],m['c_payload']
    cs=f'''#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include {json.dumps(str(cpath))}
_Static_assert(sizeof(int)==4 && sizeof(size_t)==8,"unsupported tree ABI");
static int am_order({T} *t,{N} *a,{N} *b) {{
    (void)t;
    int32_t x=*(int32_t *)a->{field},y=*(int32_t *)b->{field};
    return (x>y)-(x<y);
}}
__attribute__((visibility("default"))) uint64_t automatch_entry(uint8_t *input, uint8_t *obs) {{
    {code}
}}'''
    rust,external=observation_bridge(width,1,body)
    return cs,rust,dict(inputs=['ptr','ptr'],output='u64',loop_bound=m['loop_bound'],
           check_no_heap_leak=True,external=external,allocations=[dict(element='u8',bytes=k,elements=k,mutable=w)
           for k,w in [(width,False),(1,True)]])


def _lookup(c,r,m,t):
    T,N = m['c_tree'],m['c_node']
    tree,typ = m['rust_tree'],m['rust_node']
    data,flag,edge = m['c_payload'],m['c_flag'],m['c_links']
    root,size,meta,cmp = [m['c_'+k] for k in ('root','count','frame','compare')]
    vector,entry,count = m['rust_vec'],m['rust_root'],m['rust_count']
    value,color,back = m['rust_payload'],m['rust_flag'],m['rust_parent']
    left,right = m['rust_links']
    nodes=t['nodes']
    n=len(nodes)
    def ptr(i):
        return 'NULL' if i is None else f'&node{i}'
    def index(i):
        return 'None' if i is None else f'Some({i}usize)'
    def reference(i):
        if i is None:
            return 'NULL'
        l,h=nodes[i]['children']
        return f'(key==v{i}?&v{i}:(key<v{i}?{reference(l)}:{reference(h)}))'
    code=[]
    body=[]
    def scalar(name,off):
        code.append(f'int32_t {name};memcpy(&{name},input+{off},4);')
        parts=','.join(f'input[{off+k}]' for k in range(4))
        body.append(f'let {name}=i32::from_ne_bytes([{parts}]);')
    scalar('key',0)
    code.append('uint8_t user=input[4];')
    cchecks=['user!=input[4]','memcmp(&key,input,4)']
    first=0 if n else None
    rchecks=[f's.{entry}!={index(first)}', f's.{count}!={n}',f's.{vector}.len()!={n}',
             f's.{vector}.as_ptr()!=address', f's.{vector}.capacity()!=capacity']
    slots=[]
    for i,node in enumerate(nodes):
        l,h=node['children']
        p=node['parent']
        off=5+5*i
        scalar(f'v{i}',off)
        code.append(f'{N} node{i}={{.{data}=&v{i},.{flag}=input[{off+4}]&1}};')
        cchecks.extend([f'node{i}.{data}!=&v{i}',f'node{i}.{edge}[0]!={ptr(l)}',
                        f'node{i}.{edge}[1]!={ptr(h)}',f'node{i}.{flag}!=(input[{off+4}]&1)',
                        f'memcmp(&v{i},input+{off},4)'])
        props=[(value,f'v{i}'),(color,f'(input[{off+4}]&1)!=0'),
               (left,index(l)),(right,index(h)),(back,index(p))]
        slots.append(typ+'{'+','.join(k+':'+v for k,v in props)+'}')
        rchecks.extend(f's.{vector}[{i}].{k}!=({v})' for k,v in props)
    for i,node in enumerate(nodes):
        for j,k in enumerate(node['children']):
            if k is not None:
                code.append(f'node{i}.{edge}[{j}]={ptr(k)};')
    code += [f'{T} s={{.{root}={ptr(first)},.{size}={n},.{meta}=&user,.{cmp}=am_order}};',
             f'void *answer={c["name"]}(&s,&key);',
             f'if(s.{root}!={ptr(first)} || s.{size}!={n} || s.{meta}!=&user || s.{cmp}!=am_order) return 311;',
             'if('+' || '.join(cchecks)+') return 312;',
             f'if(answer!={reference(first)}) return 313;',
             'obs[0]=answer!=NULL;',
             'return 0;']
    body += [f'let s={tree}{{{entry}:{index(first)},{count}:{n},{vector}:vec![{",".join(slots)}]}};',
             f'let address=s.{vector}.as_ptr();',
             f'let capacity=s.{vector}.capacity();',
             f'let answer=s.{r["name"]}(key);',
             'if '+' || '.join(rchecks)+' {return 411;}',
             'obs[0]=match answer {None=>0,Some(v) if v==key=>1,_=>return 412};',
             'drop(s);',
             '0']
    return 5+5*n,'\n    '.join(code),'\n    '.join(body)

