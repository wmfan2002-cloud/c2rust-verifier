"""Infer ownership footprints from mapped operations and emit layout probes.
The proposal is only a hypothesis. The verifier independently checks the full
compiled transition including return identity, untouched slots and safety.
"""
import re,json
from .extract import _mask_trivia
from .borrowed_heap import require
from .external_crate import NAME

def proposals(c,r):
    from .vector_finish import proposals as vectors
    if (pair:=vectors(c,r)):return pair
    from .recursive_view import proposals as recursive
    trees=recursive(c,r)
    if trees:return trees
    if (r.get('receiver') or {}).get('type')!='&mut self' or r.get('scope_kinds')!=['impl']:return []
    cp=[t['type'] for t in c.get('params',[])]
    rp=[t['type'] for t in r.get('params',[])]
    if not cp or not re.fullmatch(r'(?:struct )?\w+ \*',cp[0]):return []
    owner=r.get('qualified_name','').split('::')[0]
    cb,rb=[re.sub(r'\s+','',_mask_trivia(f['body'])) for f in (c,r)]
    base=dict(kind='region_view',c_type=cp[0][:-2],owner=owner)
    if (len(cp)==2 and cp[1]=='unsigned int *' and c['return_type']=='int' and
          r['return_type']=='Option<u32>' and not rp and re.fullmatch(r"\w+<'\w+>",owner)):
        if not ('--' in cb and '<<' in cb and 'Some(' in rb and 'None' in rb and '<<' in rb):return []
        return [dict(base,form='read_step')]
    slot=re.fullmatch(r'struct (\w+) \*',c.get('return_type',''))
    if not slot or not re.fullmatch(r'\w+',owner) or r['return_type']!='usize':return []
    # Infer a bump cursor in a preallocated arena and its two possible scalar writes.
    if cp[1:]==rp==[] and '++' in cb and '+=1;' in rb:
        advance=re.search(r'assert\(\w+->(\w+)<\w+->(\w+)\);return&\w+->(\w+)\[\w+->\1\+\+\];',cb)
        step=re.search(r'self\.(\w+)>=self\.(\w+)\.len\(\)',rb)
        if not advance or not step:return []
        cur,cap,arr=advance.groups()
        if arr!=step[2] or 'self.'+step[1]+'+=1;' not in rb:return []
        return [dict(base,form='reserve',c_node=slot[1],c_cursor=cur,r_cursor=step[1],capacity=cap,array=arr)]
    for ct,rt,form in [('size_t','usize','index'),('double','f64','value')]:
        if cp[1:]==[ct] and rp==[rt]:
            call=re.search(r'=(\w+)\(\w+\);',cb)
            invoke=re.search(r'=self\.(\w+)\(\);',rb)
            if call and invoke and '->' in cb and 'None' in rb:
                return [dict(base,form=form,c_node=slot[1],helper=call[1],method=invoke[1])]
    return []

def _access(text,pattern):
    hits=re.findall(pattern,text,re.S)
    require(len(hits)==1,'ambiguous owner or callee layout')
    return hits[0]

def adapters(c,r,m,cp,rp):
    if m['form']=='consume_vector':
        from .vector_finish import adapters as vector
        return vector(c,r,m,cp,rp)
    if m['form']=='recursive_search':
        from .recursive_view import adapters as recursive
        return recursive(c,r,m,cp,rp)
    cs='#include <stddef.h>\n#include <stdint.h>\n#include '+json.dumps(str(cp))+'\n'
    cs+='_Static_assert(sizeof(void*)==8 && sizeof(long)==8 && sizeof(int)==4,"ABI");\n'
    ct=m['c_type'];owner=m['owner'];form=m['form']
    rn=r['name'];cn=c['name']
    layout={}
    src=_mask_trivia(cp.read_text());rust=_mask_trivia(rp.read_text())
    def cprobe(name,exp):
        nonlocal cs
        cs+=f'size_t am_{name}(void){{return {exp};}}\n'
    def rpfn(name,exp):
        return f'#[unsafe(no_mangle)] pub fn am_{name}()->usize{{{exp}}}\n'
    cprobe('size','sizeof('+ct+')')
    cprobe('align','_Alignof('+ct+')')
    if form=='read_step':
        owner=owner.split('<')[0]+"<'_>"
        fields=_access(src,r'\b'+ct+r'\s*\{([^{}]+)\}')
        co=re.fullmatch(r'const unsigned char \*(\w+); unsigned char \*(\w+); unsigned long (\w+); unsigned long (\w+); unsigned int (\w+); int (\w+);',' '.join(fields.split()))
        ro=re.fullmatch(r"(\w+):&'\w+\[u8\],(\w+):usize,(\w+):usize,(\w+):u32,(\w+):i32,?",re.sub(r'\s+','',_access(rust,r'\bstruct\s+'+owner.split('<')[0]+r"\s*<'\w+>\s*\{([^{}]*)\}")))
        require(co and ro and co[1]==ro[1] and (co[3],co[5],co[6])==ro.groups()[2:],'reader field correspondence')
        cs+=f'int automatch_entry({ct}*s,unsigned int*b){{return {cn}(s,b);}}\n'
        rs=f'#[unsafe(no_mangle)] pub fn automatch_entry(t:&mut {owner},x:&mut u32)->i32{{match t.{rn}(){{Some(v)=>{{*x=v;1}},None=>0}}}}\n'
        for key,i in [('data',1),('avail',3),('tag',5),('count',6)]:
            cprobe(key,f'offsetof({ct},{co[i]})')
        for key,i in [('pos',2),('avail',3),('tag',4),('count',5)]:
            rs+=rpfn(key,f'core::mem::offset_of!({owner},{ro[i]})')
        rs+=rpfn('size',f'core::mem::size_of::<{owner}>()')+rpfn('align',f'core::mem::align_of::<{owner}>()')
        rs+=f'#[unsafe(no_mangle)] pub fn am_data(t:&{owner})->*const u8{{t.{ro[1]}.as_ptr()}}\n'
        rs+=f'#[unsafe(no_mangle)] pub fn am_length(t:&{owner})->usize{{t.{ro[1]}.len()}}\n'
        return cs,rs,layout
    if form!='reserve':
        cbody=_access(src,r'\b'+re.escape(m['helper'])+r'\s*\([^{};]*\)\s*(\{[^{}]*\})')
        rbody=_access(rust,r'\bfn\s+'+re.escape(m['method'])+r'\s*\([^{};]*\)\s*->\s*usize\s*(\{(?:[^{}]|\{[^{}]*\})*\})')
        p=proposals(dict(c,params=c['params'][:1],body=cbody),dict(r,params=[],body=rbody))
        require(len(p)==1,'no exact ownership summary for allocation helper')
        link=p[0]
        layout['callees']=[m['helper'],m['method']]
    else:link=m
    arr=link['array']
    node='struct '+m['c_node']
    rnode=_access(rust,r'\b'+arr+r'\s*:\s*Vec\s*<\s*(\w+)\s*>')
    layout.update(node=node,rnode=rnode)
    for key,f in [('data',arr),('length',link['capacity']),('pos',link['c_cursor'])]:
        cprobe(key,f'offsetof({ct},{f})')
    cprobe('stride',f'sizeof({node})')
    cprobe('node_align',f'_Alignof({node})')
    extra={'value':('double','f64'),'index':('size_t','usize'),'reserve':('','')}[form]
    arg=',i' if extra[0] else ''
    cs+=f'{node}* automatch_entry({ct}*s'+(', '+extra[0]+' i' if arg else '')+f'){{return {cn}(s{arg});}}\n'
    params=(',i:'+extra[1]) if arg else ''
    safe=f'pub fn {NAME}(s:&mut {owner}{params})->usize{{s.{rn}('+('i' if arg else '')+')}'
    rt='subject::'+owner;nt='subject::'+rnode
    rs=f'#[no_mangle] pub fn automatch_entry(t:&mut {rt}{params})->usize{{subject::{NAME}(t{arg})}}\n'
    rs+=rpfn('pos',f'core::mem::offset_of!({rt},{link["r_cursor"]})')
    for key,ty,op in [('size',rt,'size_of'),('align',rt,'align_of'),('stride',nt,'size_of'),('node_align',nt,'align_of')]:
        rs+=rpfn(key,f'core::mem::{op}::<{ty}>()')
    rs+=f'#[no_mangle] pub fn am_data(t:&{rt})->*const {nt}{{let v:&Vec<{nt}>=&t.{arr};v.as_ptr()}}\n'
    rs+=f'#[no_mangle] pub fn am_length(t:&{rt})->usize{{t.{arr}.len()}}\n'
    if arg:
        # Compiler field probes, verified against the actual writes below.
        fields=_access(rust,r'\bstruct\s+'+owner+r'\s*\{([^{}]*)\}')
        require(re.search(r'\b'+arr+r'\s*:\s*Vec\s*<'+rnode+r'>',fields),'wrong parent')
        init=_access(_mask_trivia(r['body']),r'\b'+rnode+r'\s*\{([^{}]*)\}')
        names=re.findall(r'(?:^|,)\s*(\w+)',init)
        require(len(names)==4,'unsupported slot layout')
        for i,f in enumerate(names):
            cprobe('field'+str(i),f'offsetof({node},{f})')
            rs+=rpfn('field'+str(i),f'core::mem::offset_of!({nt},{f})')
        for f in names[:2]:
            rs+=f'fn am_option_{f}(n:&{nt})->&Option<usize>{{&n.{f}}}\n'
        rs+=f'#[no_mangle] pub fn am_none(n:&{nt})->bool{{n.{names[0]}.is_none() && n.{names[1]}.is_none()}}\n'
    return cs,dict(safe_bridge=safe,outer_bridge=rs),layout

