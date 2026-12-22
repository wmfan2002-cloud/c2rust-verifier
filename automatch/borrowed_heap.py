"""Read-only heap footprints for scalar projections and optional cursor reads.

A logical field, not a bytewise copy of its owner, relates the two heaps.
Root layout comes from the compilers. All stores, calls left after inlining,
loops and reads outside the footprint reject the proof. Other live regions
need no shape bound because execution cannot read or write them.
"""
from pathlib import Path
from .vendor.verify_ir import Unsupported
import re
import time
import json
import shutil
import hashlib

ID = r'[A-Za-z_]\w*'
V = r'%[-\w.]+'
def require(ok, why):
    if not ok:
        raise ValueError(why)


def proposals(c, r):
    from .inductive_heap import proposals as paths
    from .region_views import proposals as updates
    inferred=paths(c,r) or updates(c,r)
    if inferred:return inferred
    if (len(c['params']) != 1 or (r.get('receiver') or {}).get('type') != '&self'
            or r.get('scope_kinds') != ['impl']):
        return []
    cp = c['params'][0]
    mt = re.fullmatch(r'(?:const )?((?:struct )?' + ID + r')\s*\*', cp['type'])
    owner = r['qualified_name'].rsplit('::', 1)[0]
    if not mt or not re.fullmatch(ID + r"(?:<(?:'[a-z]\w*|[A-Z])>)?", owner):
        return []
    if not all(re.fullmatch(ID, x) for x in (cp['name'], c['name'], r['name'])):
        return []
    if not (c['name'] == r['name'] or c['name'].endswith('_'+r['name'])):
        return []
    # Concrete instantiation only. The proof never quantifies over generic types.
    ty = re.sub(r"<('[a-z]\w*|[A-Z])>", lambda m: "<'_>" if "'" in m[1] else "<u8>", owner)
    base = dict(kind='borrowed_heap', c_type=mt[1], rust_type=ty)
    cb = re.sub(r'\s+', '', c['body'])
    rb = re.sub(r'\s+', '', r['body'])
    p = cp['name']
    if len(r['params'])==1 and r['params'][0]['type']=='Option<usize>' and c['return_type']=='int' and r['return_type']=='bool':
        # A nullable node corresponds to an optional index into a borrowed Vec.
        # The actual load, layout and absence semantics are checked after compilation.
        cm=re.fullmatch(r'\{return'+p+r'\?'+p+r'->('+ID+r'):0;\}',cb)
        rm=re.search(r'self\.('+ID+r')\.get\(\w+\)\.map_or\(false,\|('+ID+r')\|\2\.('+ID+r')\)',rb)
        if cm and rm and cm[1]==rm[3] and mt[1].startswith('struct ') and re.fullmatch(ID,ty):
            return [dict(base,form='optional_index',field=cm[1],vector=rm[1])]
    if r['params'] or c.get('is_static'):return []
    if c['return_type'] in ('size_t','uint64_t','unsigned long') and r['return_type'] in ('usize','u64'):
        f = re.fullmatch(r'\{self\.('+ID+r')\}', rb)
        if f and p+'->'+f[1] in cb:
            return [dict(base, form='field', field=f[1])]
    if c['return_type']=='int' and r['return_type']=='bool':
        f = re.fullmatch(r'\{return'+p+r'->('+ID+r')&&\*'+p+r'->\1==[^;]+;\}',cb)
        if f and re.fullmatch(r'\{self\.'+ID+r'\(\)==Some\(.+\)\}',rb):
            return [dict(base, form='optional_byte', field=f[1])]
    return []


def function(ir, name):
    match = re.findall(r'^define ([^\n]+) @'+re.escape(name)+r'\(([^\n]*)\) [^\n]*\{\n(.*?)^\}',ir,re.M|re.S)
    require(len(match)==1, 'missing or ambiguous definition '+name)
    ret,args,body=match[0]
    return ret.split()[-1],args,[s for x in body.splitlines() if (s:=x.partition(';')[0].strip())]


def constant(ir, name):
    alias=re.findall(r'^@'+re.escape(name)+r' = (?:unnamed_addr )?alias i64 \(\), ptr @('+ID+r')$',ir,re.M)
    require(len(alias)<=1,'ambiguous layout alias')
    ty,args,body=function(ir,alias[0] if alias else name)
    require(ty=='i64' and not args and len(body) in (1,2) and
            (len(body)==1 or body[0].endswith(':')) and re.fullmatch(r'ret i64 \d+',body[-1]),
            'unresolved layout '+name)
    return int(body[-1].split()[-1])


def extract(ir, name, side, layout):
    """Translate the entire reachable acyclic CFG. No pattern-only verdicts."""
    ret,args,body=function(ir,name)
    indexed=layout.get('indexed',False)
    nullable=indexed and side=='c'
    parts=args.split(', ')
    require(len(parts)==(2 if indexed and side=='rust' else 1) and
            parts[0].startswith('ptr ') and 'readonly' in parts[0],
            'expected a read-only receiver')
    root=parts[0].split()[-1]
    initial={root:('ptr',('root',0))}
    if nullable:
        require('nonnull' not in args and 'dereferenceable(' not in args,'nonnullable node')
    if len(parts)==2:
        require(re.fullmatch(r'i64 (?:noundef )?'+V,parts[1]),'non-usize index')
        initial[parts[1].split()[-1]]=('i64','idx')
    require(re.fullmatch(V,root),'unnamed receiver')
    # LLVM implicit block immediately follows numbered arguments.
    entry=str(int(root[1:])+1) if root[1:].isdigit() else 'entry'
    if body[0].endswith(':'):
        entry=body.pop(0)[:-1]
    blocks={entry:[]}
    label=entry
    for line in body:
        if line.endswith(':'):
            label=line[:-1]
            require(label not in blocks,'duplicate block')
            blocks[label]=[]
        else:
            if indexed and '!range ' in line:
                tag=re.search(r', !range !(\d+)',line)
                require(tag and ' = load i8,' in line and
                        re.search('^!'+tag[1]+r' = !\{i8 0, i8 2\}$',ir,re.M),'unexpected range metadata')
                line=line.replace(tag[0],'')
            blocks[label].append(re.sub(r'(?:, !(?:noundef|tbaa|nonnull|alias.scope|noalias) !\d+)+$','',line))
    require(0<len(blocks)<=8,'unsupported CFG size')
    paths=[]; bad=[]; loads=[]; visited=set()
    def visit(label,pred,env,guard,seen):
        require(label in blocks and label not in seen and len(paths)<32,'cyclic or unresolved control flow')
        visited.add(label)
        lines=blocks[label]
        require(lines,'empty block')
        def val(token,ty):
            if token=='null' and ty=='ptr':return 'null'
            if ty=='i1' and token in ('true','false'):return token
            if ty.startswith('i') and ty!='i1' and re.fullmatch('-?[0-9]+',token):
                w=int(ty[1:])
                return f'(_ bv{int(token)%(1<<w)} {w})'
            require(token in env and env[token][0]==ty, 'untyped operand '+token)
            return env[token][1]
        for line in lines[:-1]:
            var,sep,op=line.partition(' = ')
            require(sep and re.fullmatch(V,var) and var not in env,'effect or bad SSA '+line)
            if indexed and (m:=re.fullmatch(r'getelementptr i8, ptr ('+V+r'), i64 (\d+)',op)):
                require(val(m[1],'ptr')=='node' and int(m[2])==layout['field']<layout['stride'],
                        'non-inbounds GEP not confined to selected node')
                result=('ptr','flag')
            elif m:=re.fullmatch(r'getelementptr inbounds(?: nuw)? i8, ptr ('+V+r'), i64 ('+V+r'|\d+)',op):
                ptr=val(m[1],'ptr')
                if ptr==('root',0) and m[2].isdigit():
                    require(int(m[2])<layout['size'],'field address outside receiver')
                    result=('ptr',('root',int(m[2])))
                elif indexed and ptr=='node' and m[2].isdigit():
                    require(int(m[2])==layout['field']<layout['stride'],'wrong node field')
                    result=('ptr','flag')
                elif not indexed and ptr=='base' and val(m[2],'i64')=='idx':
                    bad.append(f'(and {guard} (not (bvult idx len)))')
                    result=('ptr','element')
                else:raise ValueError('unsupported pointer arithmetic')
            elif indexed and (m:=re.fullmatch(r'getelementptr inbounds(?: nuw)? (%(?:"[^"]+"|[-\w.$]+)), ptr ('+V+r'), i64 ('+V+')',op)):
                from .vendor.layout_ir import Layout
                require(val(m[2],'ptr')=='base' and val(m[3],'i64')=='idx','unexpected vector address')
                require(Layout(ir).supported(m[1])['size']==layout['stride'],'wrong vector stride')
                bad.append(f'(and {guard} (not (bvult idx len)))')
                result=('ptr','node')
            elif m:=re.fullmatch(r'load (ptr|i64|i32|i8), ptr ('+V+r'), align (\d+)',op):
                ptr=val(m[2],'ptr')
                align=int(m[3])
                if isinstance(ptr,tuple) and ptr[0]=='root':
                    off=ptr[1]
                    if nullable:bad.append(f'(and {guard} (not present))')
                    require(off in layout['slots'] and off+(4 if m[1]=='i32' else 8)<=layout['size'] and
                            layout['align']%align==0 and off%align==0,'unsupported field or alignment')
                    result=layout['slots'][off]
                    require(result[0]==m[1],'field type mismatch')
                    if '!nonnull' in next((l for l in body if l.startswith(var+' = ')), ''):
                        require(result[1]=='base','unjustified nonnull load')
                elif indexed and (ptr=='flag' or (ptr=='node' and layout['field']==0)):
                    require(m[1]=='i8' and layout['node_align']%align==0 and layout['field']%align==0,
                            'misaligned node flag')
                    result=('i8','r_flag')
                elif ptr in ('cursor','element') and m[1]=='i8' and align==1:
                    bad.append(f'(and {guard} '+('(not present)' if ptr=='cursor' else '(not (bvult idx len))')+')')
                    result=('i8', 'c_byte' if ptr=='cursor' else 'r_byte')
                else:raise ValueError('load escapes footprint')
                loads.append([str(ptr),result[1]])
            elif m:=re.fullmatch(r'icmp (eq|ne|ult|uge) (ptr|i8|i64) (\S+), (\S+)',op):
                cmp,ty,x,y=m.groups()
                a,b=val(x,ty),val(y,ty)
                if ty=='ptr':
                    require(b=='null' and cmp in ('eq','ne') and a in (('root',0),'cursor','base'),'pointer comparison')
                    eq='(not present)' if a=='cursor' or nullable else 'false'
                    result=('i1',eq if cmp=='eq' else f'(not {eq})')
                else:
                    op2={'eq':'=','ne':'distinct','ult':'bvult','uge':'bvuge'}[cmp]
                    result=('i1',f'({op2} {a} {b})')
            elif indexed and (m:=re.fullmatch(r'select i1 (\S+), i1 (\S+), i1 (\S+)',op)):
                cond,yes,no=[val(x,'i1') for x in m.groups()]
                result=('i1',f'(ite {cond} {yes} {no})')
            elif indexed and (m:=re.fullmatch(r'trunc(?: nuw)? i8 ('+V+r') to i1',op)):
                require(val(m[1],'i8')=='r_flag','not a valid boolean field')
                result=('i1','(= r_flag (_ bv1 8))')
            elif m:=re.fullmatch(r'zext i1 ('+V+r') to i32',op):
                result=('i32',f'(ite {val(m[1],"i1")} (_ bv1 32) (_ bv0 32))')
            elif m:=re.fullmatch(r'phi (i1|i32|i64) (.+)',op):
                incoming=re.findall(r'\[ ([^ ,]+), %([-\w.]+) \]',m[2])
                opts=[x for x,y in incoming if y==pred]
                require(len(opts)==1,'unresolved phi')
                result=(m[1],val(opts[0],m[1]))
            else:raise ValueError('unmodeled instruction '+op)
            env[var]=result
        term=lines[-1]
        def go(target,g):
            visit(target,label,env.copy(),g,seen|{label})
        if m:=re.fullmatch(r'br label %([-\w.]+)',term):
            go(m[1],guard)
        elif m:=re.fullmatch(r'br i1 ('+V+r'), label %([-\w.]+), label %([-\w.]+)',term):
            cond=val(m[1],'i1')
            go(m[2],f'(and {guard} {cond})')
            go(m[3],f'(and {guard} (not {cond}))')
        elif m:=re.fullmatch(r'ret (i64|i32|i1) (\S+)',term):
            require(m[1]==ret,'return type')
            v=val(m[2],ret)
            if ret=='i1':v=f'(ite {v} (_ bv1 32) (_ bv0 32))'
            paths.append((guard,v))
        else:raise ValueError('unmodeled terminator '+term)
    visit(entry,None,initial,'true',set())
    require(visited==blocks.keys() and paths and loads,'incomplete path exploration')
    bad.append('(not (or '+' '.join(p[0] for p in paths)+'))' if len(paths)>1 else '(not '+paths[0][0]+')')
    return dict(side=side,paths=paths,loads=loads,bad=bad,return_type=ret,stride=layout.get('stride'))


def replay(path, deadline):
    import cvc5
    solver=cvc5.Solver()
    remain=int((deadline-time.monotonic())*1000)
    require(remain>0,'solver deadline exceeded')
    solver.setOption('tlimit-per',str(remain))
    p=cvc5.InputParser(solver)
    p.setFileInput(cvc5.InputLanguage.SMT_LIB_2_6,str(path))
    answers=[]
    while not (cmd:=p.nextCommand()).isNull():
        answer=cmd.invoke(solver,p.getSymbolManager()).strip()
        if answer:answers.append(answer)
    require(len(answers)==1,'expected one replay answer')
    return answers[0]


def check(c,r,form,out,deadline,log):
    if form=='field':
        require(c['return_type']==r['return_type']=='i64','incompatible scalar type')
        common='(declare-const c_field (_ BitVec 64))\n(declare-const r_field (_ BitVec 64))\n(assert (= c_field r_field))\n'
        phases={'domain':'true'}
    elif form=='optional_index':
        require(c['return_type']=='i32' and r['return_type']=='i1','incompatible flag types')
        max_len=(2**63-1)//r['stride']
        common=f"""(declare-const present Bool)
(declare-const some Bool)
(declare-const idx (_ BitVec 64))
(declare-const len (_ BitVec 64))
(declare-const c_flag (_ BitVec 32))
(declare-const r_flag (_ BitVec 8))
(assert (bvule len (_ bv{max_len} 64)))
(assert (= present (and some (bvult idx len))))
(assert (bvule r_flag (_ bv1 8)))
(assert (=> present (= c_flag ((_ zero_extend 24) r_flag))))
"""
        phases={'domain-live':'present','domain-absent':'(not some)',
                'domain-past-end':'(and some (not (bvult idx len)))'}
    else:
        require(c['return_type']=='i32' and r['return_type']=='i1','incompatible predicate types')
        # C pointer is either null or addresses the same octet as the slice cursor.
        # Other fields and inactive allocations are existential frame resources.
        common="""(declare-const present Bool)
(declare-const len (_ BitVec 64))
(declare-const idx (_ BitVec 64))
(declare-const c_byte (_ BitVec 8))
(declare-const r_byte (_ BitVec 8))
(assert (bvule len (_ bv9223372036854775807 64)))
(assert (= present (bvult idx len)))
(assert (=> present (= c_byte r_byte)))
"""
        phases={'domain-live':'present','domain-absent':'(not present)'}
    if form=='optional_index':
        r=dict(r)
        r['bad']=[f'(and some {bad})' for bad in r['bad']]
        r['paths']=[(f'(and some {guard})',val) for guard,val in r['paths']]+[
            ('(not some)',r['none'])]
    phases['memory-safety']='(or '+' '.join(c['bad']+r['bad'])+')'
    diff=[f'(and {a} {b} (distinct {x} {y}))' for a,x in c['paths'] for b,y in r['paths']]
    phases['query']='(or '+' '.join(diff)+')' if len(diff)>1 else diff[0]
    for name,formula in phases.items():
        q=out/(name+'.smt2')
        q.write_text('(set-logic QF_BV)\n'+common+'(assert '+formula+')\n(check-sat)\n')
        log[name]=replay(q,deadline)
        require(log[name]==('sat' if name.startswith('domain') else 'unsat'),name+' returned '+log[name])
        require(replay(q,deadline)==log[name],'inconsistent archived query')


def verify(c,r,rel,croot,rroot,out,timeout_s,c_flags,crate_config):
    from .verify import _source, _hash, _write, _execute, _tree_hashes
    from .crate import build
    start=time.monotonic()
    deadline=start+timeout_s
    out=Path(out).resolve()
    roots={'c':Path(croot).resolve(),'rust':Path(rroot).resolve()}
    res=dict(status='UNKNOWN',backend='borrowed-heap-footprint-llvm-smt',
             candidate=dict(c=c,rust=r,argument_mapping=rel),coverage_discharged=False)
    if out.exists() and any(out.iterdir()):return dict(res,reason='nonempty output directory')
    out.mkdir(parents=True,exist_ok=True)
    try:
        require(rel in proposals(c,r),'untrusted or stale footprint relation')
        from .finite_contracts import validate_sources
        validate_sources(c,r,roots['c'],roots['rust'],c_flags)
        before={lang:_tree_hashes(path) for lang,path in roots.items()}
        _write(out/'source-sha256.json',before)
        cp,rp=_source(roots['c'],c),_source(roots['rust'],r)
        for f,path in ((c,cp),(r,rp)):
            require(_hash(path)==f['source_sha256'],'source hash mismatch')
        ct,rt,field=rel['c_type'],rel['rust_type'],rel['field']
        byte=rel['form']=='optional_byte'
        indexed=rel['form']=='optional_index'
        csrc=f'''#include <stddef.h>
#include {json.dumps(str(cp))}
size_t am_size(void) {{ return sizeof({ct}); }}
size_t am_align(void) {{ return _Alignof({ct}); }}
size_t am_field(void) {{ return offsetof({ct},{field}); }}
'''
        if indexed:
            csrc+=f"""_Static_assert(__builtin_types_compatible_p(__typeof__((({ct}*)0)->{field}), int), "flag type");
int automatch_entry(const {ct} *p) {{ return {c['name']}(p); }}
"""
        elif byte:
            csrc+=f'_Static_assert(__builtin_types_compatible_p(__typeof__((({ct}*)0)->{field}), const char *), "cursor type");\n'
        else:
            csrc+=f'_Static_assert(__builtin_types_compatible_p(__typeof__((({ct}*)0)->{field}), unsigned long), "field type");\n'
        rs=f"""#[unsafe(no_mangle)] pub fn automatch_entry(x: &{rt}) -> {r['return_type']} {{ x.{r['name']}() }}
#[unsafe(no_mangle)] pub fn am_size() -> usize {{ core::mem::size_of::<{rt}>() }}
#[unsafe(no_mangle)] pub fn am_align() -> usize {{ core::mem::align_of::<{rt}>() }}
"""
        if indexed:
            from .extract import _mask_trivia
            vector=rel['vector']
            node_types=re.findall(r'\b'+re.escape(vector)+r'\s*:\s*Vec<('+ID+r')>',_mask_trivia(rp.read_text()))
            require(len(set(node_types))==1,'unresolved vector element')
            node=node_types[0]
            rs=f"""#[unsafe(no_mangle)] pub fn automatch_entry(t:&{rt},i:usize)->bool {{ t.{r['name']}(Some(i)) }}
#[unsafe(no_mangle)] pub fn am_none(t:&{rt})->bool {{ t.{r['name']}(None) }}
#[unsafe(no_mangle)] pub fn am_field()->usize {{ core::mem::offset_of!({node},{field}) }}
#[unsafe(no_mangle)] pub fn am_stride()->usize {{ core::mem::size_of::<{node}>() }}
#[unsafe(no_mangle)] pub fn am_node_align()->usize {{ core::mem::align_of::<{node}>() }}
#[unsafe(no_mangle)] pub fn am_data(t:&{rt})->*const {node} {{ let v:&Vec<{node}>=&t.{vector}; v.as_ptr() }}
#[unsafe(no_mangle)] pub fn am_length(t:&{rt})->usize {{ t.{vector}.len() }}
#[unsafe(no_mangle)] pub fn am_size()->usize {{ core::mem::size_of::<{rt}>() }}
#[unsafe(no_mangle)] pub fn am_align()->usize {{ core::mem::align_of::<{rt}>() }}
fn am_check_flag(t:&{node})->bool {{ t.{field} }}
"""
        elif byte:
            call=re.search(r'self\.(\w+)\s*\(',r['body'])[1]
            src=rp.read_text()
            hits=re.findall(r'fn\s+'+re.escape(call)+r'\s*\(\s*&self\s*\)\s*->\s*Option<u8>\s*\{\s*self\.('+ID+r')\.get\(self\.('+ID+r')\)\.copied\(\)\s*\}',src)
            require(len(hits)==1,'unresolved shared slice accessor')
            buf,idx=hits[0]
            rs+=f"""#[unsafe(no_mangle)] pub fn am_data(x: &{rt}) -> *const u8 {{ let b: &[u8] = x.{buf}; b.as_ptr() }}
#[unsafe(no_mangle)] pub fn am_length(x: &{rt}) -> usize {{ x.{buf}.len() }}
#[unsafe(no_mangle)] pub fn am_field() -> usize {{ core::mem::offset_of!({rt},{idx}) }}
"""
        else:rs+=f'#[unsafe(no_mangle)] pub fn am_field() -> usize {{ core::mem::offset_of!({rt},{field}) }}\n'
        (out/'adapter.c').write_text(csrc)
        (out/'adapter.rs').write_text(rs)
        cmd=[shutil.which('clang') or 'clang',*(c.get('compile_flags') or []),*(c_flags or []),'-O2','-S','-emit-llvm',str(out/'adapter.c'),'-o',str(out/'c.ll')]
        record=_execute(cmd,deadline-time.monotonic(),out/'clang.log',cwd=roots['c'])
        _write(out/'commands.json',record)
        require(record['returncode']==0,'clang build failed')
        # Append a free function in the file's module. No rewriting of the impl or fields.
        config=dict(crate_config or {})
        config.pop('shared_target_dir',None)
        res['crate']=build(roots['rust'],dict(r,scope_kinds=[]),rs,out,_execute,deadline,config)
        cir,rir=[(out/(lang+'.ll')).read_text() for lang in roots]
        arch=[re.search(r'target triple = "([^-]+)',ir)[1] for ir in (cir,rir)]
        require(arch[0]==arch[1] and arch[0] in ('arm64','x86_64','aarch64'),'incompatible host targets')
        def layout(ir,side):
            slots={constant(ir,'am_field'):('ptr','cursor') if byte and side=='c' else
                   ('i64','idx' if byte else side+'_field')}
            extra={'indexed':indexed}
            if indexed and side=='c':
                slots={constant(ir,'am_field'):('i32','c_flag')}
            if indexed and side=='r':
                slots={}
                extra.update(stride=constant(ir,'am_stride'),field=constant(ir,'am_field'),
                             node_align=constant(ir,'am_node_align'))
                require(0<=extra['field']<extra['stride']<=2048 and
                        extra['stride']%extra['node_align']==0,'invalid node layout')
            if (byte or indexed) and side=='r':
                for fn,typ,meaning in [('am_data','ptr','base'),('am_length','i64','len')]:
                    ty,args,lines=function(ir,fn)
                    if indexed and fn=='am_length' and len(lines) in (5,6):
                        # rustc can attach the isize::MAX allocation invariant of Vec.
                        bound=(2**63-1)//extra['stride']+1
                        pred=re.fullmatch('('+V+r') = icmp ult i64 ('+V+r'), '+str(bound),lines[-3])
                        require(pred and lines[-2]=='tail call void @llvm.assume(i1 '+pred[1]+')'
                                and lines[-1]=='ret i64 '+pred[2],'unexpected vector length assumption')
                        lines=lines[:-3]+lines[-1:]
                    require(ty==typ and len(lines) in (3,4) and lines[0].endswith(':'),'slice layout probe')
                    base=args.split()[-1]
                    off=0
                    if len(lines)==4:
                        m=re.fullmatch('('+V+r') = getelementptr inbounds(?: nuw)? i8, ptr '+re.escape(base)+r', i64 (\d+)',lines[1])
                        require(m,'slice layout address')
                        base,off=m[1],int(m[2])
                    m=re.fullmatch('('+V+') = load '+ty+', ptr '+re.escape(base)+r', align 8(?:, !\w+ !\d+)*',lines[-2])
                    require(m and lines[-1]=='ret '+ty+' '+m[1] and off not in slots,'ambiguous slice slot')
                    slots[off]=(ty,meaning)
            return dict(size=constant(ir,'am_size'),align=constant(ir,'am_align'),slots=slots,**extra)
        cl,rl=layout(cir,'c'),layout(rir,'r')
        ci=extract(cir,'automatch_entry' if indexed else c['name'],'c',cl)
        ri=extract(rir,'automatch_entry','rust',rl)
        if indexed:
            ty,args,lines=function(rir,'am_none')
            require(ty=='i1' and len(lines)==2 and lines[0].endswith(':') and
                    lines[1] in ('ret i1 false','ret i1 true'),'unresolved None path')
            ri['none']='(_ bv1 32)' if lines[1]=='ret i1 true' else '(_ bv0 32)'
        _write(out/'footprint.json',dict(c=ci,rust=ri,c_layout=cl,rust_layout=rl))
        res['observation_contract']=dict(
            inputs='Live aligned initialized non-null C root and valid shared Rust receiver '+rt+
              ('. C cursor null iff index outside slice. Otherwise live byte at cursor equals slice[index].' if byte else '. Equal unsigned field '+field+'.'),
            schema_version=1,kind='borrowed_heap',relation=dict(rel),
            memory=dict(policy='readonly_footprint',frame='All other live regions preserved. No concurrent mutation.'),
            observations=['return','read_only_frame'],repository_equivalence='UNKNOWN',
            return_value='Exact 0/1 versus bool' if byte or indexed else 'Exact unsigned 64-bit value',
            termination='Complete acyclic LLVM CFG, inlined accesses only')
        if indexed:
            res['observation_contract']['inputs']=(
                f'Valid shared {rt} with any live Vec length. C pointer null for None or index >= length. '
                f'For an in-bounds index the live aligned C node has integer {field} equal to the selected '
                f'Rust boolean {field} as 0 or 1. All other fields framed.')
        contract=res['observation_contract']
        contract['sha256']=hashlib.sha256(json.dumps(contract,sort_keys=True).encode()).hexdigest()
        res['scope']=contract['inputs']
        res['solver']={}
        check(ci,ri,rel['form'],out,deadline,res['solver'])
        res['source_inputs_unchanged']=before=={lang:_tree_hashes(path) for lang,path in roots.items()}
        require(res['source_inputs_unchanged'],'input changed')
        _write(out/'artifact-sha256.json',{f.name:_hash(f) for f in out.iterdir() if f.is_file()})
        res.update(status='PROVED_SCOPED',query_replay={'matches':True},
                   native_validation={'performed':False,'reason':'no fabricated native heap objects'})
    except (ValueError,TypeError,KeyError,IndexError,OSError,RuntimeError,ArithmeticError,Unsupported) as e:
        res['reason']=str(e)
    res['seconds']=round(time.monotonic()-start,3)
    _write(out/'result.json',res)
    return res
