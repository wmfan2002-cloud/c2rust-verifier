"""Translation validation for source-level relational families.

The backend accepts only fully parsed bodies and named, checked operations.
The two compilers type-check in the actual translation unit and crate. SMT
is generated from the source transition, not inferred from a test result.
"""
import json,re,time,hashlib,shutil
from pathlib import Path
from .borrowed_heap import require,replay
from .relational_chc import _product_lock
from .families import proposals,structural_class
from .finite_contracts import validate_sources
from .extract import extract_c,extract_rust
from .verify import _source,_hash,_tree_hashes,_execute,_write

def children(n):
    return [v for v in n.named_children if v.type not in ('comment','line_comment','block_comment')]
def txt(n):return n.text.decode()
def at(n,key):return n.child_by_field_name(key)
def norm(n):
    """Unambiguous per-token form, comments removed only between tokens."""
    if n.type in ('comment','block_comment','line_comment'):return ''
    if n.type in ('char_literal','string_literal','string_content') or not n.child_count:return txt(n)
    return ''.join(norm(x) for x in n.children)
def one(n):
    a=children(n);require(len(a)==1,'expected single operand');return a[0]
def parser(lang):
    from tree_sitter import Parser,Language
    if lang=='c':import tree_sitter_c as lng
    else:import tree_sitter_rust as lng
    return Parser(Language(lng.language()))

class Sources:
    def __init__(self,c,r,roots,unit,aux=None):
        self.aux=aux or {}
        self.c=c;self.r=r;self.used={};self.roots=roots;self.unit=unit
        self.entries={'c':{},'rust':{}}
        for lang,fns in [('c',extract_c(roots['c'],compile_config={c['file']:c.get('compile_flags',[]),**{key:[] for key in self.aux}})),
                         ('rust',extract_rust(roots['rust']))]:
            for f in fns:
                if lang=='c' and f.file!=c['file'] and f.file not in self.aux:continue
                self.entries[lang].setdefault(f.name,[]).append(f.to_dict())
        self.parsed={};self.cp=parser('c');self.rp=parser('rust')
        self.cdefs={}
        self.origins={}
        for path,body in [(c['file'],unit),*self.aux.items()]:
            self.load_unit(path,body)
        require(not self.cdefs.keys() & {'strtol','strncmp','strchr','strlen','realloc','qsort','memmove','memcpy','malloc'},'shadowed C intrinsic')
    def load_unit(self,path,body):
        for n in self.cp.parse(body.encode()).root_node.named_children:
            if n.type!='function_definition':continue
            sig=at(n,'declarator')
            while sig and sig.type!='identifier':sig=at(sig,'declarator')
            if sig:
                self.cdefs.setdefault(txt(sig),[]).append(n)
                self.origins[txt(sig)]=path
    def get(self,lang,name,owner=None,file=None):
        items=self.entries[lang].get(name,[])
        if owner:items=[x for x in items if x['qualified_name']==owner]
        if file:items=[x for x in items if x['file']==file]
        if lang=='rust' and len(items)>1 and self.r and self.r['file'] and name==self.r['name'] and owner==self.r['qualified_name']:
            items=[x for x in items if x['file']==self.r['file']]
        require(len(items)==1,'unresolved or overloaded function '+name)
        f=items[0]
        if lang=='rust':
            require(not any(re.search(r'\b(cfg|cfg_attr|target_feature|naked|link_name)\b',a) for a in f['attributes']),'conditional function')
            file=self.roots['rust']/f['file']
            tree=self.parsed.setdefault(f['file'],self.rp.parse(file.read_bytes()))
            require(not tree.root_node.has_error,'Rust syntax')
            pos=tree.root_node.descendant_for_point_range((f['line']-1,f['column']-1),(f['line']-1,f['column']-1))
            while pos and pos.type!='function_item':pos=pos.parent
            require(pos and txt(at(pos,'name'))==name and txt(at(pos,'body'))==f['body'],'Rust body identity')
            # Check ordinary source calls only. Custom redeclarations of
            # standard containers or variants invalidate library summaries.
            from .extract import _mask_trivia
            body=_mask_trivia(file.read_text())
            require(not re.search(r'\b(?:struct|type|enum|trait|fn|mod)\s+(?:Vec|String|Option|Some|None|Ok|Err|std|Ordering|c_long)\b',body),'shadowed Rust library')
            require(not re.search(r'\bmacro_rules!\s*matches\b',body),'shadowed Rust predicate')
            require('unsafe ' not in txt(pos).split('{')[0] and 'async ' not in txt(pos).split('{')[0],'unsupported function modifiers')
            node=pos
        else:
            defs=self.cdefs.get(name,[])
            require(len(defs)==1,'preprocessed function resolution '+name)
            node=defs[0];require(self.origins[name]==f['file'] and not node.has_error,'C unit identity '+name)
        self.used[lang+' '+f['qualified_name']]=dict(file=f['file'],lines=[f['line'],f['end_line']],
            source=f['source_sha256'],body=hashlib.sha256(at(node,'body').text).hexdigest())
        return f,at(node,'body')
    def target(self,lang):
        f=self.c if lang=='c' else self.r
        return self.get(lang,f['name'],f['qualified_name'])
    def path(self,lang,f):return self.roots[lang]/f['file']

def bridge(r):
    def ty(v):
        # Only instantiate whole type variables, never the prefix of a
        # concrete type name such as Tree or Frame.
        return re.sub(r'&mut F\b','&mut fn(&u8) -> bool',re.sub(r'\bT\b','u8',v))
    ps=[ty(x['type']) if x['type']!='F' else 'fn(&u8) -> bool' for x in r['params']]
    if r['return_type']=='Option<&T>':
        ps=[x.replace('&u8', "&'b u8") for x in ps]
    name=r['name']
    if '::' in r['qualified_name']:
        owner=r['qualified_name'].split('::')[0]
        if r.get('receiver'):
            receiver=r['receiver']['type'].removesuffix('self')
            if r['return_type']=='Option<&T>':receiver="&'b "
            ps.insert(0,receiver+ty(re.sub(r"<'\w+, T>","<'_, u8>",re.sub(r"<'\w+>","<'_>",owner))))
            name=owner.split('<')[0]+'::'+name
        else:name=owner.replace('<T>','::<u8>')+'::'+name
    names=['arg'+str(i) for i in range(len(ps))]
    params=','.join(n+':'+t for n,t in zip(names,ps))
    return '#[unsafe(no_mangle)] pub fn automatch_entry'+("<'b>" if r['return_type']=='Option<&T>' else '')+'('+params+')->'+ty(r['return_type']).replace('&u8',"&'b u8")+'{'+name+'('+','.join(names)+')}\n'

def derive(c,r,rel,roots,unit,aux=None):
    import z3
    ctx=Sources(c,r,roots,unit,aux)
    if rel['form'] in ('token_order','record_decision','project_order'):
        from .order_proof import derive as check
    elif rel['form'] in ('ordered_slot','ordered_borrow','extreme_cursor'):
        from .ordered_proof import derive as check
    elif rel['form'] in ('word_load','prefix_fold','bit_refill','bit_take','bit_request','framed_copy','prefix_lookup','histogram_scatter'):
        from .stream_proof import derive as check
    elif rel['form'] in ('rotate_slice','segment_view'):
        from .slice_proof import derive as check
    elif rel['form'] in ('word_product','word_repeat','word_bisection'):
        from .word_proof import derive as check
    elif rel['form'] in ('prefix_copy','initialized_copy'):
        from .block_transfer import derive as check
    elif rel['form']=='packed_lanes':
        from .lanes import derive as check
    elif rel['form']=='arena_collect':
        from .arena_fold import derive as check
    elif rel['form']=='packed_output':
        from .packed_proof import derive as check
    elif rel['form']=='range_visit':
        from .range_proof import derive as check
    elif rel['form']=='text_filter':
        from .filter_proof import derive as check
    elif rel['form']=='tree_fold':
        from .fold_proof import derive as check
    elif rel['form'] in ('sort_region','vector_append'):
        from .vector_proof import derive as check
    elif rel['form']=='byte_decode':
        from .decode_proof import derive as check
    elif rel['form']=='clip_intervals':
        from .interval_proof import derive as check
    else:
        from .sequence_proof import derive as check
    contract,goals=check(ctx,rel)
    require({'domain','memory-safety','query'}<=goals.keys(),'incomplete obligations')
    contract.update(form=rel['form'],dependencies=ctx.used,partition=structural_class(c),
        guarantee='source induction under stated representation invariants and library specifications',
        repository_equivalence='UNKNOWN',level='source transition system',language_model='LP64, standard library operations as specified, sufficient stack and successful internal allocations')
    return contract,goals

def encode(formula):
    import z3
    s=z3.Solver()
    s.add(formula)
    return ('(set-logic ALL)\n'+s.to_smt2()).encode()
def check_formulae(goals,folder,deadline):
    from .portfolio import replay_z3
    log={}
    for name,q in goals.items():
        path=folder/(name+'.smt2')
        blob=encode(q);path.write_bytes(blob)
        ms=int((deadline-time.monotonic())*1000)
        require(ms>0,'deadline exceeded')
        expected='sat' if name.startswith('domain') else 'unsat'
        primary=replay(path,deadline)
        secondary=replay_z3(blob, max(1,min(300000,int((deadline-time.monotonic())*1000))))
        if primary!=expected or secondary['answer']!=expected:
            _write(folder/'failed-check.json',dict(name=name,expected=expected,cvc5=primary,z3=secondary))
            raise ValueError(f'failed {name} cvc5={primary} z3={secondary["answer"]}')
        log[name]=expected
    return log

def dependency_units(c,cr):
    require(not c.get('compile_flags'),'cross-unit flags require explicit resolution')
    units=set()
    for f in extract_c(cr):
        if f.name in c.get('callees',()) and f.file!=c['file']:
            path=(cr/f.file).resolve()
            require(path.is_relative_to(cr.resolve()) and path.suffix=='.c' and not f.to_dict().get('compile_flags'),'nondefault dependency')
            units.add(f.file)
    require(0<len(units)<=8,'external functions not resolved')
    return sorted(units)

def verify(c,r,m,cr,rr,out,timeout,flags,cfg):
    from .crate import build
    out=Path(out).resolve()
    res=dict(status='UNKNOWN',candidate=dict(c=c,rust=r,argument_mapping=m),backend='relational-source-induction-smt',coverage_discharged=False)
    if out.exists() and any(out.iterdir()):return dict(res,reason='nonempty output')
    out.mkdir(parents=True,exist_ok=True)
    roots={'c':Path(cr).resolve(),'rust':Path(rr).resolve()}
    started=time.monotonic(); deadline=started+timeout
    try:
        require(m in proposals(c,r),'inapplicable family')
        require(not flags,'source family requires default preprocessor flags')
        validate_sources(c,r,roots['c'],roots['rust'])
        before={k:_tree_hashes(p) for k,p in roots.items()}
        _write(out/'source-sha256.json',before)
        cpath=_source(roots['c'],c)
        pre='#include '+json.dumps(str(cpath))+'\n'
        pre+='_Static_assert(sizeof(void*)==8 && sizeof(long)==8 && sizeof(int)==4 && (int)2147483648L==(-2147483647-1),"LP64");\n'
        (out/'adapter.c').write_text(pre)
        # Type-check the complete library without rewriting or abstracting its callees.
        rust=bridge(r)
        (out/'adapter.rs').write_text(rust)
        cmds=[]
        for args,target in [(['-E','-P'],'unit.i'),(['-O2','-S','-emit-llvm'],'c.ll')]:
            includes=['-I',str(roots['c']),'-I',str(cpath.parent)]
            cmd=[shutil.which('clang') or 'clang',*includes,*c.get('compile_flags',[]),*args,str(out/'adapter.c'),'-o',str(out/target)]
            answer=_execute(cmd,deadline-time.monotonic(),out/(target+'.log'),cwd=roots['c'])
            cmds.append(answer)
            _write(out/'commands.json',cmds)
            require(answer['returncode']==0,'compilation failed '+target)
        aux={}
        if m['form']=='packed_output':
            linked=dependency_units(c,roots['c'])
            for i,path in enumerate(linked):
                raw=out/('external-'+str(i)+'.i')
                cmd=[shutil.which('clang') or 'clang','-I',str(roots['c']),'-I',str((roots['c']/path).parent),'-E','-P',str(roots['c']/path),'-o',str(raw)]
                answer=_execute(cmd,deadline-time.monotonic(),out/(raw.name+'.log'),cwd=roots['c'])
                cmds.append(answer)
                require(answer['returncode']==0,'dependent unit compilation')
                aux[path]=raw.read_text()
            cmd=[shutil.which('clang') or 'clang',*includes,'-shared','-fPIC','-O2',str(out/'adapter.c'),
                  *(str(roots['c']/p) for p in linked),'-o',str(out/'linked-library.so')]
            answer=_execute(cmd,deadline-time.monotonic(),out/'link.log',cwd=roots['c'])
            cmds.append(answer)
            _write(out/'commands.json',cmds)
            require(answer['returncode']==0,'joint C linkage')
            _write(out/'auxiliary.json',aux)
        config=dict(cfg or {})
        config.pop('shared_target_dir',None)
        require(not config.get('features') and not config.get('no_default_features'),'non-default features need resolved Rust AST')
        require(not (roots['rust']/'build.rs').exists(),'generated Rust source not modeled')
        lib=roots['rust']/'src/lib.rs'
        if lib.exists() and re.search(r'#!\[\s*(?:forbid|deny)\(unsafe_code\)',lib.read_text()):
            from .external_crate import build as ext,NAME
            own=r['qualified_name'].split('::')[0]
            free=not r.get('receiver') and '::' not in r['qualified_name'] and all(x['type'] in ('&mut [u8]','&[u8]','usize','u8','u32') for x in r['params']) and r['return_type']=='Result<()>'
            require(free or (re.fullmatch(r'\w+',own) and r['receiver'] and (r['return_type'] in ('()','Result<()>') or m['form']=='arena_collect')),'unsafe-free projection needs supported types')
            safe='/// Typed observation for the verifier.\n'+rust.split('] ',1)[1].replace('automatch_entry',NAME)
            outer=rust.split('{')[0].replace(' '+own,' subject::'+own)+'{subject::'+NAME+'('+','.join('arg'+str(i) for i in range(len(r['params'])+int(not free)))+')}'
            outer=outer.replace('&'+own,'&subject::'+own).replace('->Result<()>','->subject::Result<()>')
            (out/'adapter.rs').write_text(safe+'\n'+outer)
            if m['form']=='arena_collect':
                # Re-exported nominal arguments must resolve in the outer crate.
                for ty in (r['params'][1]['type'].removeprefix('&mut '),r['return_type'].removeprefix('Result<(), ').removesuffix('>')):
                    require(ty.isidentifier(),'unsupported nominal type')
                    outer=re.sub(r'(?<!::)\b'+re.escape(ty)+r'\b','subject::'+ty,outer)
                (out/'adapter.rs').write_text(safe+'\n'+outer)
            res['crate']=ext(roots['rust'],r,dict(safe_bridge=safe,outer_bridge=outer),out,_execute,deadline,config)
        else:
            res['crate']=build(roots['rust'],dict(r,scope_kinds=[]),rust,out,_execute,deadline,config)
        for side in ('c','rust'):
            ir=(out/(side+'.ll')).read_text()
            require(re.search(r'target triple = "(arm64|aarch64|x86_64)-',ir),'unrecognized ABI')
        require(_product_lock.acquire(timeout=max(0,deadline-time.monotonic())),'family solver busy')
        try:
            contract,goals=derive(c,r,m,roots,(out/'unit.i').read_text(),aux)
            queries=check_formulae(goals,out,deadline)
        finally:_product_lock.release()
        require(before=={k:_tree_hashes(p) for k,p in roots.items()},'sources changed')
        contract['sha256']=hashlib.sha256(json.dumps(contract,sort_keys=True).encode()).hexdigest()
        status='CONDITIONAL_ONLY' if contract.get('model')=='ctype_defined_only' else 'PROVED_SCOPED'
        res.update(status=status,solver=queries,source_inputs_unchanged=True,query_replay={'matches':True},
                   observation_contract=contract,scope=contract['inputs'])
        _write(out/'artifact-sha256.json',{p.name:_hash(p) for p in out.iterdir() if p.is_file()})
    except Exception as exc:
        res.update(status='UNKNOWN',reason=type(exc).__name__+': '+str(exc)[:400])
    res['seconds']=round(time.monotonic()-started,3)
    _write(out/'result.json',res)
    return res

