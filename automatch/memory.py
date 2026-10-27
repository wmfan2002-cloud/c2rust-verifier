"""Transpiler-independent typed memory relation proposals and proof orchestration.

Relations are hypotheses, not recovered provenance. Caller satisfaction of the
nonnull/disjoint/extent contract is a separate obligation and is never inferred.
"""
import copy
import hashlib
import itertools
import json
from pathlib import Path
import re
import time

INTEGERS={s+str(n) for s in ['u','i'] for n in [8,16,32,64]}

def c_pointer(p):
    from .verify import _c_type
    nominal=' '.join(p.get('type','').split())
    m=re.fullmatch(r'(.+?)\s*\*',nominal)
    if not m:return None
    base=m.group(1)
    if re.search(r'\b(?:volatile|restrict|_Atomic)\b',base):return None
    if base.replace('const','').strip()=='void':return {'element':'u8','const':'const' in base,'void':True}
    des=p.get('desugared_type','').rsplit('*',1)[0].strip()
    try:ty=_c_type(base,des)
    except ValueError:return None
    return {'element':ty,'const':'const' in base,'void':False} if ty in INTEGERS else None

def rust_pointer(p):
    ty=' '.join(p.get('type','').split())
    m=re.fullmatch(r'&\s*(mut\s+)?\[\s*([iu](?:8|16|32|64))\s*\]',ty)
    if m:return {'element':m.group(2),'form':'slice','mutable':bool(m.group(1))}
    m=re.fullmatch(r'&\s*(mut\s+)?([iu](?:8|16|32|64))',ty)
    if m:return {'element':m.group(2),'form':'reference','mutable':bool(m.group(1))}
    m=re.fullmatch(r'\*\s*(const|mut)\s+([iu](?:8|16|32|64))',ty)
    if m:return {'element':m.group(2),'form':'raw','mutable':m.group(1)=='mut'}
    return None

def length_names(fn,language):
    from .verify import _c_type,_scalar_type
    found=[]
    for p in fn['params']:
        try:t=_c_type(p['type'],p.get('desugared_type','')) if language=='c' else _scalar_type(p['type'],'Rust')
        except ValueError:continue
        if t in {'u32','u64'}:found.append(p['name'])
    return sorted(found,key=lambda n:(not bool(re.search(r'len|size|count|length|^n$',n,re.I)),n))

def c_shape(fn):
    pointers=[p for p in fn.get('params',[]) if c_pointer(p)]
    return bool(pointers) and len(pointers)<=4

def proposals(c,r,bound=3,limit=6,loop_bound=16):
    if not 0<bound<=16:return []
    cp=[p for p in c['params'] if c_pointer(p)];rp=[p for p in r['params'] if rust_pointer(p)]
    if not 1<=len(cp)<=4 or len(cp)!=len(rp):return []
    clens=length_names(c,'c');rlens=length_names(r,'rust');answers=[];seen=set()
    for rperm in itertools.permutations(rp):
        choices=[]
        for a,b in zip(cp,rperm):
            cs,rs=c_pointer(a),rust_pointer(b)
            if cs['element']!=rs['element']:break
            cls=[None] if rs['form']=='reference' else clens+([None] if rs['form']=='raw' else [])
            rows=[]
            for cl in cls:
                for rl in ([None] if cl is None else ([None]+rlens)):
                    rows.append({'c_arg':a['name'],'rust_arg':b['name'],'c_length':cl,'rust_length':rl,'element':cs['element'],'mutable':rs['mutable'],'rust_form':rs['form']})
            choices.append(rows)
        else:
            for buffers in itertools.islice(itertools.product(*choices),256):
                cused={x for b in buffers for x in [b['c_arg'],b['c_length']] if x is not None}
                rused={x for b in buffers for x in [b['rust_arg'],b['rust_length']] if x is not None}
                cs=[p for p in c['params'] if p['name'] not in cused];rs=[p for p in r['params'] if p['name'] not in rused]
                if len(cs)!=len(rs):continue
                for perm in itertools.islice(itertools.permutations(rs),limit):
                    value={'kind':'bounded_memory','buffers':list(buffers),'scalars':[{'c_arg':a['name'],'rust_arg':b['name']} for a,b in zip(cs,perm)],'max_elements':bound,'loop_bound':loop_bound}
                    try:plan(c,r,value,True)
                    except (ValueError,KeyError,TypeError):continue
                    key=json.dumps(value,sort_keys=True)
                    if key not in seen:answers.append(value);seen.add(key)
                    if len(answers)>=limit:return answers
    return answers

def plan(c,r,relation,crate_context):
    from .verify import _signature
    if not isinstance(relation,dict) or set(relation)!={'kind','buffers','scalars','max_elements','loop_bound'} or relation['kind']!='bounded_memory':raise ValueError('invalid memory relation schema')
    if type(relation['max_elements'])!=int or not 1<=relation['max_elements']<=16:raise ValueError('memory bound must be 1..16')
    if type(relation['loop_bound'])!=int or not 1<=relation['loop_bound']<=64:raise ValueError('loop bound must be 1..64')
    buffers=relation['buffers']
    if not isinstance(buffers,list) or not 1<=len(buffers)<=4:raise ValueError('one to four memory regions required')
    cp={p['name']:p for p in c['params']};rp={p['name']:p for p in r['params']}
    usedc=set();usedr=set();length_relation={};cptrs=set();rptrs=set()
    for b in buffers:
        if set(b)!={'c_arg','rust_arg','c_length','rust_length','element','mutable','rust_form'}:raise ValueError('invalid memory region fields')
        ca,ra,cl,rl=[b[k] for k in ['c_arg','rust_arg','c_length','rust_length']]
        if ca not in cp or ra not in rp or ca in cptrs or ra in rptrs:raise ValueError('memory mapping must cover distinct parameters')
        cs,rs=c_pointer(cp[ca]),rust_pointer(rp[ra])
        if not cs or not rs or cs['element']!=b['element'] or rs!={'element':b['element'],'form':b['rust_form'],'mutable':b['mutable']} or type(b['mutable'])!=bool:raise ValueError('incompatible memory element/interface relation')
        if cl is not None and cl not in length_names(c,'c'):raise ValueError('invalid C extent argument')
        if rl is not None and (cl is None or rl not in length_names(r,'rust')):raise ValueError('invalid Rust extent argument')
        if rs['form']=='slice' and cl is None:raise ValueError('slice requires explicit C extent')
        if rs['form']=='reference' and cl is not None:raise ValueError('reference contract has exactly one element')
        if rl is not None and rl in length_relation and length_relation[rl]!=cl:raise ValueError('one Rust extent cannot represent independent C extents')
        if rl is not None:length_relation[rl]=cl
        cptrs.add(ca);rptrs.add(ra);usedc.update([ca,cl]);usedr.update([ra,rl])
    cf,rf=copy.deepcopy(c),copy.deepcopy(r)
    cf['params']=[p for p in c['params'] if p['name'] not in usedc];rf['params']=[p for p in r['params'] if p['name'] not in usedr]
    cvoid=c['return_type'].split('(',1)[0].strip()=='void';rvoid=r['return_type']=='()'
    if cvoid!=rvoid:raise ValueError('return kinds differ (void/value)')
    if cvoid:cf['return_type']='uint8_t';cf['return_desugared_type']='unsigned char';rf['return_type']='u8'
    ct,rt,output,permutation=_signature(cf,rf,relation['scalars'],crate_context=crate_context)
    if 'f64' in ct:raise ValueError('floating memory arguments unsupported')
    if len({p['name'] for p in c['params']})!=len(c['params']) or len({p['name'] for p in r['params']})!=len(r['params']):raise ValueError('duplicate parameter identifiers')
    return {'c_scalar':cf['params'],'r_scalar':rf['params'],'c_types':ct,'r_types':rt,'output':output,'permutation':permutation,'void':cvoid}

def lengths(relation):
    names=list(dict.fromkeys(b['c_length'] for b in relation['buffers'] if b['c_length'] is not None))
    count=(relation['max_elements']+1)**len(names)
    if count>256:raise ValueError('extent Cartesian product exceeds 256 obligations')
    for values in itertools.product(range(relation['max_elements']+1),repeat=len(names)):
        assignments=dict(zip(names,values))
        yield [1 if b['c_length'] is None else assignments[b['c_length']] for b in relation['buffers']]

def contract(relation):
    value={'schema_version':2,'inputs':'all initialized integer element bit patterns and scalar values within recorded extents',
           'observations':['return','all_final_region_bytes'],'memory':{'policy':'bounded_disjoint_regions','base_alignment':16,'nonnull':True,'initialized':True,'aliasing':'pairwise disjoint live allocations','regions':relation['buffers'],'max_elements':relation['max_elements']},
           'termination':{'policy':'all inputs terminate within bounded CFG exploration','block_repeat_bound':relation['loop_bound']},'relation':relation}
    value['sha256']=hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest();return value

def adapters(c,r,cpath,rpath,relation,extent,crate_context):
    from .verify import C_CANONICAL,_c_type
    spec=plan(c,r,relation,crate_context);ct=spec['c_types'];output=spec['output']
    cin={p['name']:f'arg{i}' for i,p in enumerate(spec['c_scalar'])};rin={p['name']:f'arg{j}' for p,j in zip(spec['r_scalar'],spec['permutation'])}
    cparams=[];rparams=[];rsetup=[];allocations=[]
    ctext='#include <stdint.h>\n#include <stdbool.h>\n#include '+json.dumps(str(cpath))+'\n'
    for i,(b,n) in enumerate(zip(relation['buffers'],extent)):
        ty=b['element'];cty=C_CANONICAL[ty];name=f'buffer{i}';cin[b['c_arg']]=name
        cparams.append(f'{cty} *{name}');rparams.append(f'{name}: *mut {ty}')
        if b['c_length'] is not None:cin[b['c_length']]=str(n)
        if b['rust_length'] is not None:rin[b['rust_length']]=str(n)
        form=b['rust_form'];mutable=b['mutable']
        if form=='slice':expr=f'core::slice::from_raw_parts{"_mut" if mutable else ""}({name}, {n})'
        elif form=='reference':expr=f'&{"mut " if mutable else ""}*{name}'
        else:expr=name+(' as *const '+ty if not mutable else '')
        rsetup.append(f'let region{i} = unsafe {{ {expr} }};');rin[b['rust_arg']]=f'region{i}'
        allocations.append({'bytes':n*(int(ty[1:])//8),'elements':n,'element':ty,'mutable':mutable})
    nominal_output=c['return_type'].split('(',1)[0].strip()
    ctext+=f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{c["name"]}), {nominal_output} (*)('+', '.join(p['type'] for p in c['params'])+')), "memory signature mismatch");\n'
    for b in relation['buffers']:
        p=next(p for p in c['params'] if p['name']==b['c_arg']);shape=c_pointer(p)
        if not shape['void']:
            base=p['type'].rsplit('*',1)[0].strip();canonical=C_CANONICAL[b['element']]
            ctext+=f'_Static_assert(__builtin_types_compatible_p({base}, {canonical}), "memory element mismatch");\n'
    scalars=spec['c_scalar']+[p for p in c['params'] if p['name'] in {b['c_length'] for b in relation['buffers']}]
    if not spec['void']:scalars+=[{'type':nominal_output,'desugared_type':c.get('return_desugared_type','')}]
    for p in scalars:
        nominal=p['type'];ty=_c_type(nominal,p.get('desugared_type',''))
        if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_ ]*',nominal):raise ValueError('unsupported nominal scalar spelling')
        ctext+=f'_Static_assert(sizeof({nominal}) == sizeof({C_CANONICAL[ty]}), "alias width mismatch");\n'
        if ty=='bool':ctext+=f'_Static_assert(__builtin_types_compatible_p({nominal}, _Bool), "scalar kind mismatch");\n'
        else:
            cmp='<' if ty.startswith('i') else '>'
            ctext+=f'_Static_assert(__builtin_classify_type(({nominal})0)==1 && !__builtin_types_compatible_p({nominal},_Bool) && (({nominal})-1) {cmp} 0, "alias signedness mismatch");\n'
    cparams += [f'{C_CANONICAL[t]} arg{i}' for i,t in enumerate(ct)];rparams += [f'arg{i}: {t}' for i,t in enumerate(ct)]
    cargs=[f'({p["type"]}){cin[p["name"]]}' for p in c['params']]
    call=c['name']+'('+', '.join(cargs)+')'
    ctext+=f'{C_CANONICAL[output]} automatch_entry('+', '.join(cparams)+') {'+(call+';return 0;' if spec['void'] else 'return '+call+';')+'}\n'
    rtext='mod original {\ninclude!('+json.dumps(str(rpath))+');\n#[no_mangle]\npub extern "C" fn automatch_entry('+', '.join(rparams)+f') -> {output} {{\n'+'\n'.join(rsetup)+'\n'
    # Safe functions coerce to unsafe fn; raw-pointer translations are supported.
    rtext+='let target: unsafe fn('+', '.join(p['type'] for p in r['params'])+') -> '+r['return_type']+' = '+r['name']+';\n'
    args=[rin[p['name']]+(' as '+p['type'] if p['type'] in {'usize','isize'} else '') for p in r['params']]
    call='unsafe {target('+', '.join(args)+')}'
    rtext+=call+';0' if spec['void'] else call+(' as '+output if r['return_type'] in {'usize','isize'} else '')
    rtext+='\n}\n}\n'
    return ctext,rtext,{**spec,'allocations':allocations}

def verify(c,r,relation,croot,rroot,out,timeout_s,c_flags=None,crate_config=None):
    from .verify import verify_pair,_write,_tree_hashes
    out=Path(out).resolve();result={'status':'UNKNOWN','backend':'bounded-memory-state-llvm-smt','candidate':{'c':c,'rust':r,'argument_mapping':relation},'coverage_discharged':False}
    if out.exists() and any(out.iterdir()):return {**result,'reason':'nonempty output directory'}
    out.mkdir(parents=True,exist_ok=True);start=time.monotonic();before=None
    try:
        plan(c,r,relation,crate_config is not None or (Path(rroot)/'Cargo.toml').is_file())
        cases=list(lengths(relation));result['observation_contract']=contract(relation)
        result['scope']='Return and complete final-region byte equality; nonnull aligned initialized disjoint allocations; bounded extents; compiled host only'
        result['excludes']=['arbitrary aliasing','unbounded extents','allocation/lifetimes','caller contract satisfaction','repository equivalence','intended translation identity']
        before=[_tree_hashes(Path(p)) for p in [croot,rroot]];records=[];result['extent_obligations_required']=len(cases)
        for i,extent in enumerate(cases):
            remaining=timeout_s-(time.monotonic()-start)
            if remaining<=0:raise ValueError('memory obligation timeout')
            checked=verify_pair(c,r,relation,croot,rroot,out/f'extent-{i:03d}',remaining,c_flags=c_flags,crate_config=crate_config,_memory_obligation={'extents':extent,'relation':relation})
            records.append({'elements':extent,'status':checked['status'],'reason':checked.get('reason'),'artifacts':f'extent-{i:03d}','native_validation':checked.get('native_validation'),'diagnosis':checked.get('diagnosis'),'query_replay':checked.get('query_replay'),'safety':checked.get('solver',{}).get('memory_safety_query')})
            result['extent_results']=records
            if checked['status']=='DIFFERENT':result.update(status='DIFFERENT',counterexample={**checked['counterexample'],'elements':extent});break
        else:
            if all(x['status']=='PROVED_SCOPED' for x in records):
                result.update(status='PROVED_SCOPED',native_validation={'all_agree':True,'extents_validated':len(records),'final_memory_compared':True},query_replay={'matches':True,'scope':'safety/termination and equivalence at every extent'})
            else:result['reason']='memory obligations unresolved: '+'; '.join(sorted({x['reason'] or 'unknown' for x in records if x['status']!='PROVED_SCOPED'}))
    except (ValueError,TypeError,KeyError,OSError) as exc:result['reason']=str(exc)
    finally:
        if before is not None:
            try:unchanged=before==[_tree_hashes(Path(p)) for p in [croot,rroot]]
            except OSError:unchanged=False
            result['source_inputs_unchanged']=unchanged
            if not unchanged:result.update(status='UNKNOWN',reason='source inputs changed during memory verification')
        from .diagnostics import diagnose
        result['diagnosis']=diagnose(result);result['seconds']=round(time.monotonic()-start,3)
        _write(out/'result.json',result)
    return result
