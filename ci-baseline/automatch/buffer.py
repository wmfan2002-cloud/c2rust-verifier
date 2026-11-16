"""Automatically proposed, bounded read-only byte-buffer relations.

A hypothesis binds one C byte/void pointer and explicit length to a Rust byte
slice (and optionally its explicit length). All other inputs remain a checked
scalar bijection. Lengths 0..N are proved separately; no unbounded claim is made.
"""
from pathlib import Path
import copy
import hashlib
import itertools
import json
import re
import time

POINTERS={'const unsigned char *','unsigned char *','const uint8_t *','uint8_t *','const void *','void *'}

def c_shape(fn):
    from .verify import _c_type
    ps=fn.get('params',[])
    pointers=[p for p in ps if ' '.join(p.get('type','').split()) in POINTERS]
    if len(pointers)!=1:return None
    lens=[]
    for p in ps:
        if p is pointers[0]:continue
        try:
            if _c_type(p['type'],p.get('desugared_type','')) in {'u32','u64'}:lens.append(p['name'])
        except ValueError:pass
    return (pointers[0]['name'],lens) if lens else None

def proposals(c,r,bound,limit=6):
    if type(bound)!=int or not 0<bound<=8:return []
    shape=c_shape(c)
    slices=[p for p in r.get('params',[]) if p['type'].replace(' ','')=='&[u8]']
    if not shape or len(slices)!=1:return []
    cb,lens=shape;rb=slices[0]['name'];results=[]
    for cl in lens:
        cp=[p for p in c['params'] if p['name'] not in {cb,cl}]
        # Explicit Rust length remains linked to the same buffer length.
        rlens=[None] if len(c['params'])==len(r['params'])+1 else [p['name'] for p in r['params'] if p['type'] in {'usize','u32','u64'}]
        for rl in rlens:
            rp=[p for p in r['params'] if p['name'] not in {rb,rl}]
            if len(cp)!=len(rp):continue
            for permutation in itertools.islice(itertools.permutations(rp),limit):
                value={'kind':'readonly_byte_buffer','c_buffer':cb,'c_length':cl,'rust_buffer':rb,'rust_length':rl,
                       'scalars':[{'c_arg':a['name'],'rust_arg':b['name']} for a,b in zip(cp,permutation)],'max_length':bound}
                try:plan(c,r,value,True)
                except (ValueError,TypeError,KeyError):continue
                results.append(value)
                if len(results)>=limit:return results
    return results

def plan(c,r,relation,crate_context):
    from .verify import _signature,_c_type
    keys={'kind','c_buffer','c_length','rust_buffer','rust_length','scalars','max_length'}
    if not isinstance(relation,dict) or set(relation)!=keys or relation['kind']!='readonly_byte_buffer':raise ValueError('invalid buffer relation')
    bound=relation['max_length']
    if type(bound)!=int or not 0<bound<=8:raise ValueError('buffer bound must be an integer from 1 to 8')
    cp={p['name']:p for p in c['params']};rp={p['name']:p for p in r['params']}
    if len(cp)!=len(c['params']) or len(rp)!=len(r['params']):raise ValueError('duplicate parameter names')
    cb,cl,rb,rl=[relation[k] for k in ['c_buffer','c_length','rust_buffer','rust_length']]
    if cb==cl or cb not in cp or cl not in cp or rb not in rp or rb==rl:raise ValueError('invalid buffer/length identifiers')
    if ' '.join(cp[cb]['type'].split()) not in POINTERS or rp[rb]['type'].replace(' ','')!='&[u8]':raise ValueError('unsupported buffer interface')
    lt=_c_type(cp[cl]['type'],cp[cl].get('desugared_type',''))
    if lt not in {'u32','u64'}:raise ValueError('unsupported C buffer length type')
    if rl is not None and (rl not in rp or rp[rl]['type'] not in {'usize','u32','u64'}):raise ValueError('unsupported Rust buffer length type')
    cf,rf=copy.deepcopy(c),copy.deepcopy(r)
    cf['params']=[p for p in c['params'] if p['name'] not in {cb,cl}]
    rf['params']=[p for p in r['params'] if p['name'] not in {rb,rl}]
    ct,rt,output,permutation=_signature(cf,rf,relation['scalars'],crate_context=crate_context)
    if 'f64' in ct:raise ValueError('floating buffer arguments unsupported')
    return {'c_scalar':cf['params'],'r_scalar':rf['params'],'c_types':ct,'r_types':rt,'output':output,'permutation':permutation,'length_type':lt}

def contract(relation):
    value={'schema_version':1,'inputs':'all byte values and scalar values at lengths 0..max_length',
           'observations':['return'],'memory':{'policy':'readonly_single_byte_buffer','max_length':relation['max_length'],
           'base_alignment':16,'nonnull':True,'aliasing':'one allocation; no other pointer arguments','safety':'all accepted inputs in both languages'},
           'termination':'acyclic_compiled_body_at_each_fixed_length','relation':relation}
    value['sha256']=hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest()
    return value

def adapters(c,r,cpath,rpath,relation,length,crate_context):
    from .verify import C_CANONICAL,_c_type
    spec=plan(c,r,relation,crate_context);ct=spec['c_types'];output=spec['output']
    cb,cl,rb,rl=[relation[k] for k in ['c_buffer','c_length','rust_buffer','rust_length']]
    cin={p['name']:f'arg{i}' for i,p in enumerate(spec['c_scalar'])}
    cin.update({cb:'buffer',cl:str(length)})
    ctext='#include <stdint.h>\n#include <stdbool.h>\n#include '+json.dumps(str(cpath))+'\n'
    cout=c['return_type'].split('(',1)[0].strip()
    # Full nominal signature includes pointer and length, not just the scalars.
    ctext+=f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{c["name"]}), {cout} (*)('+', '.join(p['type'] for p in c['params'])+')), "buffer signature mismatch");\n'
    for p in spec['c_scalar']+[next(p for p in c['params'] if p['name']==cl),{'type':cout,'desugared_type':c.get('return_desugared_type','')}]:
        nominal=p['type'];ty=_c_type(nominal,p.get('desugared_type',''))
        if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_ ]*',nominal):raise ValueError('unsupported nominal scalar spelling')
        ctext+=f'_Static_assert(sizeof({nominal}) == sizeof({C_CANONICAL[ty]}), "alias width mismatch");\n'
        if ty in {'bool','f64'}:ctext+=f'_Static_assert(__builtin_types_compatible_p({nominal}, {C_CANONICAL[ty]}), "scalar kind mismatch");\n'
        else:
            comparison='<' if ty.startswith('i') else '>'
            ctext+=f'_Static_assert(__builtin_classify_type(({nominal})0)==1 && !__builtin_types_compatible_p({nominal}, _Bool) && (({nominal})-1) {comparison} 0, "alias integer kind/signedness mismatch");\n'
    # Writable source pointers are permitted, but any surviving store is rejected.
    cargs=[f'({p["type"]}){cin[p["name"]]}' for p in c['params']]
    params=['uint8_t *buffer']+[f'{C_CANONICAL[t]} arg{i}' for i,t in enumerate(ct)]
    ctext+=f'{C_CANONICAL[output]} automatch_entry('+', '.join(params)+f') {{return {c["name"]}('+', '.join(cargs)+');}\n'
    rin={p['name']:f'arg{j}' for p,j in zip(spec['r_scalar'],spec['permutation'])}
    rin[rb]='slice'
    if rl is not None:rin[rl]=str(length)
    rparams=['buffer: *const u8']+[f'arg{i}: {t}' for i,t in enumerate(ct)]
    rtext='mod original {\ninclude!('+json.dumps(str(rpath))+');\n#[no_mangle]\npub extern "C" fn automatch_entry('+', '.join(rparams)+f') -> {output} {{\n'
    rtext+='let slice = unsafe {core::slice::from_raw_parts(buffer, '+str(length)+')};\n'
    rtext+='let target: fn('+', '.join(p['type'] for p in r['params'])+') -> '+r['return_type']+' = '+r['name']+';\n'
    for p,t in zip(spec['r_scalar'],spec['r_types']):
        if p['type'] in {'usize','isize'}:rtext+=f'const _: () = assert!(core::mem::size_of::<{p["type"]}>()*8 == {t[1:]});\n'
    args=[rin[p['name']] + (' as '+p['type'] if p['type'] in {'usize','isize'} else '') for p in r['params']]
    cast=' as '+output if r['return_type'] in {'usize','isize'} else ''
    if cast:rtext+=f'const _: () = assert!(core::mem::size_of::<{r["return_type"]}>()*8 == {output[1:]});\n'
    rtext+='target('+', '.join(args)+')'+cast+'\n}\n}\n'
    return ctext,rtext,spec

def verify(c,r,relation,croot,rroot,out,timeout_s,c_flags=None,crate_config=None):
    from .verify import verify_pair,_write,_tree_hashes
    out=Path(out).resolve();result={'status':'UNKNOWN','backend':'bounded-readonly-buffer-llvm-smt','candidate':{'c':c,'rust':r,'argument_mapping':relation},'coverage_discharged':False}
    if out.exists() and any(out.iterdir()):return {**result,'reason':'nonempty output directory'}
    out.mkdir(parents=True,exist_ok=True);start=time.monotonic();before=None
    try:
        plan(c,r,relation,crate_config is not None or (Path(rroot)/'Cargo.toml').is_file())
        result['observation_contract']=contract(relation)
        result['scope']='Return equality and read-only buffer access safety for all byte/scalar values at lengths 0..'+str(relation['max_length'])+'; one aligned nonnull allocation; compiled host only'
        result['excludes']=['unbounded lengths','heap mutation','general aliasing','repository equivalence','intended translation identity']
        before=[_tree_hashes(Path(p)) for p in [croot,rroot]]
        results=[]
        for length in range(relation['max_length']+1):
            remaining=timeout_s-(time.monotonic()-start)
            if remaining<=0:raise ValueError('buffer obligation timeout')
            checked=verify_pair(c,r,relation,croot,rroot,out/f'length-{length}',remaining,c_flags=c_flags,crate_config=crate_config,
                                _buffer_obligation={'length':length,'relation':relation})
            results.append({'length':length,'status':checked['status'],'reason':checked.get('reason'),'artifacts':f'length-{length}',
                            'native_validation':checked.get('native_validation'),'diagnosis':checked.get('diagnosis'),'query_replay':checked.get('query_replay'),'memory_safety':checked.get('solver',{}).get('memory_safety_query')})
            result['length_results']=results
            if checked['status']=='DIFFERENT':
                result.update(status='DIFFERENT',counterexample={**checked['counterexample'],'buffer_length':length});break
        else:
            if all(x['status']=='PROVED_SCOPED' for x in results):
                result['status']='PROVED_SCOPED'
                result['native_validation']={'all_agree':True,'lengths_validated':len(results),'buffer_unchanged':True}
                result['query_replay']={'matches':True,'scope':'safety and equivalence queries at each fixed length'}
            else:result['reason']='buffer obligations unresolved: '+'; '.join(sorted(set(x['reason'] or 'unknown' for x in results if x['status']!='PROVED_SCOPED')))
    except (ValueError,TypeError,KeyError,OSError) as exc:result['reason']=str(exc)
    finally:
        if before is not None:
            try:unchanged=before==[_tree_hashes(Path(p)) for p in [croot,rroot]]
            except OSError:unchanged=False
            result['source_inputs_unchanged']=unchanged
            if not unchanged:result.update(status='UNKNOWN',reason='source inputs changed during buffer verification')
        from .diagnostics import diagnose
        result['diagnosis']=diagnose(result);result['seconds']=round(time.monotonic()-start,3)
        _write(out/'result.json',result)
    return result
