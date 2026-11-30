"""Source-validated relations for multiple nested records and receiver state.

Logical fields are constructed independently; no shared C/Rust layout is assumed.
Every leaf and scalar input is arbitrary. All final leaves and the return value
are observed. Source pointers are nonnull, initialized, and mutually disjoint.
"""
import copy
import hashlib
import itertools
import json
from pathlib import Path
import re
import time
from .state_shapes import c_record,rust_record,construct

_CACHE={}
_SHAPE_ERRORS={}

def c_pointer(p,fn=None):
    t=' '.join(p.get('type','').split())
    m=re.fullmatch(r'(?:const )?((?:struct )?[A-Za-z_]\w*)\s*\*',t)
    if not m:return None
    if m[1]!='void':return m[1]
    if fn is None:return None
    from .extract import _mask_trivia
    body=_mask_trivia(fn.get('body',''))
    casts=set(re.findall(r'\(\s*(?:const\s+)?((?:struct\s+)?[A-Za-z_]\w*)\s*\*\s*\)\s*'+re.escape(p['name'])+r'\b',body))
    return next(iter(casts)) if len(casts)==1 and 'void' not in casts else None

def rust_ref(p, advanced_memory=False):
    ty=' '.join(p.get('type','').split())
    m=re.fullmatch(r'&\s*(?:\x27[A-Za-z_]\w*\s+)?(mut\s+)?((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)',ty)
    if m:return (m[2],bool(m[1]),False)
    if advanced_memory:
        bm=re.fullmatch(r'(?:(?:alloc|std)::boxed::)?Box<\s*((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>',ty)
        if bm:return (bm[1],True,True)
    return None

def expanded(r):
    r=copy.deepcopy(r)
    if r.get('receiver'):
        if r.get('scope_kinds')!=['impl'] or not re.fullmatch(r'[A-Za-z_]\w*::[A-Za-z_]\w*',r.get('qualified_name','')):raise ValueError('only nongeneric inherent record receivers supported')
        receiver=r['receiver']['type']
        if receiver not in {'&self','&mut self'}:raise ValueError('owning/typed receiver unsupported')
        ty=r['qualified_name'].split('::')[0]
        r['params']=[{'name':'self','type':receiver.replace('self',ty),'desugared_type':''}]+r['params']
    return r

def c_shape(c):return 1<=sum(bool(c_pointer(p,c)) for p in c['params'])<=3

def _shape(language,fn,root,ty,flags,cache,allow_tags=False,advanced_memory=False,allow_nested_heap=False):
    # A proposal cache can only change scheduling. Verification bypasses it.
    key=(language,str(root),fn.get('source_sha256'),fn.get('file'),ty,tuple(fn.get('compile_flags',[])),tuple(flags),allow_tags,advanced_memory,allow_nested_heap)
    if cache and key in _CACHE:return copy.deepcopy(_CACHE[key])
    if cache and key in _SHAPE_ERRORS:raise ValueError(_SHAPE_ERRORS[key])
    try:value=c_record(fn,root,ty,flags,allow_pointer_tags=allow_tags,allow_nested_heap=allow_nested_heap) if language=='c' else rust_record(root,ty,allow_option_tags=allow_tags,advanced_memory=advanced_memory,allow_nested_heap=allow_nested_heap)
    except ValueError as exc:
        # Proposal-only negative cache. Source validation below bypasses both
        # caches, so a cached shape never authorizes a proof or a source edit.
        if cache:
            if len(_SHAPE_ERRORS)>256:_SHAPE_ERRORS.clear()
            _SHAPE_ERRORS[key]=str(exc)
        raise
    if cache:
        if len(_CACHE)>256:_CACHE.clear()
        _CACHE[key]=value
    return value

def field_maps(cf,rf,limit):
    from .correspondence import tokens,overlap
    if len(cf)!=len(rf):return []
    beam=[(0,())]
    for i,a in enumerate(cf):
        next_=[]
        for score,perm in beam:
            for j,b in enumerate(rf):
                if j in perm or a['type']!=b['type']:continue
                an,bn=a['name'],b['name']
                hint=(4 if an==bn else 0)+2*overlap(tokens(an),tokens(bn))+(1 if i==j else 0)
                if b.get('vec_role')=='cap' and re.search(r'cap',an,re.I):hint+=5
                if b.get('vec_role')=='len' and re.search(r'len|size|count',an,re.I):hint+=5
                if b.get('vec_role')=='ptr' and re.search(r'data|ptr|buf|items|elems',an,re.I):hint+=5
                next_.append((score+hint,perm+(j,)))
        beam=sorted(next_,key=lambda v:(-v[0],v[1]))[:max(16,limit*4)]
    extra_keys=('option_inner','option_kind','vec_role','vec_inner','vec_canonical','via_box','box_root')
    return [[{'c_field':a['name'],'rust_field':rf[j]['name'],'type':a['type'],**{k:rf[j][k] for k in extra_keys if k in rf[j]},**({'c_via_box':True,'c_box_root':a['box_root']} if a.get('via_box') else {})} for a,j in zip(cf,perm)] for _,perm in beam[:limit]]

def proposals(c,r,croot,rroot,limit=6,loop_bound=16,c_flags=(),_cache=True,diagnostics=None,advanced_memory=True):
    from .verify import _c_type,_scalar_type
    from .correspondence import argument_maps
    try:
        rr=expanded(r)
        cps=[p for p in c['params'] if c_pointer(p,c)];rps=[p for p in rr['params'] if rust_ref(p,advanced_memory=advanced_memory)]
        if not 1<=len(cps)<=3 or len(cps)!=len(rps):
            if diagnostics is not None:diagnostics.append({'stage':'record_signature','reason':f'record reference count mismatch or unsupported: C={len(cps)}, Rust={len(rps)}'})
            return []
        cs=[p for p in c['params'] if p not in cps];rs=[p for p in rr['params'] if p not in rps]
        if len(cs)!=len(rs):
            if diagnostics is not None:diagnostics.append({'stage':'record_signature','reason':f'residual scalar arity mismatch: C={len(cs)}, Rust={len(rs)}'})
            return []
        cv=c['return_type'].split('(',1)[0].strip();rv=r['return_type']
        ck='void' if cv=='void' else _c_type(cv,c.get('return_desugared_type',''))
        rk='void' if rv=='()' else 'ordering' if rv in {'Ordering','std::cmp::Ordering','core::cmp::Ordering'} else _scalar_type(rv,'Rust')
        if (ck=='void')!=(rk=='void') or ck=='f64' or rk=='f64':return []
        answers=[]
        scalar_c={**c,'params':cs,'receiver':None};scalar_r={**r,'params':rs,'receiver':None}
        orders=argument_maps(scalar_c,scalar_r,limit) if cs else [[]]
        state_options=[];first_error=None
        for allow_tags in (False,True):
            if state_options:break
            try:
                for rp_order in itertools.permutations(rps):
                    choices=[]
                    for cp,rp in zip(cps,rp_order):
                        rty_name,rmut,rowned=rust_ref(rp,advanced_memory=advanced_memory)
                        try:
                            rd=_shape('rust',r,rroot,rty_name,c_flags,_cache,allow_tags,advanced_memory=advanced_memory,allow_nested_heap=advanced_memory)
                        except (ValueError,KeyError,TypeError,OSError):
                            _shape('c',c,croot,c_pointer(cp,c),c_flags,_cache,allow_tags,advanced_memory=advanced_memory,allow_nested_heap=False)
                            raise
                        has_nested=any(f.get('via_box') for f in rd['fields'])
                        cd=_shape('c',c,croot,c_pointer(cp,c),c_flags,_cache,allow_tags,advanced_memory=advanced_memory,allow_nested_heap=has_nested)
                        fm=field_maps(cd['fields'],rd['fields'],min(limit,4))
                        if not fm:break
                        choices.append([{'c_arg':cp['name'],'rust_arg':rp['name'],'c_record':cd,'rust_record':rd,'fields':f,'rust_mutable':rmut,**({'rust_owned_box':True} if rowned else {})} for f in fm])
                    else:
                        # Keep alternative field bijections, but try each argument order's
                        # best field mapping before spending budget on field alternatives.
                        for indices in itertools.product(*(range(len(x)) for x in choices)):
                            state_options.append((sum(indices),[x[j] for x,j in zip(choices,indices)]))
            except (ValueError,KeyError,TypeError,OSError) as exc:
                if first_error is None:first_error=exc
        if not state_options and first_error is not None:raise first_error
        for _,state in sorted(state_options,key=lambda x:x[0]):
            for scalars in orders:
                cidx={p['name']:p for p in cs};ridx={p['name']:p for p in rs}
                if any(_c_type(cidx[x['c_arg']]['type'],cidx[x['c_arg']].get('desugared_type',''))!=_scalar_type(ridx[x['rust_arg']]['type'],'Rust') for x in scalars):continue
                rel={'kind':'logical_state','records':list(state),'scalars':scalars,'return':{'c':ck,'rust':rk},'loop_bound':loop_bound}
                if rel not in answers:answers.append(rel)
                if len(answers)>=limit:return answers
        return answers
    except (ValueError,KeyError,TypeError,OSError) as exc:
        if diagnostics is not None:diagnostics.append({'stage':'record_shape_or_type','reason':str(exc),'exception':type(exc).__name__})
        return []

def contract(rel):
    obj={'schema_version':5,'kind':'logical_record_state','relation':rel,
         'inputs':'all bit patterns of every integer/f64 field and scalar; canonical Boolean values; no range narrowing',
         'memory':{'policy':'1..3 distinct live nonnull initialized records','aliasing':'source objects are disjoint; overlapping aliases excluded','layout':'independent typed field construction','padding':'uninitialized and unobserved; any read must pass initializedness checks','caller_satisfaction':'separate obligation'},
         'return_relation':'Integer/Boolean exact values; std::cmp::Ordering mapped explicitly to -1,0,+1 when selected',
         'observations':['exact integer/Boolean return value','all final logical field bits for every record'],
         'floating_point':'IEEE binary64 inputs including NaN, infinity and signed zero; no floating exception/status observation; arithmetic or NaN-payload transformations unsupported',
         'termination':{'policy':'all declared inputs return within bounded CFG exploration','block_repeat_bound':rel['loop_bound']},
         'repository_equivalence':'UNKNOWN'}
    if any(f.get('type')=='ptr_option' for rec in rel.get('records',[]) for f in rec.get('fields',[])):
        obj['nullable_pointer_fields']='C pointer presence (NULL vs nonnull sentinel 0x1000) paired with Rust Option<Scalar>/Option<Box<T>>/Option<Box<dyn Any>>; any dereference of sentinel 0x1000 fails SMT memory safety'
    if any(f.get('vec_role') for rec in rel.get('records',[]) for f in rec.get('fields',[])):
        obj['bounded_vec_fields']='C (ptr, capacity, size) paired with Rust Vec<T> over bounded capacity 0..=3 with symbolic elements; all final header fields and live elements observed'
    obj['sha256']=hashlib.sha256(json.dumps(obj,sort_keys=True).encode()).hexdigest();return obj

def width(ty):return 1 if ty in {'bool','ptr_option'} else int(ty[1:])//8

def _vec_groups(fields):
    groups={}
    for f in fields:
        if f.get('vec_role'):
            base=f['rust_field'].split('@',1)[0]
            groups.setdefault(base,{})[f['vec_role']]=f
    return groups

def plan(c,r,rel,crate_context=True):
    if not isinstance(rel,dict) or set(rel)!={'kind','records','scalars','return','loop_bound'} or rel['kind']!='logical_state':raise ValueError('invalid state contract')
    if type(rel['loop_bound'])!=int or not 1<=rel['loop_bound']<=64:raise ValueError('invalid state loop bound')
    from .verify import _c_type,_scalar_type
    cn={x['c_arg'] for x in rel['records']};rn={x['rust_arg'] for x in rel['records']}
    cp=[p for p in c['params'] if p['name'] not in cn];rp=[p for p in expanded(r)['params'] if p['name'] not in rn]
    ct=[_c_type(p['type'],p.get('desugared_type','')) for p in cp];rt=[_scalar_type(p['type'],'Rust') for p in rp]
    cnames=[p['name'] for p in cp];maps={x['rust_arg']:x['c_arg'] for x in rel['scalars']}
    perm=[cnames.index(maps[p['name']]) for p in rp]
    base_bytes=sum(width(f['type']) for rec in rel['records'] for f in rec['fields'])
    vec_elem_bytes=0
    for rec in rel['records']:
        for grp in _vec_groups(rec['fields']).values():
            if set(grp)!={'ptr','cap','len'}:raise ValueError('incomplete Vec header field relation')
            vec_elem_bytes+=3*width(grp['ptr']['vec_canonical'])
    return {'c_scalar':cp,'r_scalar':rp,'c_types':ct,'r_types':rt,'output':'u64','permutation':perm,
            'logical_bytes':base_bytes+vec_elem_bytes}

def adapters(c,r,cpath,rpath,rel,crate_context):
    from .verify import C_CANONICAL
    from .external_crate import NAME
    spec=plan(c,r,rel);size=spec['logical_bytes'];ct=spec['c_types']
    ca={p['name']:'arg'+str(i) for i,p in enumerate(spec['c_scalar'])}
    ra={p['name']:'arg'+str(j)+(' as '+p['type'] if p['type'] in {'usize','isize'} else '') for p,j in zip(spec['r_scalar'],spec['permutation'])}
    signature=', '.join(p['type'] for p in c['params']) or 'void';nom=c['return_type'].split('(',1)[0].strip()
    pre='#include <stdint.h>\n#include <stddef.h>\n#include <stdlib.h>\n#include '+json.dumps(str(cpath))+'\n'
    pre+=f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{c["name"]}), {nom} (*)({signature})),"state signature mismatch");\n'
    cinit=[];cfinal=[];cfree=[];rinit=[];rfinal=[];rforget=[];offset=0
    vec_idx=0
    any_owned_box=any(rec.get('rust_owned_box') for rec in rel['records'])
    for i,rec in enumerate(rel['records']):
        name='record'+str(i);ctype=rec['c_record']['type']
        is_owned_box=bool(rec.get('rust_owned_box'))
        c_box_roots=list(dict.fromkeys(f['c_box_root'] for f in rec['fields'] if f.get('c_via_box')))
        if is_owned_box:
            ca[rec['c_arg']]=name+'_ptr'
            ra[rec['rust_arg']]='Box::new('+name+')'
            cinit.append(f'{ctype} *{name}_ptr=({ctype}*)malloc(sizeof({ctype})); if (!{name}_ptr) return 0;')
            for br in c_box_roots:
                cinit.append(f'{name}_ptr->{br}=malloc(sizeof(*({name}_ptr->{br}))); if (!{name}_ptr->{br}) return 0;')
        else:
            ca[rec['c_arg']]='&'+name;ra[rec['rust_arg']]=('&mut ' if rec['rust_mutable'] else '&')+name
            cinit.append(ctype+' '+name+';')
            for br in c_box_roots:
                cinit.append(f'{name}.{br}=malloc(sizeof(*({name}.{br}))); if (!{name}.{br}) return 0;')
                cfree.append(f'free({name}.{br});')
        values={}
        need_forget=False
        field_offsets={}
        for f in rec['fields']:
            field_offsets[f['rust_field']]=offset
            offset+=width(f['type'])
        vgroups=_vec_groups(rec['fields'])
        handled_vec_fields=set()
        for vbase,grp in vgroups.items():
            fp,fc,fl=grp['ptr'],grp['cap'],grp['len']
            handled_vec_fields.update([fp['rust_field'],fc['rust_field'],fl['rust_field']])
            op,oc,ol=field_offsets[fp['rust_field']],field_offsets[fc['rust_field']],field_offsets[fl['rust_field']]
            vcanon=fp['vec_canonical'];vinner=fp['vec_inner'];ew=width(vcanon)
            ebase=offset;offset+=3*ew
            cty_elem=C_CANONICAL[vcanon]
            cf_ptr,cf_cap,cf_len=fp['c_field'],fc['c_field'],fl['c_field']
            nom_ptr=f'__typeof__((({ctype}*)0)->{cf_ptr})'
            pre+=f'_Static_assert(__builtin_classify_type(({nom_ptr})0)==5,"state vec ptr mismatch");\n'
            pre+=f'_Static_assert(sizeof(*(({nom_ptr})0))=={ew},"state vec elem size mismatch");\n'
            vname=f'__vec_{vec_idx}';bname=f'__vbuf_{vec_idx}';cname=f'__vcap_{vec_idx}';lname=f'__vlen_{vec_idx}';vec_idx+=1
            cinit.append(f'uint64_t {cname}=(uint64_t)(logical[{oc}]&3u);')
            cinit.append(f'uint64_t {lname}=(uint64_t)(logical[{ol}]&3u); if ({lname}>{cname}) {lname}={cname};')
            cinit.append(f'{cty_elem} {bname}[3];')
            for k in range(3):
                cinit.append(f'__builtin_memcpy(&{bname}[{k}],logical+{ebase+k*ew},{ew});')
            cinit.append(f'{name}.{cf_ptr}=({cname}>0)?(({nom_ptr}){bname}):(({nom_ptr})0);')
            cinit.append(f'{name}.{cf_cap}={cname};')
            cinit.append(f'{name}.{cf_len}={lname};')
            cfinal.append(f'logical[{op}]=({name}.{cf_ptr}!=({nom_ptr})0)?1:0;')
            cfinal.append(f'__builtin_memcpy(logical+{oc},&{name}.{cf_cap},8);')
            cfinal.append(f'__builtin_memcpy(logical+{ol},&{name}.{cf_len},8);')
            for k in range(3):
                cfinal.append(f'if ({k}<{name}.{cf_len} && {name}.{cf_ptr}!=({nom_ptr})0) {{ __builtin_memcpy(logical+{ebase+k*ew},&{name}.{cf_ptr}[{k}],{ew}); }} else {{ __builtin_memset(logical+{ebase+k*ew},0,{ew}); }}')
            rinit.append(f'let {cname}: usize = (bytes[{oc}] & 3) as usize;')
            rinit.append(f'let mut {lname}: usize = (bytes[{ol}] & 3) as usize; if {lname} > {cname} {{ {lname} = {cname}; }}')
            elems_expr=[f'{vcanon}::from_le_bytes(bytes[{ebase+k*ew}..{ebase+(k+1)*ew}].try_into().unwrap()) as {vinner}' for k in range(3)]
            rinit.append(
                f'let mut {vname}: Vec<{vinner}> = match {cname} {{ '
                f'0 => Vec::new(), '
                f'1 => {{ let mut v = vec![{elems_expr[0]}]; v.truncate({lname}); v }}, '
                f'2 => {{ let mut v = vec![{elems_expr[0]}, {elems_expr[1]}]; v.truncate({lname}); v }}, '
                f'_ => {{ let mut v = vec![{elems_expr[0]}, {elems_expr[1]}, {elems_expr[2]}]; v.truncate({lname}); v }} }};'
            )
            values[vbase]=vname
            racc=name+'.'+vbase
            rfinal.append(f'bytes[{op}]=if {racc}.capacity()>0 {{1}} else {{0}};')
            rfinal.append(f'bytes[{oc}..{oc+8}].copy_from_slice(&({racc}.capacity() as u64).to_le_bytes());')
            rfinal.append(f'bytes[{ol}..{ol+8}].copy_from_slice(&({racc}.len() as u64).to_le_bytes());')
            for k in range(3):
                rfinal.append(f'if {k} < {racc}.len() {{ bytes[{ebase+k*ew}..{ebase+(k+1)*ew}].copy_from_slice(&({racc}[{k}] as {vcanon}).to_le_bytes()); }} else {{ bytes[{ebase+k*ew}..{ebase+(k+1)*ew}].fill(0); }}')
        for f in rec['fields']:
            if f['rust_field'] in handled_vec_fields:continue
            ty,cf,rf=f['type'],f['c_field'],f['rust_field'];w=width(ty);foff=field_offsets[rf]
            if f.get('c_via_box'):
                br=f['c_box_root'];sub=cf[len(br)+1:]
                access=(f'{name}_ptr->{br}->{sub}' if is_owned_box else f'{name}.{br}->{sub}')
                nominal=f'__typeof__((({ctype}*)0)->{br}->{sub})'
            else:
                access=(f'{name}_ptr->{cf}' if is_owned_box else name+('.'+cf if cf else ''))
                nominal=f'__typeof__((({ctype}*)0)->{cf})' if cf else f'__typeof__(*({ctype}*)0)'
            raccess=name+('.'+rf if rf else '')
            if ty=='ptr_option':check=f'__builtin_classify_type(({nominal})0)==5'
            elif ty in {'f64','bool'}:check=f'__builtin_types_compatible_p({nominal},{C_CANONICAL[ty]})'
            else:check=f'sizeof({nominal})=={w} && __builtin_classify_type(({nominal})0)==1 && !__builtin_types_compatible_p({nominal},_Bool) && (({nominal})-1 {"<" if ty[0]=="i" else ">"} 0)'
            pre+=f'_Static_assert({check},"state field type mismatch");\n'
            if ty=='ptr_option':
                okind=f.get('option_kind')
                cinit.append(f'{access}=(logical[{foff}]&1)?(({nominal})((uintptr_t)0x1000)):(({nominal})0);')
                if not is_owned_box:
                    cfinal.append(f'logical[{foff}]=({access}!=({nominal})0)?((logical[{foff}]&0xfe)|1):0;')
                if okind=='box_dyn_any':
                    need_forget=True
                    values[rf]=f'if (bytes[{foff}]&1)!=0 {{core::option::Option::Some(unsafe{{Box::from_raw(0x1000 as *mut u8) as Box<dyn core::any::Any>}})}} else {{core::option::Option::None}}'
                elif okind=='box_struct':
                    need_forget=True
                    inner=f['option_inner']
                    values[rf]=f'if (bytes[{foff}]&1)!=0 {{core::option::Option::Some(unsafe{{Box::from_raw(0x1000 as *mut {inner})}})}} else {{core::option::Option::None}}'
                else:
                    inner=f.get('option_inner','usize')
                    values[rf]=f'if (bytes[{foff}]&1)!=0 {{core::option::Option::Some(((bytes[{foff}]>>1) as {inner}))}} else {{core::option::Option::None}}'
                if not is_owned_box:
                    rfinal.append(f'bytes[{foff}]=if {raccess}.is_some() {{(bytes[{foff}]&0xfe)|1}} else {{0}};')
            elif ty=='bool':
                cinit.append(f'{access}=(logical[{foff}]&1)!=0;')
                if not is_owned_box:cfinal.append(f'logical[{foff}]={access}?1:0;')
                values[rf]=f'(bytes[{foff}]&1)!=0'
                if not is_owned_box:rfinal.append(f'bytes[{foff}]=if {raccess} {{1}} else {{0}};')
            else:
                cinit.append(f'__builtin_memcpy(&{access},logical+{foff},{w});')
                if not is_owned_box:cfinal.append(f'__builtin_memcpy(logical+{foff},&{access},{w});')
                conv='u64' if ty=='f64' else ty
                bits=f'{conv}::from_le_bytes(bytes[{foff}..{foff+w}].try_into().unwrap())'
                values[rf]='f64::from_bits('+bits+')' if ty=='f64' else bits
                expr=f'{raccess}.to_bits()' if ty=='f64' else f'{raccess}'
                if not is_owned_box:rfinal.append(f'bytes[{foff}..{foff+w}].copy_from_slice(&({expr}).to_le_bytes());')
        rinit.append('let mut '+name+'='+construct(rec['rust_record']['tree'],values)+';')
        if need_forget and not is_owned_box:
            rforget.append(f'core::mem::forget({name});')
    for p,ty in zip(spec['c_scalar'],ct):
        nom=p['type']
        if ty in {'bool','f64'}:
            pre+=f'_Static_assert(__builtin_types_compatible_p({nom},{C_CANONICAL[ty]}),"state scalar mismatch");\n'
        else:
            cmp='<' if ty.startswith('i') else '>'
            pre+=f'_Static_assert(sizeof({nom})==sizeof({C_CANONICAL[ty]}) && __builtin_classify_type(({nom})0)==1 && !__builtin_types_compatible_p({nom},_Bool) && ((({nom})-1){cmp}0),"state scalar mismatch");\n'
    cps=['uint8_t *logical']+[C_CANONICAL[t]+' arg'+str(i) for i,t in enumerate(ct)]
    ccall=c['name']+'('+','.join(ca[p['name']] for p in c['params'])+')'
    statement=ccall+'; uint64_t answer=0;' if rel['return']['c']=='void' else 'uint64_t answer=(uint64_t)('+ccall+');'
    ctext=pre+'uint64_t automatch_entry('+','.join(cps)+'){\n'+'\n'.join(cinit)+'\n'+statement+'\n'+'\n'.join(cfinal)+'\n'+'\n'.join(cfree)+'\nreturn answer;\n}\n'
    target=r['qualified_name'] if r.get('scope_kinds')==['impl'] else r['name']
    args=','.join(ra[p['name']] for p in expanded(r)['params'])
    rcall=target+'('+args+')';rstatement=rcall+'; let answer=0u64;' if rel['return']['rust']=='void' else ('let answer=match '+rcall+' {core::cmp::Ordering::Less=>u64::MAX,core::cmp::Ordering::Equal=>0,core::cmp::Ordering::Greater=>1};' if rel['return']['rust']=='ordering' else 'let answer=('+rcall+') as u64;')
    scalar_params=[f'arg{i}: {t}' for i,t in enumerate(ct)];scalar_names=[f'arg{i}' for i in range(len(ct))]
    safe='pub fn '+NAME+'('+','.join([f'mut bytes:[u8;{size}]']+scalar_params)+f')->(u64,[u8;{size}]){{\n'+'\n'.join(rinit)+'\n'+rstatement+'\n'+'\n'.join(rfinal)+'\n'+'\n'.join(rforget)+'\n(answer,bytes)\n}\n'
    outer='#[no_mangle]\npub extern "C" fn automatch_entry('+','.join(['logical:*mut u8']+scalar_params)+')->u64 {\n'
    outer+=f'let bytes=unsafe{{core::ptr::read_unaligned(logical.cast::<[u8;{size}]>())}};\n'
    outer+='let (answer,bytes)=subject::'+NAME+'('+','.join(['bytes']+scalar_names)+');\n'
    outer+=f'unsafe{{core::ptr::write_unaligned(logical.cast::<[u8;{size}]>(),bytes)}}; answer\n}}\n'
    standalone='mod subject{\ninclude!('+json.dumps(str(rpath))+');\n'+safe+'}\n'+outer
    spec['allocations']=[{'bytes':size,'elements':size,'element':'u8','mutable':True}]
    spec['external']={'safe_bridge':safe,'outer_bridge':outer}
    if any_owned_box:
        spec['check_no_heap_leak']=True
    return ctext,standalone,spec

def verify(c,r,rel,croot,rroot,out,timeout_s=60,c_flags=None,crate_config=None):
    from .finite_contracts import validate_sources
    from .verify import verify_pair,_write,_hash,_tree_hashes
    out=Path(out).resolve();start=time.monotonic()
    if out.exists() and any(out.iterdir()):return {'status':'UNKNOWN','reason':'nonempty output directory'}
    try:
        before=[_tree_hashes(Path(p)) for p in [croot,rroot]]
        validate_sources(c,r,croot,rroot,c_flags)
        has_adv=any(rec.get('rust_owned_box') or any(f.get('option_kind') or f.get('vec_role') or f.get('via_box') for f in rec.get('fields',[])) for rec in rel.get('records',[]))
        candidates=proposals(c,r,croot,rroot,limit=96,loop_bound=rel.get('loop_bound',16),c_flags=c_flags or [],_cache=False,advanced_memory=has_adv)
        if rel not in candidates:raise ValueError('state relation is not source validated or complete')
        if r.get('receiver'):
            from .record_returns import associated_scope
            associated_scope((Path(rroot)/r['file']).read_text(),{**r,'receiver':None,'is_method':False})
        result=verify_pair(c,r,rel,croot,rroot,out,max(0,timeout_s-(time.monotonic()-start)),c_flags=c_flags,crate_config=crate_config,_state_obligation=True)
        if before!=[_tree_hashes(Path(p)) for p in [croot,rroot]]:result.update(status='UNKNOWN',reason='state source inputs changed')
        result['source_inputs_unchanged']=before==[_tree_hashes(Path(p)) for p in [croot,rroot]]
        if result.get('counterexample',{}).get('confirmed'):
            import struct,math
            witness=result['counterexample'];raw=witness.get('initial_region_bytes',[[]])[0];offset=0;decoded=[]
            for record in rel['records']:
                for field in record['fields']:
                    ty=field['type'];w=width(ty);b=bytes(raw[offset:offset+w]);offset+=w
                    value=struct.unpack('<d',b)[0] if ty=='f64' else int.from_bytes(b,'little',signed=ty.startswith('i'))
                    decoded.append({'c_argument':record['c_arg'],'rust_argument':record['rust_arg'],**field,'bits_le':b.hex(),
                        'value':repr(value) if ty=='f64' else bool(value&1) if ty=='bool' else value,
                        'is_nan':ty=='f64' and math.isnan(value)})
            witness['logical_input_fields']=decoded
            witness['diagnosis_hint']='NaN-sensitive comparison; confirm intended state/argument relation' if any(x['is_nan'] for x in decoded) else 'Review field/argument correspondence and original contract before classifying a defect'
        _write(out/'result.json',result)
        _write(out/'artifact-sha256.json',{str(p.relative_to(out)):_hash(p) for p in out.rglob('*') if p.is_file() and p.name!='artifact-sha256.json'})
        return result
    except (ValueError,TypeError,KeyError,OSError) as exc:
        out.mkdir(parents=True,exist_ok=True);result={'status':'UNKNOWN','reason':str(exc),'coverage_discharged':False};_write(out/'result.json',result);return result
