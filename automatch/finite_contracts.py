"""Explicit value relations for enums, byte/Unicode inputs and Result/Option.

Input-domain restrictions are part of the contract, never inferred equivalence.
Error/None outcomes retain a distinct observation tag. No enum transmute or
unchecked unwrap is generated. Source algorithms are compiled without rewriting.
"""
import copy
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
from functools import lru_cache

IDENT=re.compile(r'[A-Za-z_]\w*\Z')
TYPES={s+str(n) for s in ['u','i'] for n in [8,16,32,64]}|{'bool'}


def c_enums(ast):
    from .extract import _walk
    nodes=list(_walk(ast));records={}
    for node in nodes:
        if node.get('kind')!='EnumDecl':continue
        fields=[];value=-1
        for child in node.get('inner',[]):
            if child.get('kind')!='EnumConstantDecl':continue
            constants=[n.get('value') for n in _walk(child.get('inner',[])) if n.get('kind')=='ConstantExpr' and 'value' in n]
            value=int(constants[0],0) if constants else value+1
            fields.append({'name':child['name'],'value':value})
        if fields and len(fields)<=64 and len({f['value'] for f in fields})==len(fields):records[node['id']]={'name':node.get('name'),'variants':fields}
    out={}
    for value in records.values():
        if value['name']:out['enum '+value['name']]=value['variants']
    for n in nodes:
        if n.get('kind')!='TypedefDecl':continue
        qt=n.get('type',{}).get('qualType','')
        if '*' in qt or '[' in qt or '(' in qt:continue
        ids={v.get('decl',{}).get('id') or v.get('ownedTagDecl',{}).get('id') for v in _walk(n)}
        found=[records[i]['variants'] for i in ids if i in records]
        if len(found)==1:out[n['name']]=found[0]
    return out


def rust_enums(root):
    from .extract import _mask_trivia, _match_brace, split_top_level, _excluded_file
    found={}
    for file in sorted(Path(root).rglob('*.rs')):
        if _excluded_file(file,Path(root)):continue
        text=file.read_text();masked=_mask_trivia(text)
        for m in re.finditer(r'\benum\s+([A-Za-z_]\w*)\s*\{',masked):
            close=_match_brace(text,m.end()-1);variants=[];value=-1
            # Only fieldless variants. A shift is a discriminant expression,
            # never a generic type argument. No eval or cfg-dependent variants.
            parts=masked[m.end():close].strip().removesuffix(',').split(',')
            for part in parts:
                f=re.fullmatch(r'\s*(?:#\s*\[\s*default\s*\]\s*)?([A-Za-z_]\w*)(?:\s*=\s*(-?(?:0x[0-9A-Fa-f]+|\d+))(?:\s*<<\s*(\d+))?)?\s*',part)
                if not f or (f[3] and int(f[3])>=64):break
                value=(int(f[2],0)<<int(f[3] or 0)) if f[2] else value+1
                variants.append({'name':f[1],'value':value})
            else:
                if variants and len(variants)<=64:found.setdefault(m[1],[]).append(variants)
    return {name:values[0] for name,values in found.items() if len(values)==1}


def _nominal(ty):return ' '.join(re.sub(r'\b(?:const|volatile)\b','',ty).split())

def _range(ty):
    if ty=='bool':return 0,1
    n=int(ty[1:]);return (0,(1<<n)-1) if ty[0]=='u' else (-(1<<(n-1)),(1<<(n-1))-1)


def _success_limit(fn,param):
    from .extract import _mask_trivia
    body=_mask_trivia(fn['body'])
    m=re.search(r'if\s+'+re.escape(param)+r'\s*(>|>=)\s*(\d+)\s*\{\s*return\s+Err\s*\(',body)
    if m:return int(m[2])-(m[1]=='>=')
    m=re.search(r'\bmatch\s+'+re.escape(param)+r'\s*\{(.*?)_\s*=>\s*Err\s*\(',body,re.S)
    if m:
        values=[int(x) for x in re.findall(r'\b(\d+)\s*=>\s*Ok\s*\(',m[1])]
        if values and sorted(values)==list(range(max(values)+1)):return max(values)
    return None


def proposals(c,r,croot,rroot,limit=6,loop_bound=16):
    from .verify import _c_type,_scalar_type
    if len(c['params'])!=len(r['params']) or r.get('receiver') or r.get('scope_kinds'):return []
    if type(loop_bound) is not int or not 1<=loop_bound<=64: return []
    ce=c.get('enum_types',{});re_=rust_enums(rroot)
    ret=r['return_type'];wrapper=None
    m=re.fullmatch(r'(?:[\w:]+::)?(Result|Option)<(.+)>',ret)
    if m:
        from .extract import split_top_level
        wrapper=m[1];payload=split_top_level(m[2])[0]
    else:payload=ret
    cn=_nominal(c['return_type'].split('(',1)[0]);ischar=cn=='char'
    try:ck=_c_type(cn,c.get('return_desugared_type',''))
    except ValueError:ck='enum' if cn in ce else 'char' if ischar else 'void' if cn=='void' else None
    try:rk=_scalar_type(payload,'Rust')
    except ValueError:rk='enum' if payload in re_ else 'char' if payload=='char' else 'void' if payload=='()' else None
    if any(v['value'] < -(1<<31) or v['value'] >= (1<<32) for v in ce.get(cn,[])+re_.get(payload,[])):return []
    if ck is None or rk is None or ck=='f64' or rk=='f64':return []
    if any(t in TYPES and t not in {'bool'} and int(t[1:])>32 for t in [ck,rk]):return []
    special=wrapper or ck in {'enum','char','void'} or rk in {'enum','char','void'} or any(_nominal(p['type']) in ce for p in c['params']) or any(p['type']=='char' for p in r['params']) or ck!=rk
    if not special:return []
    answers=[]
    orders=list(itertools.islice(itertools.permutations(r['params']),48))
    orders.sort(key=lambda x:-sum(a['name']==b['name'] for a,b in zip(c['params'],x)))
    for order in orders:
        inputs=[]
        for cp,rp in zip(c['params'],order):
            ct=_nominal(cp['type']);rt=rp['type'];row={'c_arg':cp['name'],'rust_arg':rp['name'],'c_type':cp['type'],'rust_type':rt}
            if ct in ce:
                cv=ce[ct];rv=re_.get(rt)
                if rv:
                    by={x['value']:x['name'] for x in rv}
                    if any(x['value'] not in by for x in cv):break
                    row.update(kind='enum',canonical='u8',variants=[{'c_name':x['name'],'rust_name':by[x['value']],'value':x['value']} for x in cv])
                elif rt in TYPES and all(_range(rt)[0]<=x['value']<=_range(rt)[1] for x in cv):
                    row.update(kind='enum_integer',canonical='u8',variants=[{'c_name':x['name'],'value':x['value']} for x in cv])
                else:break
            elif ct=='char' and rt in {'char','u8','i8'}:
                row.update(kind='char_bits',canonical='u8')
            else:
                try:a=_c_type(cp['type'],cp.get('desugared_type',''));b=_scalar_type(rt,'Rust')
                except ValueError:break
                if a not in TYPES or b not in TYPES:break
                alo,ahi=_range(a);blo,bhi=_range(b)
                if alo>=blo and ahi<=bhi:canonical=a
                elif blo>=alo and bhi<=ahi:canonical=b
                else:break
                row.update(kind='scalar',canonical=canonical,c_kind=a,rust_kind=b)
            inputs.append(row)
        else:
            relation={'kind':'finite_interface','inputs':inputs,'return':{'c_kind':ck,'rust_kind':rk,'rust_payload':payload,'wrapper':wrapper,
                'c_enum':ce.get(cn),'rust_enum':re_.get(payload)},'loop_bound':loop_bound,'domain_policy':'declared_enumerators_and_common_representable_scalars'}
            # Restricted success contracts are separate hypotheses; full common
            # representable inputs are always tried first and remain recorded.
            variants=[relation]
            restricted=copy.deepcopy(relation);changed=False
            if wrapper:
                for inp in restricted['inputs']:
                    hi=_success_limit(r,inp['rust_arg'])
                    if inp['kind']=='scalar' and hi is not None and 0<=hi<=255 and _range(inp['canonical'])[0]<=0 and _range(inp['canonical'])[1]>=hi:
                        inp.update(kind='success_range',canonical='u8',min=0,max=hi);changed=True
                if changed:restricted['domain_policy']='explicit_Rust_success_guard_domain_caller_satisfaction_unproved';variants.append(restricted)
            for value in variants:
                if value not in answers:answers.append(value)
                if len(answers)>=limit:return answers
    return answers


def contract(relation):
    value={'schema_version':4,'kind':'finite_value_interface','inputs':copy.deepcopy(relation['inputs']),
           'input_policy':relation['domain_policy'],'observations':['return_payload','result_or_option_tag'],
           'memory':{'policy':'no_observable_access'},'termination':{'policy':'all mapped inputs terminate within bounded exploration','block_repeat_bound':relation['loop_bound']},
           'output_encoding':'u64: low 32 bits are exact integer/enum/char payload bits; bit 32 denotes Err/None; C has tag 0',
           'scope':'declared enum values and recorded scalar/byte domains only; no proof of caller satisfaction or whole-repository equivalence', 'relation':relation}
    value['sha256']=hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest();return value


def adapters(c,r,cpath,rpath,relation):
    from .verify import C_CANONICAL
    from .external_crate import NAME
    inputs=relation['inputs'];ct=[x['canonical'] for x in inputs];args=['arg'+str(i) for i in range(len(inputs))]
    ctext='#include <stdint.h>\n#include <limits.h>\n#include '+json.dumps(str(cpath))+'\n'
    nominal=c['return_type'].split('(',1)[0].strip();signature=', '.join(p['type'] for p in c['params']) or 'void'
    if not re.fullmatch(r'[A-Za-z_][\w ]*',nominal):raise ValueError('unsupported C nominal output')
    ctext+=f'_Static_assert(__builtin_types_compatible_p(__typeof__(&{c["name"]}), {nominal} (*)({signature})), "finite signature mismatch");\n'
    cp=', '.join(C_CANONICAL[t]+' '+a for t,a in zip(ct,args)) or 'void';rp=', '.join(a+': '+t for t,a in zip(ct,args))
    cs=[];rs=[];rargs={}
    for i,(x,arg) in enumerate(zip(inputs,args)):
        cn=x['c_type'];rt=x['rust_type']
        if not re.fullmatch(r'[A-Za-z_][\w ]*',cn) or not re.fullmatch(r'[A-Za-z_][\w:]*',rt):raise ValueError('unsupported finite input nominal')
        if x['kind'].startswith('enum'):
            variants=x['variants'];cs.append(f'{cn} c{i}; switch ({arg} % {len(variants)}) {{')
            for j,v in enumerate(variants):
                ctext+=f'_Static_assert((long long){v["c_name"]} == {v["value"]}, "enum value changed");\n'
                cs.append(f'case {j}: c{i}={v["c_name"]}; break;')
            cs.append(f'default: c{i}={variants[0]["c_name"]}; }}')
            if x['kind']=='enum':
                for v in variants:rs.append(f'const _: () = assert!({rt}::{v["rust_name"]} as i64 == {v["value"]});')
                rs.append(f'let r{i}=match {arg} % {len(variants)} {{'+','.join(f'{j}=>{rt}::{v["rust_name"]}' for j,v in enumerate(variants))+f',_=>{rt}::{variants[0]["rust_name"]}'+'};')
            else:rs.append(f'let r{i}: {rt}=match {arg} % {len(variants)} {{'+','.join(f'{j}=>{v["value"]}' for j,v in enumerate(variants))+',_=>0};')
        elif x['kind']=='char_bits':
            ctext+='_Static_assert(CHAR_BIT==8,"eight-bit char required");\n'
            cs.append(f'char c{i}; __builtin_memcpy(&c{i}, &{arg}, 1);');rs.append(f'let r{i}={arg} as {rt};')
        else:
            expression=arg if x['kind']=='scalar' else f'({arg} % {x["max"]+1})'
            cs.append(f'{cn} c{i}=({cn})({expression});');rs.append(f'let r{i}=({expression}) as {rt};')
        rargs[x['rust_arg']]='r'+str(i)
    ccall=c['name']+'('+', '.join('c'+str(i) for i in range(len(inputs)))+')'
    ctext+='uint64_t automatch_entry('+cp+') {\n'+'\n'.join(cs)+'\n'
    ck=relation['return']['c_kind'];rk=relation['return']['rust_kind'];wrapper=relation['return']['wrapper']
    if ck=='void':ctext+=ccall+'; return 0;\n}\n'
    elif ck=='char':ctext+='char value='+ccall+'; uint8_t bits; __builtin_memcpy(&bits,&value,1); return bits;\n}\n'
    else:ctext+='return (uint64_t)(uint32_t)('+ccall+');\n}\n'
    body='\n'.join(rs)+'\nlet target: fn('+', '.join(p['type'] for p in r['params'])+') -> '+r['return_type']+' = '+r['name']+';\n'
    body+='let value=target('+', '.join(rargs[p['name']] for p in r['params'])+');\n'
    encoded='0u64' if rk=='void' else '(payload as u32) as u64'
    if wrapper=='Result':body+='match value {core::result::Result::Ok(payload)=>'+encoded+',core::result::Result::Err(_)=>1u64<<32}\n'
    elif wrapper=='Option':body+='match value {core::option::Option::Some(payload)=>'+encoded+',core::option::Option::None=>1u64<<32}\n'
    else:body+='let payload=value; '+encoded+'\n'
    safe='pub fn '+NAME+'('+rp+') -> u64 {\n'+body+'}\n'
    outer='#[no_mangle]\npub extern "C" fn automatch_entry('+rp+') -> u64 {subject::'+NAME+'('+', '.join(args)+')}\n'
    standalone='mod original {\ninclude!('+json.dumps(str(rpath))+');\n#[no_mangle]\npub extern "C" fn automatch_entry('+rp+') -> u64 {\n'+body+'}\n}\n'
    return ctext,standalone,{'safe_bridge':safe,'outer_bridge':outer},ct


def verify(c,r,relation,croot,rroot,out,timeout_s=30,c_flags=None,crate_config=None):
    from .verify import verify_pair,_write
    try:
        validate_sources(c,r,croot,rroot,c_flags)
    except (ValueError,OSError,TypeError,KeyError) as exc:
        result={'status':'UNKNOWN','reason':str(exc),'coverage_discharged':False}
        Path(out).mkdir(parents=True,exist_ok=True);_write(Path(out)/'result.json',result);return result
    # Re-discover the relation; user/model supplied schema cannot forge domains.
    valid=proposals(c,r,croot,rroot,limit=96,loop_bound=relation.get('loop_bound',16))
    if relation not in valid:
        result={'status':'UNKNOWN','reason':'finite relation is not source-bound to a supported schema','coverage_discharged':False}
        Path(out).mkdir(parents=True,exist_ok=True);_write(Path(out)/'result.json',result);return result
    return verify_pair(c,r,relation,croot,rroot,out,timeout_s,c_flags=c_flags,crate_config=crate_config,_finite_obligation=True)


def validate_sources(c,r,croot,rroot,c_flags=None):
    """Bind declarations, bodies and the complete enum domain to fresh source."""
    from .extract import extract_c,extract_rust
    from .verify import _source,_hash
    for fn,root in [(c,croot),(r,rroot)]:
        if fn.get('source_sha256')!=_hash(_source(Path(root).resolve(),fn)):
            raise ValueError('finite interface source hash is stale or missing')
    diagnostics=[]
    cs=extract_c(Path(croot),diagnostics=diagnostics,c_flags=c_flags or [],compile_config={c['file']:c.get('compile_flags',[])})
    rs=extract_rust(Path(rroot))
    fields=['name','file','line','column','end_line','end_column','body','params','return_type','qualified_name','scope_kinds','receiver']
    for fn,items in [(c,cs),(r,rs)]:
        fresh=[f.to_dict() for f in items if f.file==fn['file'] and f.line==fn['line'] and f.column==fn['column']]
        if not fresh and fn is c:
            failures=[d for d in diagnostics if d.get('file')==c['file'] and d.get('code') in {'compiler_error','compiler_unavailable'}]
            if failures:raise ValueError('finite source re-extraction build failed: '+str(failures[0]))
        if len(fresh)!=1 or any(fresh[0].get(k)!=fn.get(k) for k in fields):
            raise ValueError('finite interface body/signature inventory is stale or fabricated')
        if fn is r:
            # The generated bridge invokes a symbol, not a lexical line number.
            # Resolve attributes against the extracted inventory before trusting
            # the span, including cfg on an enclosing module or impl.
            attrs = fresh[0].get('attributes') or []
            if attrs != (fn.get('attributes') or []):
                raise ValueError('Rust attribute inventory is stale or fabricated')
            if any(re.search(r'\bcfg(?:_attr)?\b', attr) for attr in attrs):
                raise ValueError('conditional Rust definition needs compiler-resolved identity')
            if sum(x.file == fn['file'] and x.qualified_name == fn['qualified_name']
                   for x in items) != 1:
                raise ValueError('ambiguous Rust definition in selected module')
        if fn is c and fresh[0].get('enum_types')!=c.get('enum_types'):
            raise ValueError('finite interface enum inventory is incomplete or stale')
