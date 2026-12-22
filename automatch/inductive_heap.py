"""Translation validation of read-only heap traversals by relational loop induction.

Inference suggests a coupling. Only the compiled CFG and compiler layout probes
can discharge it. No assumption that an LLM-selected pair is correct.
"""
import hashlib
import json
from pathlib import Path
import re
import shutil
import time

from .borrowed_heap import require, function, constant, replay
from .extract import _mask_trivia
from .vendor.verify_ir import Unsupported, split_args

ID=r'[a-zA-Z_]\w*'


def check_entry_abi(ir, name, form, is_c, layout):
    """Discharge signature assumptions before interpreting the function body.

    The contract permits a missing result even for a live non-null root. A
    nonnull return, stronger alignment, or excess dereferenceable extent would
    silently restrict that domain. Unknown ABI attributes fail closed.
    """
    headers = re.findall(r'^define ([^@\n]+) @' + re.escape(name) +
                         r'\(([^\n]*)\) [^\n]*\{\n', ir, re.M)
    require(len(headers) == 1, 'missing or ambiguous induction entry')
    result, params = headers[0]
    prefix = form == 'last_prefix'
    tree = form == 'ordered_descent'
    expected = '{ ptr, i64 }' if prefix and not is_c else 'ptr'
    hdr = re.fullmatch(r'(?:(?:internal|dso_local|hidden|private) )*(?:noundef )?'
                       r'(?:align (\d+) )?' + re.escape(expected), result)
    require(hdr is not None, 'unsupported or non-null induction return ABI')
    if hdr[1]:
        # Only a record borrow enjoys alignment beyond that of a byte.
        bound = layout.get('record_align', 1) if form == 'first_equal' else 1
        alignment = int(hdr[1])
        require(expected == 'ptr' and alignment > 0 and bound % alignment == 0,
                'unjustified return alignment')
    args = split_args(params)
    expected_count = 1 if tree else (2 if prefix or is_c else 3)
    require(len(args) == expected_count, 'unexpected induction ABI arity')
    for i, arg in enumerate(args):
        if i > 0 and (prefix or i == 2):
            ty = 'i32' if prefix else 'i64'
            require(re.fullmatch(ty + r' (?:noundef )?%[-\w.]+', arg),
                    'unsupported integer parameter ABI')
            continue
        # Rust empty &str is non-null but can have zero accessible bytes.
        extent = layout['size'] if i == 0 else int(is_c)
        align = layout['root_align' if tree else 'align'] if i == 0 else 1
        require(re.fullmatch(r'ptr (?:(?:noalias|nofree|nocapture|noundef|nonnull|readonly|'
                             r'captures\((?:none|ret: address, provenance)\)|'
                             r'align \d+|dereferenceable\(\d+\)) )*%[-\w.]+', arg),
                'unsupported pointer parameter ABI')
        for attr in re.findall(r'align (\d+)', arg):
            require(int(attr) > 0 and align % int(attr) == 0, 'unjustified input alignment')
        for attr in re.findall(r'dereferenceable\((\d+)\)', arg):
            require(int(attr) <= extent, 'unjustified dereferenceable extent')


def proposals(c,r):
    if ((r.get('receiver') or {}).get('type')!='&self' or r.get('scope_kinds')!=['impl']
        or not re.fullmatch(ID,r['name']) or not re.fullmatch(ID,c['name'])):return []
    if len(c['params'])==2:
        from .scan_ir import proposals as scan
        return scan(c,r)
    if len(c['params'])!=1 or r['params'] or c['return_type']!='const void *':return []
    root=re.fullmatch(r'const (struct \w+) \*',c['params'][0]['type'])
    owner=re.fullmatch(r'(\w+)<(\w+)>::\w+',r['qualified_name'])
    if not root or not owner or r['return_type']!='Option<&'+owner[2]+'>':return []
    # A shared, optional generic root and a repeated child projection.
    cb=re.sub(r'\s+','',_mask_trivia(c['body']))
    rb=re.sub(r'\s+','',_mask_trivia(r['body']))
    cp=c['params'][0]['name']
    cm=re.search(r'struct(\w+)\*(\w+)='+re.escape(cp)+r'->(\w+);',cb)
    rm=re.search(r'letmut(\w+)=self\.(\w+)\.as_ref\(\)\?;',rb)
    if not cm or not rm:return []
    ca=re.search(re.escape(cm[2])+r'=(?:'+re.escape(cm[2])+r')->(\w+)\[',cb)
    ra=re.search(re.escape(rm[1])+r'=&'+re.escape(rm[1])+r'\.(\w+)\[',rb)
    if not ca or not ra:return []
    return [dict(kind='inductive_heap',form='ordered_descent',c_type=root[1],
            rust_type=owner[1]+'<u8>',c_node='struct '+cm[1],c_root=cm[3],
            rust_root=rm[2],c_edges=ca[1],rust_edges=ra[1])]


def adapters(c,r,m,cp,rp):
    if m['form']!='ordered_descent':
        from .scan_ir import adapters as scan
        return scan(c,r,m,cp,rp)
    ct,rt,node=m['c_type'],m['rust_type'],m['c_node']
    src=_mask_trivia(cp.read_text())
    def one(pattern,txt):
        matches=re.findall(pattern,txt,re.S)
        require(len(matches)==1,'ambiguous or unsupported structural type: '+pattern)
        return matches[0]
    fields=one(r'\b'+node+r'\s*\{([^{}]*)\}',src)
    leaf=one(r'\b(?:bool|_Bool)\s+(\w+)\s*;',fields)
    cnt,bits=one(r'\bsize_t\s+(\w+)\s*:\s*(\d+)\s*;',fields)
    require(bits=='16','requires unsigned 16-bit occupancy')
    items=one(r'\b(?:unsigned\s+)?char\s*\*\s*(\w+)\s*;',fields)
    # Resolve the item stride from an address-computing helper. It is a field
    # of the tree, never a hard-coded byte offset.
    stride=one(r'\breturn\s+\w+->'+items+r'\s*\+\s*\w+->(\w+)\s*\*\s*\w+\s*;',src)
    rust=_mask_trivia(rp.read_text())
    rn=one(r'\b'+m['rust_root']+r'\s*:\s*Option\s*<\s*(\w+)\s*<\w+>\s*>',rust)+'<u8>'
    vleaf=one(r'\bif\s+\w+\.(\w+)\s*\{',_mask_trivia(r['body']))
    vec=one(r'\breturn\s+\w+\.(\w+)\.(?:first|last)\s*\(\s*\)',_mask_trivia(r['body']))
    ce,re_=m['c_edges'],m['rust_edges']
    csrc=f'''#include <stddef.h>
#include <stdint.h>
#include {json.dumps(str(cp))}
_Static_assert(sizeof(void*)==8 && sizeof(size_t)==8, "unsupported host");
_Static_assert(__builtin_types_compatible_p(__typeof__((({ct}*)0)->{m['c_root']}),{node}*),"root type");
_Static_assert(__builtin_types_compatible_p(__typeof__((({node}*)0)->{ce}),{node}*[]),"edge type");
_Static_assert(__builtin_types_compatible_p(__typeof__((({ct}*)0)->{stride}),size_t),"stride type");
size_t am_root(void) {{return offsetof({ct},{m['c_root']});}}
size_t am_unit(void) {{return offsetof({ct},{stride});}}
size_t am_leaf(void) {{return offsetof({node},{leaf});}}
size_t am_items(void) {{return offsetof({node},{items});}}
size_t am_edges(void) {{return offsetof({node},{ce});}}
size_t am_size(void) {{return sizeof({ct});}}
size_t am_node(void) {{return sizeof({node});}}
size_t am_align(void) {{return _Alignof({node});}}
size_t am_root_align(void) {{return _Alignof({ct});}}
size_t am_count(const {node} *x) {{return x->{cnt};}}
'''
    rs=f'''#[unsafe(no_mangle)] pub fn automatch_entry(t:&{rt})->Option<&u8>{{t.{r['name']}()}}
#[unsafe(no_mangle)] pub fn am_root()->usize{{core::mem::offset_of!({rt},{m['rust_root']})}}
#[unsafe(no_mangle)] pub fn am_node()->usize{{core::mem::size_of::<{rn}>()}}
#[unsafe(no_mangle)] pub fn am_size()->usize{{core::mem::size_of::<{rt}>()}}
#[unsafe(no_mangle)] pub fn am_align()->usize{{core::mem::align_of::<{rn}>()}}
#[unsafe(no_mangle)] pub fn am_root_align()->usize{{core::mem::align_of::<{rt}>()}}
#[unsafe(no_mangle)] pub fn am_leaf()->usize{{core::mem::offset_of!({rn},{vleaf})}}
#[unsafe(no_mangle)] pub fn am_absent(t:&{rt})->bool{{t.{m['rust_root']}.is_none()}}
#[unsafe(no_mangle)] pub fn am_unwrap(t:&{rt})->*const {rn}{{t.{m['rust_root']}.as_ref().map_or(core::ptr::null(),|n| n)}}
#[unsafe(no_mangle)] pub fn am_items(n:&{rn})->*const u8{{let v:&Vec<u8>=&n.{vec};v.as_ptr()}}
#[unsafe(no_mangle)] pub fn am_count(n:&{rn})->usize{{n.{vec}.len()}}
#[unsafe(no_mangle)] pub fn am_edges(n:&{rn})->*const {rn}{{let v:&Vec<{rn}>=&n.{re_};v.as_ptr()}}
#[unsafe(no_mangle)] pub fn am_arity(n:&{rn})->usize{{n.{re_}.len()}}
fn am_check(n:&{rn})->bool{{n.{vleaf}}}
'''
    return csrc,rs,dict(c_leaf=leaf,c_count=cnt,c_stride=stride,c_items=items,rust_node=rn,rust_leaf=vleaf,rust_items=vec)


def verify(c,r,rel,croot,rroot,out,timeout_s,c_flags,crate_config):
    from .verify import _source,_hash,_tree_hashes,_execute,_write
    from .finite_contracts import validate_sources
    from .crate import build
    start=time.monotonic()
    deadline=start+timeout_s
    out=Path(out).resolve()
    result=dict(status='UNKNOWN',candidate=dict(c=c,rust=r,argument_mapping=rel),
             coverage_discharged=False,backend='inductive-heap-llvm-smt')
    if out.exists() and any(out.iterdir()):return dict(result,reason='nonempty output directory')
    out.mkdir(parents=True,exist_ok=True)
    roots={'c':Path(croot).resolve(),'rust':Path(rroot).resolve()}
    try:
        from . import region_views
        view=rel.get('kind')=='region_view'
        require(rel in (region_views.proposals(c,r) if view else proposals(c,r)),'untrusted induction hypothesis')
        if view:result['backend']='symbolic-region-llvm-smt'
        validate_sources(c,r,roots['c'],roots['rust'],c_flags)
        before={k:_tree_hashes(p) for k,p in roots.items()}
        _write(out/'source-sha256.json',before)
        cp,rp=_source(roots['c'],c),_source(roots['rust'],r)
        cs,rs,fields=(region_views.adapters if view else adapters)(c,r,rel,cp,rp)
        (out/'adapter.c').write_text(cs)
        (out/'adapter.rs').write_text(rs if isinstance(rs,str) else rs['safe_bridge']+'\n'+rs['outer_bridge'])
        cmd=[shutil.which('clang') or 'clang',*(c.get('compile_flags') or []),*(c_flags or []),
             '-O2','-S','-emit-llvm',str(out/'adapter.c'),'-o',str(out/'c.ll')]
        record=_execute(cmd,deadline-time.monotonic(),out/'clang.log',cwd=roots['c'])
        _write(out/'commands.json',record)
        require(record['returncode']==0,'clang build failed')
        cfg=dict(crate_config or {});cfg.pop('shared_target_dir',None)
        if isinstance(rs,dict):
            from .external_crate import build as external
            result['crate']=external(roots['rust'],r,rs,out,_execute,deadline,cfg)
        else:result['crate']=build(roots['rust'],dict(r,scope_kinds=[]),rs,out,_execute,deadline,cfg)
        irs=[(out/(k+'.ll')).read_text() for k in roots]
        arch=[re.search(r'target triple = "([^-]+)',s)[1] for s in irs]
        require(arch[0]==arch[1] and arch[0] in ('arm64','aarch64','x86_64'),'incompatible host targets')
        if view:
            from .region_ir import discharge
        elif rel['form']=='ordered_descent':
            from .descent_ir import discharge
        else:
            from .scan_ir import discharge
        contract,queries=discharge(*irs,c['name'],rel,fields,out,deadline)
        from importlib.util import find_spec
        if not view and find_spec('z3') is not None:
            from .relational_chc import validate_product
            try:
                import z3
                trace=json.loads((out/'induction.json').read_text())
                result['product_certificate']=validate_product(trace,rel['form'],out/'product',deadline)
            except ImportError as exc:
                raise ValueError('product solver installation invalid') from exc
            except z3.Z3Exception as exc:
                raise ValueError('product validation failed: '+str(exc)) from exc
        require(before=={k:_tree_hashes(p) for k,p in roots.items()},'sources changed')
        contract['sha256']=hashlib.sha256(json.dumps(contract,sort_keys=True).encode()).hexdigest()
        _write(out/'artifact-sha256.json',{p.name:_hash(p) for p in out.iterdir() if p.is_file()})
        result.update(status='PROVED_SCOPED',observation_contract=contract,source_inputs_unchanged=True,
            scope=contract['inputs'],solver=queries,query_replay={'matches':True},
            native_validation={'performed':False,'reason':'symbolic compiled region validation' if view else 'structural induction on compiled read-only functions'})
    except (ValueError,TypeError,KeyError,OSError,IndexError,AttributeError,ArithmeticError,RuntimeError,Unsupported,ImportError) as e:
        result['reason']=str(e)
    result['seconds']=round(time.monotonic()-start,3)
    _write(out/'result.json',result)
    return result

