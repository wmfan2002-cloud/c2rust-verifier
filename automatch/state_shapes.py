"""Complete bounded logical record shapes; no layout or pointer reinterpretation."""
import json
from pathlib import Path
import re
from .process_env import native_environment
import subprocess

MAX_LEAVES=24
LEAF_TYPES={s+str(w) for s in ('u','i') for w in (8,16,32,64,128)}|{'bool','f64'}

def leaves(node,prefix=''):
    if node['kind']=='scalar':
        extra={k:node[k] for k in ('option_inner','option_kind','vec_role','vec_inner','vec_canonical','via_box','str_ascii','str_max','bulk_elem','bulk_count') if k in node}
        return [{'name':prefix,'type':node['type'],**extra}]
    if node['kind']=='vec_header':
        return [x for f in node['fields'] for x in leaves(f['shape'],prefix+f['name'])]
    if node['kind']=='boxed_record':
        sub=leaves(node['inner'],prefix)
        for x in sub:
            x['via_box']=True
            x['box_root']=prefix
        return sub
    if node['kind']=='array':return [x for i in range(node['count']) for x in leaves(node['element'],prefix+f'[{i}]')]
    return [x for f in node['fields'] for x in leaves(f['shape'],prefix+('.' if prefix else '')+f['name'])]

def check(node):
    found=leaves(node)
    if not 1<=len(found)<=MAX_LEAVES:raise ValueError('state record requires 1..24 scalar leaves')
    return {'type':node['type'],'tree':node,'fields':found}

def c_record(fn,root,ty,c_flags=(),*,allow_pointer_tags=False,allow_nested_heap=False,allow_opt_strings=False,enum_field=None,compact_arrays=False,byte_cursors=False,readonly_text=False):
    from .extract import _walk
    from .verify import _source,_c_type
    path=_source(Path(root).resolve(),fn)
    command=['clang','-I',str(root),'-I',str(path.parent),*fn.get('compile_flags',[]),*c_flags,'-Xclang','-ast-dump=json','-fsyntax-only',str(path)]
    p=subprocess.run(command,env=native_environment(),capture_output=True,text=True,timeout=60)
    if p.returncode:raise ValueError('state declaration build failed: '+p.stderr[-1500:])
    nodes=list(_walk(json.loads(p.stdout)))
    aliases={n.get('name'):n.get('type',{}).get('desugaredQualType') or n.get('type',{}).get('qualType') for n in nodes if n.get('kind')=='TypedefDecl'}
    records={n.get('id'):n for n in nodes if n.get('kind')=='RecordDecl' and n.get('completeDefinition')}
    def descend(t,desugared='',ancestors=()):
        if len(ancestors)>4:raise ValueError('state record nesting exceeds four levels')
        a=re.fullmatch(r'(.+?)\s*\[(\d+)\]',t)
        if a:
            cnt=int(a[2])
            if 1<=cnt<=16 and not compact_arrays:
                return {'kind':'array','type':t,'count':cnt,'element':descend(a[1].strip(),'',ancestors+('array',))}
            if (1<=cnt<=512 if compact_arrays else 17<=cnt<=256):
                el=descend(a[1].strip(),'',ancestors+('array',))
                if el.get('kind')=='scalar' and el['type'] in {'u8','i8','u16','i16','u32','i32','u64','i64'}:
                    return {'kind':'scalar','type':f"bulk_{el['type']}_{cnt}",'bulk_elem':el['type'],'bulk_count':cnt,'nominal':t}
            raise ValueError('state array requires 1..16 elements (or 17..256 integer bulk elements)')
        if enum_field and t==enum_field and ancestors:
            return dict(kind='scalar',type='enum',nominal=t)
        underlying=desugared or aliases.get(t,'');seen_alias=set()
        while underlying in aliases and underlying not in seen_alias:seen_alias.add(underlying);underlying=aliases[underlying]
        try:s=_c_type(t,underlying)
        except ValueError:s=None
        if s in LEAF_TYPES:return {'kind':'scalar','type':s,'nominal':t}
        if '*' in t or '*' in underlying:
            if byte_cursors and ancestors and t in ('const unsigned char *','unsigned char *'):
                return {'kind':'scalar','type':'byte_cursor','nominal':t}
            if allow_opt_strings and ancestors and re.fullmatch(r'(?:const\s+)?(?:unsigned\s+)?char\s*\*',t):
                return {'kind':'scalar','type':'opt_string','nominal':t,'str_max':3}
            if allow_nested_heap and ancestors:
                pm=re.fullmatch(r'(?:const\s+)?((?:struct\s+)?[A-Za-z_]\w*)\s*\*',t)
                if pm and '**' not in underlying and pm.group(1) not in {'void','char','FILE'}:
                    target=pm.group(1).strip()
                    try:
                        inner=descend(target,'',ancestors)
                        if inner.get('kind')=='record':
                            return {'kind':'boxed_record','type':t,'target':target,'inner':inner}
                    except ValueError:
                        pass
            if allow_pointer_tags and ancestors and re.fullmatch(r'(?:const\s+)?(?:struct\s+)?[A-Za-z_]\w*\s*\*',t) and '**' not in underlying:
                return {'kind':'scalar','type':'ptr_option','nominal':t}
            raise ValueError('pointer-bearing state field requires a pointee/alias/lifetime contract: '+t)
        if t.startswith('struct '):matches=[n for n in records.values() if n.get('name')==t[7:]]
        else:
            record_aliases=[n for n in nodes if n.get('kind')=='TypedefDecl' and n.get('name')==t]
            ids={n.get('decl',{}).get('id') or n.get('ownedTagDecl',{}).get('id') for a in record_aliases for n in _walk(a)}
            matches=[n for k,n in records.items() if k in ids]
        if len(matches)!=1:raise ValueError('state C record missing or ambiguous: '+t)
        record=matches[0]
        if record['id'] in ancestors or record.get('tagUsed')!='struct':raise ValueError('recursive records/unions unsupported')
        if any(n.get('kind') in {'PackedAttr','AlignedAttr','MaxFieldAlignmentAttr'} for n in record.get('inner',[])):raise ValueError('packed/aligned state record unsupported')
        fields=[]
        for n in record.get('inner',[]):
            if n.get('kind')!='FieldDecl':continue
            name=n.get('name','');nt=n.get('type',{}).get('qualType','')
            if n.get('isBitfield') or not re.fullmatch(r'[A-Za-z_]\w*',name) or (re.search(r'\b(?:const|volatile|_Atomic|restrict)\b',nt) and not (byte_cursors and nt=='const unsigned char *') and not (readonly_text and allow_opt_strings and nt=='const char *')):raise ValueError('bit/anonymous/qualified state fields unsupported')
            try:shape=descend(nt,n.get('type',{}).get('desugaredQualType',''),ancestors+(record['id'],))
            except ValueError as exc:raise ValueError(t+'.'+name+': '+str(exc)) from exc
            fields.append({'name':name,'shape':shape})
        if not fields:raise ValueError('empty state record')
        return {'kind':'record','type':t,'fields':fields}
    result=check(descend(ty));result['type']=ty;return result

def rust_record(root,ty,*,allow_option_tags=False,advanced_memory=False,allow_nested_heap=False,allow_opt_strings=False,compact_arrays=False):
    from .extract import _mask_trivia,_match_brace,split_top_level,_excluded_file
    definitions={}
    const_ints={}
    for p in sorted(Path(root).rglob('*.rs')):
        if _excluded_file(p,Path(root)):continue
        text=p.read_text();masked=_mask_trivia(text)
        for cm in re.finditer(r'\bconst\s+([A-Za-z_]\w*)\s*:\s*usize\s*=\s*(\d+)\s*;',masked):
            const_ints[cm[1]]=int(cm[2])
        for m in re.finditer(r'\bstruct\s+([A-Za-z_]\w*)\s*\{',masked):
            end=_match_brace(text,m.end()-1)
            prefix=masked[max(0,m.start()-300):m.start()]
            definitions.setdefault(m[1],[]).append((masked[m.end():end],bool(re.search(r'repr\s*\([^)]*(?:packed|align)',prefix))))
    def descend(t,ancestors=()):
        if len(ancestors)>4:raise ValueError('state record nesting exceeds four levels')
        canonical={'usize':'u64','isize':'i64'}.get(t,t)
        if canonical in LEAF_TYPES:return {'kind':'scalar','type':canonical,'nominal':t}
        if (allow_nested_heap or advanced_memory) and ancestors:
            box_m=re.fullmatch(r'(?:(?:alloc|std)::boxed::)?Box<\s*((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>',t.strip())
            if box_m:
                inner=descend(box_m[1],ancestors)
                if inner.get('kind')=='record':
                    return {'kind':'boxed_record','type':t.strip(),'target':box_m[1],'inner':inner}
        if (allow_opt_strings or advanced_memory) and ancestors:
            ts=t.strip()
            if re.fullmatch(r'(?:(?:core|std)::option::)?Option<\s*(?:(?:alloc|std)::string::)?String\s*>',ts):
                return {'kind':'scalar','type':'opt_string','nominal':ts,'option_kind':'opt_string','str_ascii':True,'str_max':3}
            if re.fullmatch(r'(?:(?:core|std)::option::)?Option<\s*(?:(?:alloc|std)::vec::)?Vec<\s*u8\s*>\s*>',ts):
                return {'kind':'scalar','type':'opt_string','nominal':ts,'option_kind':'opt_vec_u8','str_ascii':False,'str_max':3}
            if re.fullmatch(r'(?:(?:alloc|std)::string::)?String',ts):
                return {'kind':'scalar','type':'opt_string','nominal':ts,'option_kind':'string','str_ascii':True,'str_max':3}
        if allow_option_tags and ancestors:
            ts=t.strip()
            opt=re.fullmatch(r'(?:(?:core|std)::option::)?Option<\s*([A-Za-z_]\w*)\s*>',ts)
            if opt:
                inner={'usize':'u64','isize':'i64'}.get(opt[1],opt[1])
                if inner in LEAF_TYPES-{'bool','f64'}:
                    return {'kind':'scalar','type':'ptr_option','nominal':ts,'option_inner':opt[1]}
            if advanced_memory:
                opt_dyn=re.fullmatch(r'(?:(?:core|std)::option::)?Option<\s*(?:(?:alloc|std)::boxed::)?Box<\s*dyn\s+(?:(?:core|std)::any::)?Any\s*>\s*>',ts)
                if opt_dyn:
                    return {'kind':'scalar','type':'ptr_option','nominal':ts,'option_kind':'box_dyn_any'}
                opt_box=re.fullmatch(r'(?:(?:core|std)::option::)?Option<\s*(?:(?:alloc|std)::boxed::)?Box<\s*((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>\s*>',ts)
                if opt_box:
                    return {'kind':'scalar','type':'ptr_option','nominal':ts,'option_kind':'box_struct','option_inner':opt_box[1]}
                vec_m=re.fullmatch(r'(?:(?:alloc|std)::vec::)?Vec<\s*([A-Za-z_]\w*)\s*>',ts)
                if vec_m:
                    vcanon={'usize':'u64','isize':'i64'}.get(vec_m[1],vec_m[1])
                    if vcanon in LEAF_TYPES-{'bool','f64'}:
                        return {
                            'kind':'vec_header','type':ts,'vec_inner':vec_m[1],'vec_canonical':vcanon,
                            'fields':[
                                {'name':'@ptr','shape':{'kind':'scalar','type':'ptr_option','nominal':ts,'vec_role':'ptr','vec_inner':vec_m[1],'vec_canonical':vcanon}},
                                {'name':'@cap','shape':{'kind':'scalar','type':'u64','nominal':'usize','vec_role':'cap','vec_inner':vec_m[1],'vec_canonical':vcanon}},
                                {'name':'@len','shape':{'kind':'scalar','type':'u64','nominal':'usize','vec_role':'len','vec_inner':vec_m[1],'vec_canonical':vcanon}},
                            ],
                        }
        a=re.fullmatch(r'\[\s*(.+)\s*;\s*(\d+|[A-Za-z_]\w*)\s*\]',t)
        if a:
            cnt_tok=a[2]
            cnt=int(cnt_tok) if cnt_tok.isdigit() else const_ints.get(cnt_tok,-1)
            if 1<=cnt<=16 and not compact_arrays:
                return {'kind':'array','type':t,'count':cnt,'element':descend(a[1].strip(),ancestors+('array',))}
            if (1<=cnt<=512 if compact_arrays else 17<=cnt<=256):
                el=descend(a[1].strip(),ancestors+('array',))
                if el.get('kind')=='scalar' and el['type'] in {'u8','i8','u16','i16','u32','i32','u64','i64'}:
                    return {'kind':'scalar','type':f"bulk_{el['type']}_{cnt}",'bulk_elem':el['type'],'bulk_count':cnt,'nominal':t}
            raise ValueError('state array requires 1..16 elements (or 17..256 integer bulk elements)')
        if not re.fullmatch(r'(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*',t):raise ValueError('pointer/generic state field unsupported')
        name=t.split('::')[-1];matches=definitions.get(name,[])
        if len(matches)!=1 or name in ancestors:raise ValueError('state Rust record missing, ambiguous or recursive: '+t)
        body,packed=matches[0]
        if packed:raise ValueError('packed/aligned state record unsupported')
        fields=[]
        for part in split_top_level(body):
            m=re.fullmatch(r'\s*(?:pub(?:\s*\([^)]*\))?\s+)?([A-Za-z_]\w*)\s*:\s*(.+?)\s*',part)
            if not m:raise ValueError('unsupported state field declaration')
            try:shape=descend(m[2],ancestors+(name,))
            except ValueError as exc:raise ValueError(t+'.'+m[1]+': '+str(exc)) from exc
            fields.append({'name':m[1],'shape':shape})
        if not fields:raise ValueError('empty state record')
        return {'kind':'record','type':t,'fields':fields}
    result=check(descend(ty));result['type']=ty;return result

def construct(node,values,prefix=''):
    if node['kind']=='scalar':
        if node['type'] in {'ptr_option','opt_string'} or node['type'].startswith('bulk_'):return values[prefix]
        return '('+values[prefix]+' as '+node['nominal']+')'
    if node['kind']=='vec_header':
        return values[prefix]
    if node['kind']=='boxed_record':
        return 'Box::new('+construct(node['inner'],values,prefix)+')'
    if node['kind']=='array':return '['+','.join(construct(node['element'],values,prefix+f'[{i}]') for i in range(node['count']))+']'
    return node['type']+'{'+','.join(f['name']+':'+construct(f['shape'],values,prefix+('.' if prefix else '')+f['name']) for f in node['fields'])+'}'
