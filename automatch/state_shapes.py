"""Complete bounded logical record shapes; no layout or pointer reinterpretation."""
import json
from pathlib import Path
import re
from .process_env import native_environment
import subprocess

MAX_LEAVES=24
LEAF_TYPES={s+str(w) for s in ('u','i') for w in (8,16,32,64)}|{'bool','f64'}

def leaves(node,prefix=''):
    if node['kind']=='scalar':return [{'name':prefix,'type':node['type']}]
    if node['kind']=='array':return [x for i in range(node['count']) for x in leaves(node['element'],prefix+f'[{i}]')]
    return [x for f in node['fields'] for x in leaves(f['shape'],prefix+('.' if prefix else '')+f['name'])]

def check(node):
    found=leaves(node)
    if not 1<=len(found)<=MAX_LEAVES:raise ValueError('state record requires 1..24 scalar leaves')
    return {'type':node['type'],'tree':node,'fields':found}

def c_record(fn,root,ty,c_flags=()):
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
            if not 1<=int(a[2])<=16:raise ValueError('state array requires 1..16 elements')
            return {'kind':'array','type':t,'count':int(a[2]),'element':descend(a[1].strip(),'',ancestors+('array',))}
        underlying=desugared or aliases.get(t,'');seen_alias=set()
        while underlying in aliases and underlying not in seen_alias:seen_alias.add(underlying);underlying=aliases[underlying]
        try:s=_c_type(t,underlying)
        except ValueError:s=None
        if s in LEAF_TYPES:return {'kind':'scalar','type':s,'nominal':t}
        if '*' in t or '*' in underlying:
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
            if n.get('isBitfield') or not re.fullmatch(r'[A-Za-z_]\w*',name) or re.search(r'\b(?:const|volatile|_Atomic|restrict)\b',nt):raise ValueError('bit/anonymous/qualified state fields unsupported')
            try:shape=descend(nt,n.get('type',{}).get('desugaredQualType',''),ancestors+(record['id'],))
            except ValueError as exc:raise ValueError(t+'.'+name+': '+str(exc)) from exc
            fields.append({'name':name,'shape':shape})
        if not fields:raise ValueError('empty state record')
        return {'kind':'record','type':t,'fields':fields}
    result=check(descend(ty));result['type']=ty;return result

def rust_record(root,ty):
    from .extract import _mask_trivia,_match_brace,split_top_level,_excluded_file
    definitions={}
    for p in sorted(Path(root).rglob('*.rs')):
        if _excluded_file(p,Path(root)):continue
        text=p.read_text();masked=_mask_trivia(text)
        for m in re.finditer(r'\bstruct\s+([A-Za-z_]\w*)\s*\{',masked):
            end=_match_brace(text,m.end()-1)
            prefix=masked[max(0,m.start()-300):m.start()]
            definitions.setdefault(m[1],[]).append((masked[m.end():end],bool(re.search(r'repr\s*\([^)]*(?:packed|align)',prefix))))
    def descend(t,ancestors=()):
        if len(ancestors)>4:raise ValueError('state record nesting exceeds four levels')
        canonical={'usize':'u64','isize':'i64'}.get(t,t)
        if canonical in LEAF_TYPES:return {'kind':'scalar','type':canonical,'nominal':t}
        a=re.fullmatch(r'\[\s*(.+)\s*;\s*(\d+)\s*\]',t)
        if a:
            if not 1<=int(a[2])<=16:raise ValueError('state array requires 1..16 elements')
            return {'kind':'array','type':t,'count':int(a[2]),'element':descend(a[1].strip(),ancestors+('array',))}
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
    if node['kind']=='scalar':return '('+values[prefix]+' as '+node['nominal']+')'
    if node['kind']=='array':return '['+','.join(construct(node['element'],values,prefix+f'[{i}]') for i in range(node['count']))+']'
    return node['type']+'{'+','.join(f['name']+':'+construct(f['shape'],values,prefix+('.' if prefix else '')+f['name']) for f in node['fields'])+'}'
