"""Complete scalar-leaf descriptions for bounded named return aggregates.

Nested structs and fixed arrays are observed field-by-field, independent of
layout. Pointers, unions, recursive records, packed layouts and omitted fields
are refused. Limits bound both state size and field-correspondence search.
"""
from pathlib import Path
import re

LEAF=re.compile(r'[A-Za-z_]\w*(?:(?:\.[A-Za-z_]\w*)|(?:\[[0-7]\]))*\Z')
INTEGER={s+str(n) for s in ['u','i'] for n in [8,16,32,64]}|{'bool'}


def c_fields(base,nodes):
    from .records import _walk,IDENTIFIER
    from .verify import _c_type
    records={n.get('id'):n for n in nodes if n.get('kind')=='RecordDecl' and n.get('completeDefinition')}
    def record(ty):
        if ty.startswith('struct '):matches=[n for n in records.values() if n.get('name')==ty[7:]]
        else:
            aliases=[n for n in nodes if n.get('kind')=='TypedefDecl' and n.get('name')==ty]
            ids={n.get('decl',{}).get('id') or n.get('ownedTagDecl',{}).get('id') for a in aliases for n in _walk(a)}
            matches=[n for key,n in records.items() if key in ids]
        if len(matches)!=1:raise ValueError('nested C record declaration missing or ambiguous: '+ty)
        return matches[0]
    def descend(ty,desugared,prefix,ancestors=()):
        if len(ancestors)>3:raise ValueError('nested record depth exceeds 3')
        array=re.fullmatch(r'(.+)\[(\d+)\]',ty)
        if array:
            if not 1<=int(array[2])<=8:raise ValueError('return array extent requires 1..8')
            return [v for i in range(int(array[2])) for v in descend(array[1].strip(),'',prefix+'['+str(i)+']',ancestors+('array',))]
        try:scalar=_c_type(ty,desugared)
        except ValueError:scalar=None
        if scalar in INTEGER:return [{'name':prefix,'type':scalar}]
        obj=record(ty)
        if obj['id'] in ancestors:raise ValueError('recursive return record')
        if obj.get('tagUsed')!='struct' or any(n.get('kind') in {'PackedAttr','AlignedAttr','MaxFieldAlignmentAttr'} for n in obj.get('inner',[])):
            raise ValueError('unions, packed or aligned return records unsupported')
        result=[]
        for field in obj.get('inner',[]):
            if field.get('kind')!='FieldDecl':continue
            nominal=field.get('type',{}).get('qualType','')
            if field.get('isBitfield') or not IDENTIFIER.fullmatch(field.get('name','')) or re.search(r'\b(?:const|volatile|_Atomic|restrict)\b',nominal):
                raise ValueError('anonymous, bit or qualified aggregate field unsupported')
            result+=descend(nominal,field.get('type',{}).get('desugaredQualType',''),prefix+('.' if prefix else '')+field['name'],ancestors+(obj['id'],))
        if not result:raise ValueError('empty return aggregate unsupported')
        return result
    result=descend(base,'','')
    if not 1<=len(result)<=8 or any(not LEAF.fullmatch(f['name']) for f in result):raise ValueError('return aggregate requires 1..8 scalar leaves')
    return result


def rust_fields(root,base):
    from .extract import _mask_trivia,_match_brace,split_top_level,_excluded_file
    definitions={}
    for path in sorted(Path(root).rglob('*.rs')):
        if _excluded_file(path,Path(root)):continue
        text=path.read_text();masked=_mask_trivia(text)
        for m in re.finditer(r'\bstruct\s+([A-Za-z_]\w*)\s*\{',masked):
            opening=m.end()-1;closing=_match_brace(text,opening)
            preceding=masked[max(0,m.start()-300):m.start()]
            definitions.setdefault(m[1],[]).append((masked[opening+1:closing],bool(re.search(r'repr\s*\([^)]*(?:packed|align)',preceding))))
    def descend(ty,prefix,ancestors=()):
        if len(ancestors)>3:raise ValueError('nested record depth exceeds 3')
        if ty in INTEGER:return [{'name':prefix,'type':ty}]
        array=re.fullmatch(r'\[\s*(.+)\s*;\s*(\d+)\s*\]',ty)
        if array:
            if not 1<=int(array[2])<=8:raise ValueError('return array extent requires 1..8')
            return [v for i in range(int(array[2])) for v in descend(array[1].strip(),prefix+'['+str(i)+']',ancestors+('array',))]
        if not re.fullmatch(r'(?:[A-Za-z_]\w*::)*[A-Za-z_]\w*',ty):raise ValueError('unsupported Rust aggregate field type')
        name=ty.split('::')[-1];found=definitions.get(name,[])
        if len(found)!=1 or name in ancestors:raise ValueError('nested Rust record missing, ambiguous or recursive')
        body,packed=found[0]
        if packed:raise ValueError('packed/aligned return records unsupported')
        result=[]
        for part in split_top_level(body):
            m=re.fullmatch(r'\s*(?:pub(?:\s*\([^)]*\))?\s+)?([A-Za-z_]\w*)\s*:\s*(.+?)\s*',part)
            if not m:raise ValueError('unsupported Rust return aggregate declaration')
            result+=descend(m[2],prefix+('.' if prefix else '')+m[1],ancestors+(name,))
        if not result:raise ValueError('empty return aggregate unsupported')
        return result
    result=descend(base,'')
    if not 1<=len(result)<=8:raise ValueError('return aggregate requires 1..8 scalar leaves')
    return result
