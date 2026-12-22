"""Restricted LLVM aggregate layout from the module's explicit DataLayout.

Only little-endian, 64-bit host layouts, integer/double/pointer fields and nested
unpacked structs/fixed arrays. Vectors, opaque and recursive values fail closed.
"""
import re
try:
    from .verify_ir import Unsupported,split_args
except ImportError:
    from verify_ir import Unsupported,split_args

class Layout:
    def __init__(self,ir):
        self.names={m[1]:m[2] for m in re.finditer(r'^(%(?:"[^"]+"|[-\w.$]+)) = type (.+)$',ir,re.M)}
        m=re.search(r'^target datalayout = "([^"]+)"',ir,re.M)
        self.layout=m[1] if m else None
        # LLVM LangRef defaults; module entries override these.
        self.alignments={1:1,8:1,16:2,32:4,64:4};self.struct_align=1
        if self.layout:
            for item in self.layout.split('-'):
                if item=='E':raise Unsupported('big-endian LLVM layout unsupported')
                if item.startswith('p:') or item.startswith('p0:'):
                    v=item.split(':')
                    if v[1:3]!=['64','64']:raise Unsupported('non-host LLVM pointer layout')
                if re.fullmatch(r'i\d+:\d+(?::\d+)?',item):
                    v=item[1:].split(':');self.alignments[int(v[0])]=int(v[1])//8
                if item.startswith('f64:') and item.split(':')[1]!='64':raise Unsupported('non-host double layout')
                if item.startswith('a:'):self.struct_align=max(1,int(item.split(':')[1])//8)
    def describe(self,ty,seen=()):
        ty=ty.strip()
        if len(seen)>12:raise Unsupported('aggregate layout nesting limit')
        if ty.startswith('%'):
            if ty not in self.names or ty in seen:raise Unsupported('opaque/recursive aggregate layout')
            return self.describe(self.names[ty],seen+(ty,))
        if ty=='ptr':return {'kind':'scalar','size':8,'align':8,'type':ty}
        if ty=='double':return {'kind':'scalar','size':8,'align':8,'type':ty}
        m=re.fullmatch(r'i(\d+)',ty)
        if m:
            bits=int(m[1])
            if not 1<=bits<=128:raise Unsupported('integer layout width')
            candidates=sorted(k for k in self.alignments if k>=bits);align=self.alignments[candidates[0] if candidates else max(self.alignments)]
            size=((bits+7)//8+align-1)//align*align
            return {'kind':'scalar','size':size,'align':align,'type':ty}
        m=re.fullmatch(r'\[(\d+) x (.+)\]',ty)
        if m:
            count=int(m[1]);element=self.describe(m[2],seen)
            if not 1<=count<=4096:raise Unsupported('array layout extent')
            return {'kind':'array','size':count*element['size'],'align':element['align'],'count':count,'element':element,'type':ty}
        if ty.startswith('{') and ty.endswith('}'):
            inner = ty[1:-1].strip()
            if not inner:
                return {'kind':'struct','size':0,'align':1,'fields':[],'type':ty}
            fields=[];offset=0;alignment=self.struct_align
            for part in split_args(inner):
                field=self.describe(part,seen);a=field['align'];offset=(offset+a-1)//a*a;fields.append((offset,field));offset+=field['size'];alignment=max(alignment,a)
            return {'kind':'struct','size':(offset+alignment-1)//alignment*alignment,'align':alignment,'fields':fields,'type':ty}
        raise Unsupported('unsupported aggregate layout: '+ty)
    def supported(self,ty):
        if not self.layout:raise Unsupported('aggregate memory requires explicit LLVM DataLayout')
        value=self.describe(ty)
        if not 1<=value['size']<=2048:raise Unsupported('aggregate stack budget 1..2048 bytes')
        return value
