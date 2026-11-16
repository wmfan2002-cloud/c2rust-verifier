"""Bounded disjoint allocation semantics with final-memory observations.

No address-to-integer conversion, pointer escape, uninitialized reads, heap
allocation, I/O, global state or unchecked calls. Each path owns a separate
memory snapshot, including bounded temporary stack allocations.
"""
import re
from dataclasses import dataclass
from cvc5 import Kind as K
try:
    from .verify_ir import Engine, Unsupported, split_args
except ImportError:
    from verify_ir import Engine, Unsupported, split_args

@dataclass(frozen=True)
class Pointer:
    allocation: int
    offset: object

@dataclass(frozen=True)
class OverflowResult:
    integer_type: str
    value: object
    overflow: object

class MemoryEngine(Engine):
    def __init__(self, allocations, timeout=30000, loop_bound=16):
        super().__init__(timeout)
        self.allocations=allocations; self.initial=[]; self.flat_types=[]
        self.loop_bound=loop_bound; self.pointer_attrs=[]
        self.lifetime_allocas=set()
    def bv(self,n,w=64):return self.s.mkBitVector(w,n % (1<<w))
    def lifetime_marker(self,line):
        # Recognize only modeled pointer attributes. Both attributes are
        # already satisfied by a direct modeled alloca; no new alias, extent,
        # liveness or initializedness facts are imported from them.
        line=line.split(';')[0].strip()
        if not re.match(r'(?:tail )?call void @llvm\.lifetime\.',line):return None
        line=self.clean(line)
        marker=re.fullmatch(r'(?:tail )?call void @llvm\.lifetime\.(start|end)\.p0\((?:i64 (-?\d+), )?ptr (?:(?:noundef|nonnull) )*(%[-\w.$]+)\)(?: #\d+)?',line)
        return marker.groups() if marker else None
    def execute(self,ir,name,initialize=False):
        # Initial liveness of an alloca with lifetime markers differs from an
        # unmarked alloca. Match only the selected function, not other bodies.
        match=re.search(r'^define [^\n]*@'+re.escape(name)+r'\([^\n]*\)[^\n]*\{\n(.*?)^\}',ir,re.M|re.S)
        body=match.group(1) if match else ''
        try:
            from .layout_ir import Layout
        except ImportError:
            from layout_ir import Layout
        self.layout=Layout(ir)
        if re.search(r'"(?:no-nans-fp-math|no-infs-fp-math|unsafe-fp-math)"="true"',ir):raise Unsupported('uncontracted fast-math assumptions')
        for mode in re.findall(r'"denormal-fp-math(?:-f32)?"="([^"]+)"',ir):
            if any(part!='ieee' for part in mode.split(',')):raise Unsupported('non-IEEE denormal mode')
        self.constant_regions=self.parse_constants(ir,body)
        self.range_metadata={m[1]:m[2] for m in re.finditer(r'^!(\d+) = !\{([^\n]*)\}$',ir,re.M)}
        self.lifetime_allocas={marker[2] for line in self.body_lines(body) if (marker:=self.lifetime_marker(line)) is not None}
        return super().execute(ir,name,initialize)
    def body_lines(self,body):
        lines=[];pending=None
        for raw in body.splitlines():
            line=raw.split(';')[0].strip()
            if pending is not None:
                pending+=' '+line
                if ']' in line:
                    lines.append(pending);pending=None
            elif line.startswith('switch ') and '[' in line and ']' not in line:pending=line
            else:lines.append(line)
        if pending is not None:raise Unsupported('unterminated switch case list')
        return lines
    def terminator(self,line,env):
        if not line.startswith('switch '):return None
        # Every integer value follows exactly one edge; use the original source
        # block as predecessor, preserving phi semantics in destination blocks.
        line=re.sub(r',\s*!(?:prof|unpredictable|dbg|llvm\.loop)\s*!\d+','',line)
        m=re.fullmatch(r'switch (i(?:8|16|32|64|128)) ([^,]+), label %([-\w.$]+)\s*\[(.*)\]',line)
        if not m:raise Unsupported('unsupported switch syntax: '+line)
        ty,operand,default,cases=m.groups();value=self.const(ty,operand,env)
        edges=[];conditions=[];seen=set();rest=cases
        while rest.strip():
            case=re.match(r'\s*(i\d+) (-?\d+), label %([-\w.$]+)(?=\s|$)',rest)
            if not case or case.group(1)!=ty:raise Unsupported('unsupported switch case list')
            _,number,target=case.groups();bits=int(number)%(1<<int(ty[1:]))
            if bits in seen:raise Unsupported('duplicate switch case value')
            seen.add(bits);condition=self.t(K.EQUAL,value,self.bv(bits,int(ty[1:])))
            edges.append((target,condition));conditions.append(condition);rest=rest[case.end():]
            if len(edges)>256:raise Unsupported('switch case budget exceeded')
        edges.append((default,self.t(K.NOT,self.disjunction(conditions))))
        return edges
    def parse_parameter(self,arg):
        if not arg.startswith('ptr '):return super().parse_parameter(arg)
        m=re.fullmatch(r'ptr\s+((?:(?:noundef|nocapture|readonly|writeonly|readnone|noalias|nonnull|captures\((?:none|address_is_null|address|read_provenance|address, read_provenance)\)|align \d+|dereferenceable\(\d+\)|initializes\(\(\d+, \d+\)\))\s+)*)(%[-\w.$]+)',arg)
        if not m:raise Unsupported('unsupported memory pointer attributes: '+arg)
        if not self.allocations:raise Unsupported('pointer parameter requires an explicit allocation contract')
        index=len(self.pointer_attrs)
        # execute parses the two functions consecutively; normalize per signature.
        index%=len(self.allocations)
        attrs=m.group(1);size=self.allocations[index]['bytes']
        if any(int(x)>size for x in re.findall(r'dereferenceable\((\d+)\)',attrs)):raise Unsupported('pointer extent attribute exceeds contract')
        if any(int(x) not in [1,2,4,8,16] for x in re.findall(r'align (\d+)',attrs)):raise Unsupported('pointer alignment exceeds contract')
        for lo,hi in re.findall(r'initializes\(\((\d+), (\d+)\)\)',attrs):
            if not 0<=int(lo)<int(hi)<=size:raise Unsupported('initializes range exceeds contract')
        self.pointer_attrs.append(attrs)
        return 'ptr',m.group(2)
    def input(self,ty,index):
        if ty!='ptr':
            self.flat_types.append(ty)
            return super().input(ty,index)
        aid=len(self.initial)
        if aid>=len(self.allocations):raise Unsupported('allocation count mismatch')
        data=[]
        for j in range(self.allocations[aid]['bytes']):
            term=self.s.mkConst(self.sort('i8'),f'buffer{aid}_byte{j}')
            self.inputs.append(term);self.flat_types.append('i8');data.append(term)
        self.initial.append(data);value=Pointer(aid,self.bv(0))
        self.input_types.append('ptr');self.values.append(value)
        return value
    def initial_state(self,env):
        if len(self.initial)!=len(self.allocations):raise Unsupported('allocation signature mismatch')
        self.active_attrs=self.pointer_attrs[-len(self.allocations):]
        initialized=[]
        for i,attrs in enumerate(self.active_attrs):
            ranges=[(int(lo),int(hi)) for lo,hi in re.findall(r'initializes\(\((\d+), (\d+)\)\)',attrs)]
            initialized.append([self.false if any(lo<=j<hi for lo,hi in ranges) else self.true for j in range(self.allocations[i]['bytes'])])
        state={**env,'__memory__':[list(x) for x in self.initial],'__initialized__':initialized,
                '__regions__':[{**x,'alignment':16,'attrs':self.active_attrs[i],'stack':False} for i,x in enumerate(self.allocations)],
                '__live__':[self.true for x in self.allocations]}
        for symbol,data,alignment in self.constant_regions:
            aid=len(state['__regions__']);state[symbol]=Pointer(aid,self.bv(0))
            state['__regions__'].append({'bytes':len(data),'mutable':False,'alignment':alignment,'attrs':'readonly','stack':False})
            state['__memory__'].append([self.bv(x,8) for x in data])
            state['__initialized__'].append([self.true]*len(data));state['__live__'].append(self.true)
        return state
    def parse_constants(self,ir,body):
        """Immutable private integer tables only; no symbolic/global state."""
        used=set(re.findall(r'@[-\w.$]+',body));values=[];total=0
        for line in ir.splitlines():
            if not line.startswith('@') or line.split(' ',1)[0] not in used:continue
            m=re.fullmatch(r'(@[-\w.$]+) = (?:private|internal) (?:(?:unnamed_addr|local_unnamed_addr) )?constant (i(?:8|16|32|64)|\[\d+ x i(?:8|16|32|64)\]) (.+), align (\d+)',line)
            if not m:continue # Unsupported globals remain inaccessible.
            symbol,ty,literal,align=m.groups();align=int(align)
            array=re.fullmatch(r'\[(\d+) x (i\d+)\]',ty)
            count,element=(int(array[1]),array[2]) if array else (1,ty)
            width=int(element[1:])//8;size=count*width
            if not 0<size<=4096 or total+size>4096 or align not in [1,2,4,8,16]:continue
            if literal=='zeroinitializer':data=bytes(size)
            elif array and element=='i8' and re.fullmatch(r'c"(?:[^"\\]|\\[0-9A-Fa-f]{2})*"',literal):
                parts=re.findall(r'\\([0-9A-Fa-f]{2})|([^\\])',literal[2:-1])
                if any(b and ord(b)>127 for a,b in parts):continue
                data=bytes(int(a,16) if a else ord(b) for a,b in parts)
            else:
                lanes=split_args(literal[1:-1]) if array and literal.startswith('[') and literal.endswith(']') else [element+' '+literal] if not array else []
                if len(lanes)!=count:continue
                matches=[re.fullmatch(re.escape(element)+r' (-?\d+)',lane) for lane in lanes]
                if not all(matches):continue
                data=b''.join((int(x[1])%(1<<(width*8))).to_bytes(width,'little') for x in matches)
            if len(data)!=size:raise Unsupported('immutable constant length mismatch')
            total+=size;values.append((symbol,data,align))
        return values

    def copy_state(self,state):
        return {**state,'__memory__':[list(x) for x in state['__memory__']],'__initialized__':[list(x) for x in state['__initialized__']],
                '__regions__':list(state['__regions__']),'__live__':list(state['__live__'])}
    def return_obligation(self,state):
        # Only caller-visible bytes must be initialized on return. Unread stack
        # padding is allowed; every load checks its own shadow initializedness.
        return self.conjunction([x for group in state['__initialized__'][:len(self.allocations)] for x in group])
    def returned(self,value,state):
        if value.getSort().isBoolean():value=self.t(K.ITE,value,self.bv(1,8),self.bv(0,8))
        terms=[value]+[x for data in state['__memory__'][:len(self.allocations)] for x in data]
        return terms[0] if len(terms)==1 else self.t(K.BITVECTOR_CONCAT,*terms)
    def pointer(self,p,env):
        value=env.get(p)
        if not isinstance(value,Pointer):raise Unsupported('access outside declared allocations: '+p)
        return value
    def access(self,p,width,align,env=None):
        region=(env['__regions__'] if env is not None else self.allocations)[p.allocation]
        size=region['bytes']
        if align not in [1,2,4,8,16,32,64,128]:raise Unsupported('unsupported memory alignment')
        if width>size or align>region.get('alignment',16):return self.false
        live=env['__live__'][p.allocation] if env is not None else self.true
        return self.t(K.AND,live,self.t(K.BITVECTOR_ULE,p.offset,self.bv(size-width)),self.t(K.EQUAL,self.t(K.BITVECTOR_UREM,p.offset,self.bv(align)),self.bv(0)))
    def read_safe(self,p,width,env):
        if 'readnone' in env['__regions__'][p.allocation]['attrs']:return self.false
        constant=self.s.simplify(p.offset)
        if constant.isBitVectorValue():
            start=int(constant.getBitVectorValue(10))
            if start+width>len(env['__initialized__'][p.allocation]):return self.false
            return self.conjunction(env['__initialized__'][p.allocation][start:start+width])
        guards=[]
        for j,initialized in enumerate(env['__initialized__'][p.allocation]):
            touched=self.disjunction([self.t(K.EQUAL,p.offset,self.bv(j-k)) for k in range(width)])
            guards.append(self.t(K.OR,self.t(K.NOT,touched),initialized))
        return self.conjunction(guards)
    def read(self,p,width,env):
        data=env['__memory__'][p.allocation];value=self.bv(0,width*8)
        constant=self.s.simplify(p.offset)
        if constant.isBitVectorValue():
            start=int(constant.getBitVectorValue(10));chunk=data[start:start+width]
            if len(chunk)!=width:return value
            return chunk[0] if width==1 else self.t(K.BITVECTOR_CONCAT,*reversed(chunk))
        for j in reversed(range(len(data)-width+1)):
            chunk=data[j] if width==1 else self.t(K.BITVECTOR_CONCAT,*reversed(data[j:j+width]))
            value=self.t(K.ITE,self.t(K.EQUAL,p.offset,self.bv(j)),chunk,value)
        return value
    def write(self,p,value,width,env):
        data=env['__memory__'][p.allocation]
        constant=self.s.simplify(p.offset)
        if constant.isBitVectorValue():
            start=int(constant.getBitVectorValue(10))
            if start+width>len(data):return self.false
            for k in range(width):
                data[start+k]=value if width==1 else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,8*k+7,8*k),value)
                env['__initialized__'][p.allocation][start+k]=self.true
            region=env['__regions__'][p.allocation]
            return self.true if region['mutable'] and not any(x in region['attrs'] for x in ['readonly','readnone']) else self.false
        for j in range(len(data)):
            term=data[j]
            for k in range(width):
                byte=value if width==1 else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,8*k+7,8*k),value)
                term=self.t(K.ITE,self.t(K.EQUAL,p.offset,self.bv(j-k)),byte,term)
            data[j]=term
            touched=self.disjunction([self.t(K.EQUAL,p.offset,self.bv(j-k)) for k in range(width)])
            env['__initialized__'][p.allocation][j]=self.t(K.OR,env['__initialized__'][p.allocation][j],touched)
        region=env['__regions__'][p.allocation]
        return self.true if region['mutable'] and not any(x in region['attrs'] for x in ['readonly','readnone']) else self.false
    def clean(self,line):
        line=re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef|llvm\.loop)\s*!\d+','',line).strip()
        if '!' in line:raise Unsupported('unsupported memory metadata: '+line)
        return line
    def statement(self,line,env):
        if re.match(r'%[-\w.$]+ = load ',line) and ', !range !' in line:return None
        # This marker only declares an optimization alias scope. No alias facts
        # are imported: all accesses still use the explicit allocation model.
        if re.fullmatch(r'(?:tail )?call void @llvm\.experimental\.noalias\.scope\.decl\(metadata !\d+\)(?: #\d+)?',line):return self.true
        line=self.clean(line)
        m=re.fullmatch(r'(%[-\w.$]+) = alloca (i8|i16|i32|i64|i128|%[-\w.$]+|\[\d+ x i(?:8|16|32|64|128)\])(?:, i(?:32|64) (\d+))?, align (\d+)',line)
        if m:
            symbol,ty,count,alignment=m.groups();alignment=int(alignment)
            array=re.fullmatch(r'\[(\d+) x i(\d+)\]',ty)
            size=(self.layout.supported(ty)['size'] if ty.startswith('%') else (int(array.group(1))*int(array.group(2))//8 if array else int(ty[1:])//8))*int(count or 1)
            if alignment not in [1,2,4,8,16,32,64,128] or not 0<size<=2048:raise Unsupported('stack allocation requires 1..2048 constant bytes and bounded power-of-two alignment')
            if sum(x['bytes'] for x in env['__regions__'])+size>4096:raise Unsupported('bounded stack memory budget exceeded')
            aid=len(env['__regions__']);env[symbol]=Pointer(aid,self.bv(0))
            env['__regions__'].append({'bytes':size,'mutable':True,'alignment':alignment,'attrs':'','stack':True,'origin':symbol})
            # Terms for unread bytes have arbitrary values, but cannot affect a
            # successful proof: loads require initializedness for every byte.
            env['__memory__'].append([self.bv(0,8) for _ in range(size)])
            env['__initialized__'].append([self.false for _ in range(size)])
            env['__live__'].append(self.false if symbol in self.lifetime_allocas else self.true)
            return self.true
        marker=self.lifetime_marker(line)
        if marker is not None:
            action,size,symbol=marker;p=self.pointer(symbol,env);region=env['__regions__'][p.allocation]
            if not region['stack'] or symbol!=region['origin'] or size is not None and int(size) not in {-1,region['bytes']}:raise Unsupported('lifetime marker requires the complete direct stack allocation')
            if action=='start':
                env['__initialized__'][p.allocation]=[self.false for _ in range(region['bytes'])]
                env['__live__'][p.allocation]=self.true
            else:env['__live__'][p.allocation]=self.false
            return self.t(K.EQUAL,p.offset,self.bv(0))
        m=re.fullmatch(r'store <(\d+) x (i8|i16|i32|i64|i128)> (zeroinitializer|<.*>), ptr ([%@][-\w.$]+), align (\d+)',line)
        if m:
            count,ty,literal,p,alignment=m.groups();count=int(count);bits=int(ty[1:]);width=count*bits//8
            if not 0<width<=128:raise Unsupported('constant vector store exceeds bounded byte width')
            if literal=='zeroinitializer':value=self.bv(0,width*8)
            else:
                lanes=split_args(literal[1:-1])
                if len(lanes)!=count:raise Unsupported('constant vector lane count mismatch')
                values=[]
                for lane in lanes:
                    element=re.fullmatch(re.escape(ty)+r' (-?\d+)',lane)
                    if not element:raise Unsupported('vector stores require initialized integer constant lanes')
                    values.append(self.const(ty,element.group(1),env))
                # Little-endian lane order: lane zero occupies the first bytes.
                value=values[0] if count==1 else self.t(K.BITVECTOR_CONCAT,*reversed(values))
            p=self.pointer(p,env)
            return self.t(K.AND,self.access(p,width,int(alignment),env),self.write(p,value,width,env))
        m=re.fullmatch(r'store (i8|i16|i24|i32|i40|i48|i56|i64|i72|i80|i88|i96|i104|i112|i120|i128) ([^,]+), ptr ([%@][-\w.$]+), align (\d+)',line)
        if m:
            ty,value,p,alignment=m.groups();width=int(ty[1:])//8;p=self.pointer(p,env)
            return self.t(K.AND,self.access(p,width,int(alignment),env),self.write(p,self.const(ty,value,env),width,env))
        m=re.fullmatch(r'(?:tail )?call void @llvm\.assume\(i1 ([^)]+)\)(?: #\d+)?',line)
        if m:return self.const('i1',m.group(1),env)
        m=re.fullmatch(r'(?:tail )?call void @llvm\.(memcpy|memmove|memset)\.[\w.]+\((.*)\)(?: #\d+)?',line)
        if m:
            name,args=m.groups();args=split_args(args)
            if len(args)!=4 or args[3] not in {'i1 false','i1 noundef false'}:raise Unsupported('unsupported/volatile memory intrinsic')
            count=re.fullmatch(r'i(?:32|64) (?:noundef )?(\d+)',args[2])
            if not count or int(count.group(1))>2048:raise Unsupported('memory intrinsic requires bounded constant length')
            n=int(count.group(1))
            def ptr_arg(arg):
                am=re.fullmatch(r'ptr (?:(?:noundef|nonnull|noalias|align \d+|dereferenceable\(\d+\)) )*([%@][-\w.$]+)',arg)
                if not am:raise Unsupported('memory intrinsic pointer syntax')
                p=self.pointer(am.group(1),env);ok=self.access(p,n,1,env)
                for alignment in re.findall(r'align (\d+)',arg):ok=self.t(K.AND,ok,self.access(p,0,int(alignment),env))
                for extent in re.findall(r'dereferenceable\((\d+)\)',arg):ok=self.t(K.AND,ok,self.access(p,int(extent),1,env))
                return p,ok
            dest,ok=ptr_arg(args[0])
            if name=='memset':
                am=re.fullmatch(r'i8 (?:noundef )?(.+)',args[1])
                if not am:raise Unsupported('memory fill value syntax')
                vals=[self.const('i8',am.group(1),env)]*n
            else:
                src,valid=ptr_arg(args[1]);ok=self.t(K.AND,ok,valid,self.read_safe(src,n,env))
                if name=='memcpy' and src.allocation==dest.allocation and n:
                    ok=self.t(K.AND,ok,self.t(K.OR,self.t(K.BITVECTOR_ULE,self.t(K.BITVECTOR_ADD,src.offset,self.bv(n)),dest.offset),self.t(K.BITVECTOR_ULE,self.t(K.BITVECTOR_ADD,dest.offset,self.bv(n)),src.offset)))
                # Snapshot before writes implements memmove overlap correctly.
                vals=[self.read(Pointer(src.allocation,self.t(K.BITVECTOR_ADD,src.offset,self.bv(j))),1,env) for j in range(n)]
            for j,value in enumerate(vals):ok=self.t(K.AND,ok,self.write(Pointer(dest.allocation,self.t(K.BITVECTOR_ADD,dest.offset,self.bv(j))),value,1,env))
            return ok
        return None
    def instruction(self,op,env):
        ranged=re.search(r', !range !(\d+)(?=,|$)',op)
        if ranged:
            base=op[:ranged.start()]+op[ranged.end():]
            if not base.startswith('load '):raise Unsupported('range metadata only modeled on integer loads')
            ty=re.match(r'load (i\d+),',base)
            if not ty:raise Unsupported('range metadata requires scalar integer load')
            ty=ty[1];width=int(ty[1:]);raw=self.range_metadata.get(ranged[1],'')
            bounds=[re.fullmatch(re.escape(ty)+r' (-?\d+)',x) for x in split_args(raw)]
            if not bounds or len(bounds)%2 or len(bounds)>64 or not all(bounds):raise Unsupported('invalid integer range metadata')
            value,ok=self.instruction(base,env);guards=[]
            for lo,hi in zip(bounds[::2],bounds[1::2]):
                lo,hi=int(lo[1])%(1<<width),int(hi[1])%(1<<width)
                if lo==hi:raise Unsupported('empty/full range metadata is invalid')
                ge=self.t(K.BITVECTOR_UGE,value,self.bv(lo,width));lt=self.t(K.BITVECTOR_ULT,value,self.bv(hi,width))
                guards.append(self.t(K.AND if lo<hi else K.OR,ge,lt))
            return value,self.t(K.AND,ok,self.disjunction(guards))
        op=self.clean(op)
        try:
            from .aggregate_ir import operation
        except ImportError:
            from aggregate_ir import operation
        aggregate=operation(self,op,env)
        if aggregate is not None:return aggregate
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) (%[-\w.$]+), ptr ([%@][-\w.$]+), (.+)',op)
        if m:
            flags,ty,symbol,indices=m.groups();p=self.pointer(symbol,env);desc=self.layout.supported(ty)
            items=split_args(indices)
            if not items or not re.fullmatch(r'i(?:32|64) 0',items[0]):raise Unsupported('record GEP requires zero outer index')
            offset=0
            for item in items[1:]:
                idx=re.fullmatch(r'i(?:32|64) (\d+)',item)
                if not idx:raise Unsupported('record GEP requires constant member indices')
                index=int(idx[1])
                if desc['kind']=='struct' and index<len(desc['fields']):delta,desc=desc['fields'][index]
                elif desc['kind']=='array' and index<desc['count']:delta=index*desc['element']['size'];desc=desc['element']
                else:raise Unsupported('record GEP index outside aggregate')
                offset+=delta
            start=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),p.offset)
            total=self.t(K.BITVECTOR_ADD,start,self.bv(offset,128))
            ok=self.t(K.BITVECTOR_ULE,total,self.bv(env['__regions__'][p.allocation]['bytes'],128))
            return Pointer(p.allocation,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),total)),ok
        m=re.fullmatch(r'bitcast i64 (%[-\w.$]+|-?\d+) to double',op)
        if m:return self.fp(self.const('i64',m[1],env)),self.true
        m=re.fullmatch(r'(?:tail )?call \{ (i(?:8|16|32|64|128)), i1 \} @llvm\.([us])(add|sub|mul)\.with\.overflow\.\1\(\1 (?:noundef )?([^,]+), \1 (?:noundef )?([^)]+)\)(?: #\d+)?',op)
        if m:
            ty,signed,name,av,bv=m.groups();width=int(ty[1:]);a=self.const(ty,av,env);b=self.const(ty,bv,env)
            kind={'add':K.BITVECTOR_ADD,'sub':K.BITVECTOR_SUB,'mul':K.BITVECTOR_MULT}[name]
            value=self.t(kind,a,b);ext=K.BITVECTOR_SIGN_EXTEND if signed=='s' else K.BITVECTOR_ZERO_EXTEND
            wide=lambda x:self.s.mkTerm(self.s.mkOp(ext,width),x)
            overflow=self.t(K.DISTINCT,self.t(kind,wide(a),wide(b)),wide(value))
            # Overflow intrinsics return a flag; overflow is valid behavior.
            return OverflowResult(ty,value,overflow),self.true
        m=re.fullmatch(r'extractvalue \{ (i(?:8|16|32|64|128)), i1 \} (%[-\w.$]+), ([01])',op)
        if m:
            ty,symbol,index=m.groups();value=env.get(symbol)
            if not isinstance(value,OverflowResult) or value.integer_type!=ty:raise Unsupported('extractvalue requires matching modeled overflow aggregate')
            return value.overflow if index=='1' else value.value,self.true
        # For a homogeneous array GEP the first index scales the whole array,
        # and the second scales an element. Re-express it as a byte GEP only
        # after computing both offsets at double pointer width.
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) \[(\d+) x (i8|i16|i32|i64|i128)\], ptr ([%@][-\w.$]+), (i32|i64) ([^,]+), (i32|i64) (.+)',op)
        if m:
            flags,count,ty,p,it,outer,jt,inner=m.groups();p=self.pointer(p,env)
            if not 0<int(count)<=256 or outer.strip()!='0':raise Unsupported('array GEP requires bounded array and zero outer index')
            def index(ty,value):return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,128-int(ty[1:])),self.const(ty,value,env))
            oi,ii=index(it,outer),index(jt,inner);size=int(ty[1:])//8
            delta=self.t(K.BITVECTOR_ADD,self.t(K.BITVECTOR_MULT,oi,self.bv(int(count)*size,128)),self.t(K.BITVECTOR_MULT,ii,self.bv(size,128)))
            total=self.t(K.BITVECTOR_ADD,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),p.offset),delta)
            ok=self.t(K.BITVECTOR_ULE,total,self.bv(env['__regions__'][p.allocation]['bytes'],128))
            # Negative/intermediate wrapping flag cases remain unsupported.
            if 'nuw' in flags:ok=self.t(K.AND,ok,self.t(K.BITVECTOR_SGE,oi,self.bv(0,128)),self.t(K.BITVECTOR_SGE,ii,self.bv(0,128)),self.t(K.BITVECTOR_ULE,delta,self.bv((1<<64)-1,128)))
            if 'nusw' in flags:
                low=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),delta)
                ok=self.t(K.AND,ok,self.t(K.EQUAL,delta,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,64),low)))
            return Pointer(p.allocation,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),total)),ok
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) (i8|i16|i32|i64|i128), ptr ([%@][-\w.$]+), (i32|i64) (.+)',op)
        if m:
            flags,ty,p,it,index=m.groups();p=self.pointer(p,env);delta=self.const(it,index,env)
            wide=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,128-int(it[1:])),delta)
            scaled=self.t(K.BITVECTOR_MULT,wide,self.bv(int(ty[1:])//8,128))
            start=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),p.offset)
            total=self.t(K.BITVECTOR_ADD,start,scaled)
            ok=self.t(K.BITVECTOR_ULE,total,self.bv(env['__regions__'][p.allocation]['bytes'],128))
            if 'nuw' in flags:ok=self.t(K.AND,ok,self.t(K.BITVECTOR_SGE,wide,self.bv(0,128)))
            if 'nusw' in flags:
                low=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),scaled)
                ok=self.t(K.AND,ok,self.t(K.EQUAL,scaled,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,64),low)))
            return Pointer(p.allocation,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),total)),ok
        m=re.fullmatch(r'load (double|i8|i16|i24|i32|i40|i48|i56|i64|i72|i80|i88|i96|i104|i112|i120|i128), ptr ([%@][-\w.$]+), align (\d+)',op)
        if m:
            ty,p,alignment=m.groups();p=self.pointer(p,env);width=8 if ty=='double' else int(ty[1:])//8
            value=self.read(p,width,env)
            return (self.fp(value) if ty=='double' else value),self.t(K.AND,self.access(p,width,int(alignment),env),self.read_safe(p,width,env))
        m=re.fullmatch(r'icmp (eq|ne|ult|ule|ugt|uge) ptr (%[-\w.$]+), (null|%[-\w.$]+)',op)
        if m:
            pred,a,b=m.groups();a=self.pointer(a,env)
            if b=='null' and pred in {'eq','ne'}:return (self.true if pred=='ne' else self.false),self.true
            b=self.pointer(b,env)
            if a.allocation!=b.allocation:raise Unsupported('cross-allocation pointer comparison requires address relation')
            kind={'eq':K.EQUAL,'ne':K.DISTINCT,'ult':K.BITVECTOR_ULT,'ule':K.BITVECTOR_ULE,'ugt':K.BITVECTOR_UGT,'uge':K.BITVECTOR_UGE}[pred]
            return self.t(kind,a.offset,b.offset),self.true
        m=re.fullmatch(r'select i1 ([^,]+), ptr (%[-\w.$]+), ptr (%[-\w.$]+)',op)
        if m:
            cond,a,b=m.groups();a=self.pointer(a,env);b=self.pointer(b,env)
            if a.allocation!=b.allocation:raise Unsupported('cross-allocation pointer select')
            return Pointer(a.allocation,self.t(K.ITE,self.const('i1',cond,env),a.offset,b.offset)),self.true
        return super().instruction(op,env)

def verify_memory(c_ir,r_ir,name,allocations,timeout,out,loop_bound=16,domain='all'):
    e=MemoryEngine(allocations,timeout,loop_bound);result={'status':'UNKNOWN','allocations':allocations,'loop_visit_bound':loop_bound}
    try:
        c,dc,cm=e.execute(c_ir,name,initialize=True);r,dr,rm=e.execute(r_ir,name)
        result.update(c=cm,rust=rm,input_types=e.input_types,flat_types=e.flat_types,cutoff_paths=len(e.cutoffs))
        pre=e.precondition(domain)
        e.s.push();e.s.assertFormula(pre);feasible=e.s.checkSat();e.s.pop()
        if not feasible.isSat():result['reason']='input contract feasibility not established';return result
        safety=e.t(K.AND,pre,e.t(K.NOT,e.t(K.AND,dc,dr)));e.dump_query(safety,out.parent/'memory-safety.smt2')
        e.s.push();e.s.assertFormula(safety);safe=e.s.checkSat()
        result['memory_safety_query']=str(safe)
        if safe.isSat():result['unsafe_input_bits']=[int(e.s.getValue(x).getBitVectorValue(10)) if x.getSort().isBitVector() else e.s.getValue(x).getBooleanValue() for x in e.inputs]
        e.s.pop()
        if not safe.isUnsat():
            result['reason']='memory/arithmetic safety or bounded termination not established for every declared input';return result
        if c.getSort()!=r.getSort():raise Unsupported('observation type mismatch')
        query=e.t(K.AND,pre,e.t(K.DISTINCT,c,r));e.dump_query(query,out);e.s.assertFormula(query);answer=e.s.checkSat();result['solver_result']=str(answer)
        if answer.isUnsat():result['status']='PROVED_SCOPED'
        elif answer.isSat():
            result.update(status='COUNTEREXAMPLE_MODEL',input_bits=[int(e.s.getValue(x).getBitVectorValue(10)) if x.getSort().isBitVector() else e.s.getValue(x).getBooleanValue() for x in e.inputs],c_result=str(e.s.getValue(c)),rust_result=str(e.s.getValue(r)))
        else:result['reason']='solver unknown'
    except Unsupported as exc:result['reason']=str(exc)
    return result
