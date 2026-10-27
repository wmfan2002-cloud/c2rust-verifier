"""Finite, read-only byte-buffer LLVM semantics. No writes or address observation.

Pointers denote offsets in one allocation. Every supported access must be safe
for every input in the declared finite domain; C undefined cases are not silently
excluded. This strict rule is intentional. No general heap model is claimed.
"""
import re
from dataclasses import dataclass
from cvc5 import Kind as K
try:
    from .verify_ir import Engine, Unsupported
except ImportError:
    from verify_ir import Engine, Unsupported

@dataclass
class Pointer:
    offset: object

class BufferEngine(Engine):
    def __init__(self, length, timeout=30000):
        super().__init__(timeout)
        self.length=length;self.bytes=[];self.flat_types=[]
    def parse_parameter(self,arg):
        if not arg.startswith('ptr '):return super().parse_parameter(arg)
        m=re.fullmatch(r'ptr\s+((?:(?:noundef|nocapture|readonly|readnone|noalias|nonnull|captures\((?:none|address_is_null)\))\s+)*)' 
                       r'(%[-\w.$]+)',arg)
        if not m:raise Unsupported('unsupported buffer pointer attributes: '+arg)
        return 'ptr',m.group(2)
    def input(self,ty,index):
        if ty!='ptr':
            self.flat_types.append(ty)
            return super().input(ty,index)
        if self.bytes or 'ptr' in self.input_types:raise Unsupported('multiple buffers require alias relations')
        for i in range(self.length):
            x=self.s.mkConst(self.sort('i8'),f'byte{i}')
            self.inputs.append(x);self.bytes.append(x);self.flat_types.append('i8')
        pointer=Pointer(self.s.mkBitVector(64,0))
        self.input_types.append('ptr');self.values.append(pointer)
        return pointer
    def statement(self,line,env):
        m=re.fullmatch(r'(?:tail )?call void @llvm\.assume\(i1 ([^)]+)\)(?: #[0-9]+)?',line)
        if m:
            # It becomes an all-input safety obligation, NOT an input filter.
            # The aggregate check fails if any feasible input violates it.
            return self.const('i1',m.group(1),env)
        return None
    def instruction(self,op,env):
        op=re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef)\s*!\d+','',op).strip()
        if '!' in op:raise Unsupported('unsupported buffer instruction metadata: '+op)
        m=re.fullmatch(r'icmp (eq|ne) ptr (%[-\w.$]+), null',op)
        if m:
            pred,p=m.groups()
            if not isinstance(env.get(p),Pointer):raise Unsupported('null comparison outside declared allocation')
            # The contract requires a nonnull live allocation. Prior GEP safety
            # obligations also apply to comparisons of derived pointers.
            return (self.false if pred=='eq' else self.true),self.true
        m=re.fullmatch(r'getelementptr(?: inbounds)?(?P<nuw> nuw)? (i8|i16|i32|i64), ptr (%[-\w.$]+), (i32|i64) (.+)',op)
        if m:
            nuw,ty,p,index_ty,index=m.groups();base=env.get(p)
            if not isinstance(base,Pointer):raise Unsupported('GEP outside declared allocation')
            delta=self.const(index_ty,index,env)
            if not delta.getSort().isBitVector():raise Unsupported('invalid GEP index')
            # Wider signed arithmetic prevents wraparound from making a bad
            # offset appear in bounds. Even non-inbounds GEPs are checked.
            wide=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,128-int(index_ty[1:])),delta)
            wide=self.t(K.BITVECTOR_MULT,wide,self.s.mkBitVector(128,int(ty[1:])//8))
            start=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),base.offset)
            total=self.t(K.BITVECTOR_ADD,start,wide)
            ok=self.t(K.BITVECTOR_ULE,total,self.s.mkBitVector(128,self.length))
            if nuw:ok=self.t(K.AND,ok,self.t(K.BITVECTOR_SGE,wide,self.s.mkBitVector(128,0)))
            return Pointer(self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),total)),ok
        m=re.fullmatch(r'load (i8|i16|i32|i64), ptr (%[-\w.$]+), align (\d+)',op)
        if m:
            ty,p,alignment=m.groups();pointer=env.get(p);width=int(ty[1:])//8;alignment=int(alignment)
            if not isinstance(pointer,Pointer):raise Unsupported('load outside declared allocation')
            if alignment not in [1,2,4,8,16]:raise Unsupported('buffer alignment exceeds contract')
            if self.length<width:return self.s.mkBitVector(width*8,0),self.false
            offset=pointer.offset
            ok=self.t(K.AND,self.t(K.BITVECTOR_ULE,offset,self.s.mkBitVector(64,self.length-width)),
                      self.t(K.EQUAL,self.t(K.BITVECTOR_UREM,offset,self.s.mkBitVector(64,alignment)),self.s.mkBitVector(64,0)))
            value=self.s.mkBitVector(width*8,0)
            for i in reversed(range(self.length-width+1)):
                chunk=self.bytes[i] if width==1 else self.t(K.BITVECTOR_CONCAT,*reversed(self.bytes[i:i+width]))
                value=self.t(K.ITE,self.t(K.EQUAL,offset,self.s.mkBitVector(64,i)),chunk,value)
            return value,ok
        return super().instruction(op,env)

def verify_buffer(c_ir,r_ir,name,length,timeout,out):
    e=BufferEngine(length,timeout)
    result={'status':'UNKNOWN','domain':'all byte values at the recorded fixed length','length':length}
    try:
        c,dc,cm=e.execute(c_ir,name,initialize=True);r,dr,rm=e.execute(r_ir,name)
        result.update(c=cm,rust=rm,input_types=e.input_types,flat_types=e.flat_types)
        # Both languages must be memory safe throughout the declared domain.
        safety=e.t(K.NOT,e.t(K.AND,dc,dr));e.dump_query(safety,out.parent/'memory-safety.smt2')
        e.s.push();e.s.assertFormula(safety);safe=e.s.checkSat();e.s.pop()
        result['memory_safety_query']=str(safe)
        if not safe.isUnsat():
            result['reason']='buffer access safety not established for all declared inputs';return result
        query=e.t(K.DISTINCT,c,r);e.dump_query(query,out);e.s.assertFormula(query);answer=e.s.checkSat()
        result['solver_result']=str(answer)
        if answer.isUnsat():result['status']='PROVED_SCOPED'
        elif answer.isSat():
            result['status']='COUNTEREXAMPLE_MODEL'
            result['input_bits']=[int(e.s.getValue(x).getBitVectorValue(10)) if x.getSort().isBitVector() else e.s.getValue(x).getBooleanValue() for x in e.inputs]
            result['c_result']=str(e.s.getValue(c));result['rust_result']=str(e.s.getValue(r))
        else:result['reason']='solver unknown'
    except Unsupported as exc:result['reason']=str(exc)
    return result
