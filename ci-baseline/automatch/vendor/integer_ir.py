"""Conservative integer semantics: poison-generating conditions are obligations.

Every executed condition must hold on the entire declared domain before any
proof/native replay. This can reject harmless deferred poison, never assume it.
"""
import re
from cvc5 import Kind as K

def extended(e, op, env):
    def bv(w,n): return e.s.mkBitVector(w,n % (1<<w))
    def ext(x,n,signed=False): return e.s.mkTerm(e.s.mkOp(K.BITVECTOR_SIGN_EXTEND if signed else K.BITVECTOR_ZERO_EXTEND,n),x)
    # LLVM LangRef: scmp/ucmp produce exactly -1, 0 or 1 in the return
    # type (at least i2); argument signedness selects the comparison.
    m=re.fullmatch(r'(?:tail )?call (?:noundef )?(?P<ret>i(?:2|8|16|32|64)) @llvm\.(?P<cmp>scmp|ucmp)\.(?P=ret)\.(?P<arg>i(?:1|8|16|32|64))\((?P=arg) (?P<a>[^,)]+), (?P=arg) (?P<b>[^,)]+)\)(?: #\d+)?',op)
    if m:
        ret,name,ty,av,bval=m.group('ret','cmp','arg','a','b')
        a,b=e.const(ty,av,env),e.const(ty,bval,env);w=int(ret[1:])
        lt=e.t(K.BITVECTOR_SLT if name=='scmp' else K.BITVECTOR_ULT,a,b)
        return e.t(K.ITE,lt,bv(w,-1),e.t(K.ITE,e.t(K.EQUAL,a,b),bv(w,0),bv(w,1))),e.true
    m=re.fullmatch(r'icmp samesign (eq|ne|ugt|uge|ult|ule|sgt|sge|slt|sle) (i\d+) ([^,]+), (.+)',op)
    if m:
        pred,ty,av,bval=m.groups();w=int(ty[1:])
        if w<2:return None
        a,b=e.const(ty,av,env),e.const(ty,bval,env)
        value,ok=e.instruction('icmp '+pred+' '+ty+' '+av+', '+bval,env)
        sign=lambda x:e.s.mkTerm(e.s.mkOp(K.BITVECTOR_EXTRACT,w-1,w-1),x)
        return value,e.t(K.AND,ok,e.t(K.EQUAL,sign(a),sign(b)))
    m=re.fullmatch(r'(add|sub|mul|shl|lshr|ashr|udiv|sdiv|urem|srem|or) ((?:(?:nuw|nsw|exact|disjoint) )*)(i\d+) ([^,]+), (.+)',op)
    if m:
        name,flags,ty,av,bv_=m.groups(); flags=flags.split(); w=int(ty[1:])
        if w<2:return None
        allowed={'add':{'nuw','nsw'},'sub':{'nuw','nsw'},'mul':{'nuw','nsw'},'shl':{'nuw','nsw'},'lshr':{'exact'},'ashr':{'exact'},'udiv':{'exact'},'sdiv':{'exact'},'urem':set(),'srem':set(),'or':{'disjoint'}}
        if len(set(flags))!=len(flags) or set(flags)-allowed[name]:return None
        a,b=e.const(ty,av,env),e.const(ty,bv_,env)
        kind={'add':K.BITVECTOR_ADD,'sub':K.BITVECTOR_SUB,'mul':K.BITVECTOR_MULT,'shl':K.BITVECTOR_SHL,'lshr':K.BITVECTOR_LSHR,'ashr':K.BITVECTOR_ASHR,'udiv':K.BITVECTOR_UDIV,'sdiv':K.BITVECTOR_SDIV,'urem':K.BITVECTOR_UREM,'srem':K.BITVECTOR_SREM,'or':K.BITVECTOR_OR}[name]
        value=e.t(kind,a,b); guards=[]
        if name in {'shl','lshr','ashr'}:guards.append(e.t(K.BITVECTOR_ULT,b,bv(w,w)))
        if name in {'udiv','sdiv','urem','srem'}:
            guards.append(e.t(K.DISTINCT,b,bv(w,0)))
            if name in {'sdiv','srem'}:guards.append(e.t(K.NOT,e.t(K.AND,e.t(K.EQUAL,a,bv(w,1<<(w-1))),e.t(K.EQUAL,b,bv(w,-1)))))
        for flag in flags:
            if flag in {'nsw','nuw'}:
                # Double width represents the mathematical result without loss.
                aw=ext(a,w,flag=='nsw'); bw=ext(b,w,flag=='nsw' and name!='shl')
                guards.append(e.t(K.EQUAL,e.t(kind,aw,bw),ext(value,w,flag=='nsw')))
            elif flag=='exact':
                if name in {'lshr','ashr'}:guards.append(e.t(K.EQUAL,e.t(K.BITVECTOR_SHL,value,b),a))
                else:guards.append(e.t(K.EQUAL,e.t(K.BITVECTOR_UREM if name=='udiv' else K.BITVECTOR_SREM,a,b),bv(w,0)))
            else:guards.append(e.t(K.EQUAL,e.t(K.BITVECTOR_AND,a,b),bv(w,0)))
        return value,e.conjunction(guards)
    m=re.fullmatch(r'trunc ((?:(?:nuw|nsw) )+)(i\d+) (.+) to (i\d+)',op)
    if m:
        flags,ty,av,dest=m.groups();flags=flags.split();old=int(ty[1:]);width=int(dest[1:])
        if len(flags)!=len(set(flags)) or not 1<width<old:return None
        a=e.const(ty,av,env);value=e.s.mkTerm(e.s.mkOp(K.BITVECTOR_EXTRACT,width-1,0),a)
        guards=[e.t(K.EQUAL,a,ext(value,old-width,flag=='nsw')) for flag in flags]
        return value,e.conjunction(guards)
    m=re.fullmatch(r'zext nneg (i\d+) (.+) to (i\d+)',op)
    if m:
        ty,av,dest=m.groups();w=int(ty[1:]);dw=int(dest[1:])
        if not 1<w<dw:return None
        a=e.const(ty,av,env)
        return ext(a,dw-w),e.t(K.BITVECTOR_SGE,a,bv(w,0))
    m=re.fullmatch(r'(?:tail )?call (?:noundef )?(i(?:8|16|32|64)) @llvm\.(ctpop|ctlz|cttz|abs)\.\1\(\1 ([^,)]+)(?:, i1 (true|false))?\)(?: #\d+)?',op)
    if m:
        ty,name,av,flag=m.groups();w=int(ty[1:]);a=e.const(ty,av,env)
        if (name=='ctpop')!=(flag is None):return None
        if name=='abs':
            result=e.t(K.ITE,e.t(K.BITVECTOR_SLT,a,bv(w,0)),e.t(K.BITVECTOR_NEG,a),a)
            return result,e.t(K.DISTINCT,a,bv(w,1<<(w-1))) if flag=='true' else e.true
        bits=[e.s.mkTerm(e.s.mkOp(K.BITVECTOR_EXTRACT,i,i),a) for i in range(w)]
        if name=='ctpop':
            vals=[ext(x,w-1) for x in bits];result=vals[0]
            for x in vals[1:]:result=e.t(K.BITVECTOR_ADD,result,x)
            return result,e.true
        result=bv(w,w)
        order=range(w) if name=='ctlz' else reversed(range(w))
        for i in order:result=e.t(K.ITE,e.t(K.EQUAL,bits[i],bv(1,1)),bv(w,w-1-i if name=='ctlz' else i),result)
        return result,e.t(K.DISTINCT,a,bv(w,0)) if flag=='true' else e.true
    return None
