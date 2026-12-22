"""Summarize segmented order by induction, then substitute at checked call
sites. No equality axiom is introduced for a callee of unknown provenance.
"""
from .decision_ir import *
from .token_fold import prove,params,types,capture
from .extract import _mask_trivia

def walk(n):
    yield n
    for ch in children(n):yield from walk(ch)

class Sequence:
    def __init__(self,key):self.key=key
class Operator:
    def __init__(self):self.byte=z.Ints('operator_first operator_second')

def record(ctx,ct,rt):
    shape=re.findall(r'typedef\s+struct(?:\s+\w+)?\s*\{([^{}]+)\}\s*'+ct+r'\s*;',ctx.unit)
    require(len(shape)==1,'ambiguous C record')
    fields={}
    for part in shape[0].strip().rstrip(';').split(';'):
        ty,name=capture(r'\s*(int\s+|char\s*\*\s*)(\w+)\s*',part)
        fields[name]='text' if '*' in ty else 'int'
    if rt:
        shapes=[]
        for file in (ctx.roots['rust']/'src').rglob('*.rs'):
            shapes.extend(re.findall(r'\bstruct\s+'+rt+r'\s*\{([^{}]+)\}',_mask_trivia(file.read_text())))
        require(len(shapes)==1,'ambiguous Rust state')
        mapped={}
        for decl in shapes[0].strip().rstrip(',').split(','):
            name,ty=capture(r'\s*(?:pub\s+)?(\w+)\s*:\s*(i32|Option<String>)\s*',decl)
            mapped[name]='text' if ty.startswith('Option') else 'int'
        require(fields==mapped,'inconsistent field types')
    return fields

class Decisions(Decision):
    def __init__(self,src,lang,ct,rt,record_fields):
        super().__init__();self.src=src;self.lang=lang;self.stack=[]
        self.ct=ct;self.rt=rt;self.record_fields=record_fields
        self.leaves=[];self.cache={};self.trace=[]
        self.const={}
        if lang=='c':
            for enum in src.c.get('enum_types',{}).values():
                for x in enum:self.const[x['name']]=z.IntVal(x['value'])
    def arms(self,n,e):
        require(self.lang=='rust','Rust patterns')
        v=self.expr(at(n,'value'),e)
        cases=match_arms(n)
        require(cases[-1][0]=='_','missing fallback')
        result=self.run([cases[-1][1]],e)
        for key,node in cases[-2::-1]:
            ch,=capture(r"Some\((b'.')\)",key)
            result=ite(v==val(ch),self.run([node],e),result)
        return result
    def intrinsic(self,n,e):
        s=norm(n)
        m=re.fullmatch(r'(\w+)\.as_deref\(\)',s)
        if n.type=='call_expression' and self.lang=='rust':
            func=at(n,'function')
            if func.type=='field_expression' and txt(at(func,'field'))=='as_deref' and not children(at(n,'arguments')):
                value=self.expr(at(func,'value'),e)
                require(isinstance(value,Sequence),'unsafe projection')
                return value
            m=re.fullmatch(r'(\w+)\.as_bytes\(\)\.get\(([01])\)\.copied\(\)',s)
        elif self.lang=='c':m=re.fullmatch(r'(\w+)\[([01])\]',s)
        else:m=None
        if m and len(m.groups())==2 and isinstance(e[m[1]],Operator):return e[m[1]].byte[int(m[2])]
        raise ValueError('unsupported intrinsic '+s[:70])
    def call(self,name,args,e):
        if name=='Some' and self.lang=='rust':
            require(len(args)==1 and z.is_int_value(args[0]) and 0<args[0].as_long()<128,'operator constant')
            return args[0]
        if '::' in name:
            path,name=name.rsplit('::',1)
            require(path.isidentifier() and self.src.get('rust',name)[0]['file']=='src/'+path+'.rs','module reference')
        return self.interpret(self.src.get(self.lang,name),args)
    def interpret(self,pair,args):
        f,block=pair;name=f['name']
        require(not f['receiver'] and not f['scope_kinds'] and len(args)==len(f['params']) and name not in self.stack and len(self.stack)<30,'incompatible call')
        def abi(q):
            if isinstance(q,Sequence):return ('char *','Option<&str>')
            if isinstance(q,Operator):return ('const char *','&str')
            if type(q)==dict:return (self.ct,'&'+str(self.rt))
            require(z.is_int(q),'unsupported argument type')
            return ('int','i32')
        require(types(f)==[abi(q)[int(self.lang=='rust')] for q in args],'type mismatch at '+name)
        require(f['return_type'] in (['int'] if self.lang=='c' else ['i32','bool']),'unsupported return')
        if any(isinstance(v,Sequence) for v in args):
            require(len(args)==2 and all(isinstance(v,Sequence) for v in args),'incompatible token call')
            key=tuple(q.key for q in args)
            self.leaves.append((pair,key))
            # The abstract result can have any sign. Linking requires a separate
            # induction certificate for both implementations on these arguments.
            return z.Int('order_'+'_'.join(key))
        cache=(name,tuple(id(q) if isinstance(q,(dict,Operator)) else q.sexpr() for q in args))
        if cache in self.cache:return self.cache[cache]
        self.stack.append(name)
        env=dict(self.const);env.update(dict(zip(params(f),args)))
        for x in walk(block):
            if x.type=='assignment_expression':
                require(x.parent.type in ('expression_statement','parenthesized_expression') and
                  x.parent.parent.type in ('compound_statement','if_statement','binary_expression'),'unsupported assignment effect')
            if x.type=='conditional_expression':
                require(not any(y.type=='assignment_expression' for y in walk(x)),'side effect in conditional')
        v=self.run(children(block),env)
        self.stack.pop()
        require(z.is_bool(v) or z.is_int(v),'unsupported result')
        self.cache[cache]=integer(v)
        self.trace.append([name,hashlib.sha256(integer(v).sexpr().encode()).hexdigest()])
        return self.cache[cache]

import hashlib
def derive(ctx,m):
    form=m['form']
    c,r=ctx.target('c'),ctx.target('rust')
    left,right=types(c[0]),types(r[0]);goals={}
    ct=rt=None;fields={}
    if form!='token_order':
        ct=left[0];rt=right[0].removeprefix('&') if form=='record_decision' else None
        fields=record(ctx,ct,rt)
    pre=[];ops=[]
    def pair(i):
        rec={}
        for k,t in fields.items():
            ident='arg'+str(i)+'_'+k
            if t=='text':rec[k]=Sequence(ident)
            else:
                x=z.Int(ident);pre.extend([x>=-2**31,x<2**31]);rec[k]=x
        return rec
    args=[pair(i) for i in range(2)] if fields else [Sequence('left'),Sequence('right')]
    if len(left)==3:
        op=Operator();args.append(op)
        # Equality to ASCII constants is insensitive to signed C char. A missing
        # second byte in Rust corresponds to the C string terminator.
        a,b=op.byte;pre.extend((a>=1,a<=255,b>=0,b<=255))
        # Rust's absent second byte is represented by 0. Only nonzero
        # ASCII byte equality may observe this encoding or C signed char.
        for _,q in (c,r):
            for node in walk(q):
                if node.type=='binary_expression':
                    require(txt(at(node,'operator')) in ('==','!='),'selector comparison outside supported fragment')
        ops.append('Nonempty NUL-free UTF-8 selector. C reads the first two bytes including the terminator for one-byte inputs.')
    ce=Decisions(ctx,'c',ct,rt,fields);re_=Decisions(ctx,'rust',ct,rt,fields)
    vc=ce.interpret(c,args)
    require(ce.leaves,'missing comparison dependency')
    leaf,ids=ce.leaves[0]
    require(len(set(ids))==2 and ids[0]!=ids[1] and all(x[0][0]['name']==leaf[0]['name'] and x[1]==ids for x in ce.leaves),'ambiguous operand relation')
    if fields:require(ids[0].startswith('arg0_') and ids[1]=='arg1_'+ids[0][5:],'field pairing')
    rargs=[Sequence(k) for k in ids] if form=='project_order' else args
    vr=re_.interpret(r,rargs)
    require(re_.leaves,'unresolved ordering dependency')
    other=re_.leaves[0][0]
    require(all(x[0][0]['name']==other[0]['name'] and x[1]==ids for x in re_.leaves),'unmatched text projection')
    proof=prove(ctx,leaf,other,goals)
    outcome=z.Int('order_'+'_'.join(ids))
    pre.extend([outcome>=-1,outcome<=1])
    domain=z.And(*pre)
    goals['domain']=domain
    # Pure grammar: no stores or external calls except the internal token
    # operations. Safety obligations cover every materialized view and index.
    goals['memory-safety']=z.Or(goals['suffix-rank'],goals['prefix-bounds'],goals['null-safety'])
    goals['query']=z.And(domain,vc!=vr)
    if m['form']=='token_order':goals['query']=z.Or(goals['option-entry'],goals['token-step'])
    if m['form']=='project_order':goals['query']=z.Or(goals['query'],goals['token-step'])
    return dict(inputs='All signed i32 field values and optional NUL-free UTF-8 paired with nullable terminated C strings, lengths representable by C int. '+ ' '.join(ops),
        observations='Exact integer or predicate result, termination and unchanged caller records and referenced bytes. Standard-library errno and allocator internals are outside this result. No pointer escape.',
        record=fields,projection=list(ids),induction=proof,
        checked_calls={'c':ce.trace,'rust':re_.trace},summary='Checked by rederivation of every reachable callee with shared abstract arguments and induction on strict suffixes.'),goals

