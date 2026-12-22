"""Relate offset/width loops to half-open slice mutations.
Infer clip expressions, prove no integer wrap at intermediate operations
and compare the write seen by an arbitrary observer, including early exit.
"""
from .decision_ir import *
from .token_fold import params,types,capture,bind
from .sequence_proof import ctype,convert

class Bounds(Decision):
    def __init__(self):
        super().__init__();self.bad=[]
    def expr(self,n,e):
        n=un(n)
        if n.type=='type_cast_expression':
            require(norm(at(n,'type'))=='usize','narrow cast')
            return self.expr(at(n,'value'),e)
        if n.type=='binary_expression' and txt(at(n,'operator')) in ('-','+'):
            x,y=[self.expr(q,e) for q in children(n)]
            v=x-y if txt(at(n,'operator'))=='-' else x+y
            self.bad.append(z.Or(v<0,v>=2**32))
            return v
        if n.type=='call_expression':
            f=at(n,'function')
            a=self.expr(at(f,'value'),e);b=self.expr(one(at(n,'arguments')),e)
            op=norm(at(f,'field'));require(op in ('min','max'),'range primitive')
            return z.If(a<b if op=='min' else a>b,a,b)
        return super().expr(n,e)
def derive(src,m):
    c,cb=src.target('c');r,rb=src.target('rust')
    dest,parent,idx,lo,hi=params(c)
    out,base=params(r)
    require(types(c)[1].endswith(' *') and r['receiver']['type']=='&self','invalid owner')
    var,temps,*optional,loop=children(cb)
    i,width,pos=capture(r'uint32_t(\w+),(\w+),(\w+)=0;',norm(var))
    x,y=capture(r'uint32_t(\w+),(\w+);',norm(temps))
    require(loop.type=='for_statement' and norm(at(loop,'initializer'))==i+'=0' and norm(at(loop,'update'))==i+'++','counter loop')
    level,count=capture(i+'<'+parent+r'->(\w+)->(\w+)\['+idx+r'\]',norm(at(loop,'condition')))
    block=parent+'->'+level+'->'
    head,tail,early,late,clip,add,write=children(at(loop,'body'))
    ref=r'\['+idx+r'\]\['+i+r'\];'
    startfield,=capture(x+'='+block+r'(\w+)'+ref,norm(head))
    spanfield,=capture(y+'='+x+r'\+'+block+r'(\w+)'+ref,norm(tail))
    require(len({startfield,spanfield,count})==3 and len(optional)<=1,'array correspondence')
    if optional:require(norm(optional[0])=='if(!'+block+startfield+')return;','missing array guard')
    require(norm(early)=='if('+y+'<='+lo+')continue;' and norm(late)=='if('+x+'>='+hi+')break;','skip condition')
    require(clip.type=='if_statement' and norm(un(at(clip,'condition')))==x+'<'+lo and norm(add)==width+'+='+pos+';','clip branch')
    require(write.type=='for_statement' and norm(write).startswith('for(;'+pos+'<'+width+';'+pos+'++)'),'write iterator')
    q=norm(at(write,'body'))
    val=dest+'['+pos+']'
    l,h,a,b,j,t,k,n,limit=z.Ints('lower upper start end observer byte block_index count source_extent')
    bindend,validate,iteration,ok=children(rb)
    end,init=bind(bindend)
    require(norm(init)==base+'+'+out+'.len()asu32' and norm(ok)=='Ok(())','writable slice')
    guard=un(validate)
    require(guard.type=='if_expression' and norm(at(guard,'condition'))==end+'>self.size' and not at(guard,'alternative'),'bounds guard')
    it=un(iteration);require(it.type=='for_expression','Rust iteration')
    name=norm(at(it,'pattern'));vec,=capture(r'&self\.(\w+)',norm(at(it,'value')))
    definition,skip,*bounds,action=children(at(it,'body'))
    bend,rhs=bind(definition)
    field,size=capture(name+r'\.(\w+)\+'+name+r'\.(\w+)',norm(rhs))
    require(field!=size and norm(skip)=='if'+bend+'<='+base+'||'+name+'.'+field+'>='+end+'{continue;}','block fields or guard')
    rust=Bounds();renv={base:l,end:h,name:{field:a,size:b-a},bend:b}
    for st in bounds:
        target,value=bind(st);require(target not in renv and at(st,'type') is None,'unrecognized endpoint binding')
        renv[target]=rust.expr(value,renv)
    pat=out+r'\[(\w+)\.\.(\w+)\]'
    soft='tolower' in q
    if soft:
        marker,=capture(r'\{if\('+re.escape(val)+r"!=('[A-Za-z]')\)"+re.escape(val)+'=tolower\\('+re.escape(val)+r'\);\}',q)
        byte,u,v,skipch=capture(r'for(\w+)in&mut'+pat+r"\{if\*\1!=b('.')&&\1\.is_ascii_uppercase\(\)\{\*\1=\1\.to_ascii_lowercase\(\);\}\}",norm(action))
        cv=z.If(t==ord(marker[1]),t,convert(t,'lower','c'))
        rv=z.If(z.And(t!=ord(skipch[1]),t>=65,t<=90),t+32,t)
    else:
        literal,=capture(re.escape(val)+r"=('.');",q)
        u,v,ch=capture(pat+r"\.fill\(b('.')\);",norm(action))
        cv,rv=ord(literal[1]),ord(ch[1])
    pre=z.And(l>=0,l<=h,h<=limit,a>=0,a<=b,b<=limit,limit<2**32,k>=0,k<n,n<2**32,t>=0,t<=255,
        z.Or(t<=127,t==255) if soft else True)
    work=z.And(b>l,a<h)
    safety=[z.And(work,z.Or(*rust.bad,renv[u]<0,renv[v]>h-l,renv[u]>renv[v])),k+1>=2**32]
    mismatch=[]
    for branch,cond in [('consequence',a<l),('alternative',a>=l)]:
        env={x:a,y:b,lo:l,hi:h,pos:z.IntVal(0),width:None}
        calc=Bounds()
        for st in children(un(at(clip,branch))):
            op=un(st)
            require(op.type=='assignment_expression' and norm(at(op,'left')) in (pos,width,y),'clipping write')
            calc.expr(op,env)
        begin=env[pos];stop=begin+env[width]
        safety.append(z.And(work,cond,z.Or(*calc.bad,begin<0,stop>h-l,stop>=2**32,stop<begin)))
        cval=z.If(z.And(work,j>=begin,j<stop),cv,t)
        rval=z.If(z.And(work,j>=renv[u],j<renv[v]),rv,t)
        mismatch.append(z.And(cond,cval!=rval))
    other=z.Int('subsequent_start')
    return dict(inputs='Sorted nonwrapping u32 half-open intervals in the selected row, aligned parallel arrays paired with an immutable vector of blocks. An absent optional array denotes no blocks. Valid disjoint mutable destination of length upper minus lower within the addressable extent. '+(ctype(src) if soft else 'Any byte contents.'),
        observations='Every destination byte, including the frame outside an overlap. All other storage unchanged. Rust returns Ok on these valid calls. Equal effects at each step including overlapping intervals.',
        mapping=dict(c=[level,count,startfield,spanfield],rust=[vec,field,size]),rank='remaining blocks then remaining bytes in the clipped range',model='ctype_defined_only' if soft else 'interval_update'),{
         'domain':pre,'domain-first':z.And(pre,a<l,b>l),'domain-last':z.And(pre,a>=l,a<h,b>h),
         'domain-skip':z.And(pre,a>=h),'domain-touch':z.And(pre,work,l<h,b>a),
         'ordered-break':z.And(pre,a>=h,other>=a,other<h),
         'memory-safety':z.And(pre,z.Or(*safety)),'query':z.And(pre,z.Or(*mismatch))}

