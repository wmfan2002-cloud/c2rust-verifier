"""Relational ownership of a growing word vector, and sorting by total order."""
from .decision_ir import *
from .token_fold import params,types,capture
from .extract import _mask_trivia

def header(ctx,c,r,arr,seq):
    ct,=capture(r'(\w+) \*',types(c)[0])
    x,=re.findall(r'typedef\s+struct\s*\{([^{}]*)\}\s*'+ct+';',ctx.unit)
    v,n,a,pos=capture(r'size_t\*(\w+);size_t(\w+);size_t(\w+);size_t(\w+);',re.sub(r'\s','',x))
    require((v,a)==(arr,seq),'length is not the active element count')
    owner=r['qualified_name'].split('::')[0]
    fields,=re.findall(r'\bstruct\s+'+owner+r'\s*\{([^{}]+)\}',_mask_trivia(ctx.path('rust',r).read_text()))
    require(re.fullmatch(r'(?:pub)?'+arr+r':Vec<usize>,(?:pub)?'+pos+':usize,?',re.sub(r'\s','',fields)),'word vector mismatch')
    return n,pos

def append(ctx,c,cb,r,rb):
    who,val_=params(c);value,=params(r)
    cap,store=children(cb)
    require(cap.type=='if_statement' and not at(cap,'alternative'),'allocation branch')
    seq,capacity=capture(who+r'->(\w+)=='+who+r'->(\w+)',norm(un(at(cap,'condition'))))
    steps=children(at(cap,'consequence'))
    if len(steps)==3:
        guard=steps.pop(0)
        x,=capture(r'\(__builtin_expect\(!\((\d+)>1\.0\),0\)\?__assert_rtn\(__func__,"[^"]+",\d+,"[^"]+"\):\(void\)0\);',norm(guard))
        require(int(x)>1,'failed growth assertion')
    scale,resize=steps
    factor,=capture(who+'->'+capacity+r'\*=(\d+);',norm(scale));factor=int(factor)
    require(1<factor<=2**31-1,'invalid allocation multiplier')
    arr,=capture(who+r'->(\w+)='+r'realloc\('+who+r'->\1,sizeof\(size_t\)\*'+who+'->'+capacity+r'\);',norm(resize))
    require(norm(store)==who+'->'+arr+'['+who+'->'+seq+'++]='+val_+';','nonappend write')
    field,pos=header(ctx,c,r,arr,seq);require(field==capacity,'capacity role')
    q=norm(one(rb))
    if re.fullmatch(r'self\.\w+\('+value+r'\);',q):
        name=q[5:q.index('(')]
        fn,ast=ctx.get('rust',name,r['qualified_name'].rsplit('::',1)[0]+'::'+name)
        require(types(fn)==['usize'] and fn['receiver']['type']=='&mut self' and fn['return_type']=='()','push ABI')
        q=norm(one(ast));value,=params(fn)
    require(q=='self.'+arr+'.push('+value+');','expected standard Vec::push')
    n,a,b,j,old,v=z.Ints('used alloc rust_capacity observer original payload')
    limit=(2**63-1)//8
    grow=n==a
    pre=z.And(0<=n,n<=a,n<=b,0<a,a<=limit,b<=limit,n<limit,z.Implies(grow,a*factor<=limit))
    alloc=z.If(grow,a*factor,a)
    cbyte=z.If(j<n,old,v)
    rbyte=z.If(j==n,v,old)
    return dict(inputs='Owned size_t buffer with positive capacity, initialized prefix paired with Vec<usize>, equal live length and cursor, no escaped aliases. Independent capacities. Successful addressable allocations including the expanded block when full. Every payload and live slot.',
        observations='Same appended sequence, length and cursor. Full frame on other live objects. Capacities and physical addresses are internal to the owner. Successful realloc transfers ownership and preserves the initialized prefix.',
        expansion=factor,fields=[arr,seq,capacity,pos]),dict(domain=pre,**{
        'domain-growth':z.And(pre,grow,n==b),'domain-spare':z.And(pre,n<a,n<b),'domain-one-sided':z.And(pre,grow,n<b),
        'memory-safety':z.And(pre,z.Or(alloc<=n,alloc*8>=2**63,n+1>limit)),
        'query':z.And(pre,j>=0,j<n+1,z.Or(cbyte!=rbyte,z.And(j<n,cbyte!=old)))})
class ByValue(Decision):
    def intrinsic(self,n,e):
        if n.type=='pointer_expression' and norm(n).startswith('*'):return e[txt(one(n))]
        raise ValueError('unsupported comparison')

def sort(ctx,c,cb,r,rb):
    s,=params(c)
    arr,n,name=capture(r'qsort\('+s+r'->(\w+),'+s+r'->(\w+),sizeof\(size_t\),(\w+)\);',norm(one(cb)))
    cap,pos=header(ctx,c,r,arr,n)
    f,cmp=ctx.get('c',name)
    require(types(f)==['const void *']*2 and f['return_type']=='int','unexpected comparator ABI')
    a,b,ret=children(cmp)
    x,y,v=z.Ints('left right selected_value');env={}
    for parent,node,word in zip(params(f),(a,b),(x,y)):
        n_,=capture(r'constsize_t\*(\w+)=\(constsize_t\*\)'+parent+';',norm(node))
        env[n_]=word
    cmpc=ByValue().run([ret],env)
    call=norm(one(rb))
    if call!='self.'+arr+'.sort_unstable();':
        module,fn=capture(r'self\.'+arr+r'\.sort_unstable_by\(crate::(\w+)::(\w+)\);',call)
        helper,ast=ctx.get('rust',fn)
        l,h=params(helper)
        require(helper['file']=='src/'+module+'.rs' and types(helper)==['&usize']*2 and
            helper['return_type']=='Ordering' and norm(one(ast))==l+'.cmp('+h+')','incompatible Rust comparator')
    cmpr=z.If(x<y,-1,z.If(x>y,1,0))
    i,count,less,equal,extent=z.Ints('slot length smaller multiplicity capacity')
    pre=z.And(x>=0,y>=0,x<2**64,y<2**64,0<=count,count<=extent,extent>0,extent*8<2**63)
    # A sorted permutation puts each value v at exactly the interval
    # [#elements below v, #elements <= v). Both libraries retain multiplicities.
    occupied=z.And(0<=i,i<count,0<=less,0<=equal,less+equal<=count)
    def slot(q):
        return z.And(z.Implies(q<v,i<less),z.Implies(q==v,z.And(less<=i,i<less+equal)),z.Implies(q>v,i>=less+equal))
    return dict(inputs='All initialized word sequences in a valid disjoint owner and Vec<usize>, identical length, contents and current cursor. Non-null C allocation. Full unsigned machine range.',
        observations='Same sorted values at every index. Unchanged header, cursor and disjoint frame. No stability observable for equal scalar values.',
        library='qsort and Vec::sort_unstable under their sorted-permutation specifications. Comparator pure and total. No concurrent access.',fields=[arr,n,cap,pos]),{
            'domain':pre,'domain-empty':z.And(pre,count==0),'domain-duplicates':z.And(pre,count>1,x==y),
            'memory-safety':z.And(pre,z.Or(8*count>=2**63,count<0)),
            'comparator':z.And(pre,cmpc!=cmpr),
            'query':z.And(pre,occupied,v==x,slot(x),slot(y),x!=y)}
def derive(ctx,m):
    c,cb=ctx.target('c');r,rb=ctx.target('rust')
    require(r['receiver']['type']=='&mut self','exclusive ownership')
    return (append if m['form']=='vector_append' else sort)(ctx,c,cb,r,rb)

