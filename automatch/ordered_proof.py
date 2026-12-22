"""Refinement of lower-bound searches and extremal path cursors.
The kernel recognizes primitive slices of syntax modulo alpha-renaming.
The precondition relates reachable arrays rather than machine addresses.
No hash, repository, symbol spelling, or example input selects a rule.
"""
import re
import z3 as z
from .family_proof import require,children,at,norm
from .token_fold import params,types
from .extract import _mask_trivia

def tokens(node):
    if node.type in ('comment','block_comment','line_comment'):return
    if not node.child_count:
        if node.type=='number_literal' and node.text.startswith(b'-'):
            yield '-'
            yield node.text.decode()[1:]
        else:yield node.text.decode()
    for c in node.children:yield from tokens(c)

class Binder:
    def __init__(self,f,roles):
        self.b=dict(zip(roles.split(),params(f),strict=True))
    def __call__(self,n,pattern):
        ts=list(tokens(n))
        # Rust lifetimes and generic tokens are checked separately at the type boundary.
        pat=re.findall(r'@\w+|\w+|->|==|!=|&&|\|\||\+\+|--|<<=|>>=|>=|<=|<<|\+=|\|=|-=|\.\.|>>|=>|::|\S',pattern)
        require(len(ts)==len(pat),'unsupported transition '+norm(n)[:75])
        for token,want in zip(ts,pat):
            if want.startswith('@'):
                require(token.isidentifier(),'identifier')
                want=self.b.setdefault(want[1:],token)
            require(want==token,'changed transition '+token+' expected '+want)
    def __getitem__(self,k):return self.b[k]

def struct(ctx,t):
    body,=re.findall(r'\b'+re.escape(t)+r'\s*\{([^{}]*)\}',ctx.unit)
    return re.sub(r'\s','',body)

def item(ctx,name,tree,node):
    f,b=ctx.get('c',name)
    require(types(f)==[tree+' *',node+' *','size_t'] and f['return_type']=='void *','slot projection type')
    p=Binder(f,'tree node index')
    p(b,'{ return @node -> @data + @tree -> @stride * @index ; }')
    require('size_t'+p['stride']+';' in struct(ctx,tree) and 'char*'+p['data']+';' in struct(ctx,node),'slot field types')
    return p.b

def nbits(ctx,node,count):
    bits,=re.findall('size_t'+count+r':(\d+);',struct(ctx,node))
    require(1<=int(bits)<=31,'count width')
    return int(bits)

def vec(ctx,nt,values,leaf=None,children_=None):
    fields,=[m for p in (ctx.roots['rust']/'src').rglob('*.rs') for m in re.findall(
        r'\bstruct\s+'+nt+r'<T>\s*\{([^{}]*)\}',_mask_trivia(p.read_text()))]
    for k,t in [(values,'Vec<T>'),(leaf,'bool'),(children_,'Vec<'+nt+'<T>>')]:
        if k:require(re.search(r'\b'+k+r'\s*:\s*'+t+r'\s*[,}]',fields+'}'),'unresolved vector shape')

def lower(ctx,c,r,goals):
    f,st=c;rf,rs=r
    a,b,u,v=types(f)
    require(a.startswith('const struct ') and b.startswith('struct ') and u=='const void *' and v=='bool *'
      and f['return_type']=='size_t','lower bound signature')
    tree,node=a[6:-2],b[:-2]
    p=Binder(f,'tree node key hit')
    i,n,loop,miss,ret=children(st)
    p(i,'size_t @lo = 0 ;');p(n,'size_t @hi = @node -> @count ;')
    p(at(loop,'condition'),'( @lo < @hi )')
    require(loop.type=='while_statement','search loop')
    mid,slot,cmp,split=children(at(loop,'body'))
    p(mid,'size_t @pivot = ( @lo + @hi ) >> 1 ;')
    p(slot,'void * @val = @project ( ( void * ) @tree , @node , @pivot ) ;')
    p(cmp,'int @order = @compare ( @tree , @key , @val ) ;')
    p(split,'if ( @order == 0 ) { * @hit = 1 ; return @pivot ; } else if ( @order < 0 ) { @hi = @pivot ; } else { @lo = @pivot + 1 ; }')
    p(miss,'* @hit = 0 ;');p(ret,'return @lo ;')
    width=nbits(ctx,node,p['count'])
    proj=item(ctx,p['project'],tree,node)
    cf,cb=ctx.get('c',p['compare'])
    require(types(cf)==[a,u,u] and cf['return_type']=='int','callback type')
    cmp=Binder(cf,'t x y')
    cmp(cb,'{ return @t -> @call ( @x , @y , @t -> @context ) ; }')
    require('(*'+cmp['call']+')(' in struct(ctx,tree),'unresolved comparator')
    rt,kt,ct=types(rf)
    nt=re.fullmatch(r'&(\w+)<T>',rt)[1]
    require(kt=='&T' and ct=='fn(&T, &T) -> Ordering' and rf['return_type']=='(usize, bool)','search interface')
    q=Binder(rf,'node key cmp')
    q(rs,'{ match @node . @values . binary_search_by ( | @x | @cmp ( @x , @key ) ) { Ok ( @ok ) => ( @ok , true ) , Err ( @miss ) => ( @miss , false ) , } }')
    vec(ctx,nt,q['values'])
    # For every lower bound k of a strictly increasing array, comparison at
    # j has sign sign(k-j), except equality at an absent k gives negative.
    lo,hi,N,k,w=z.Ints('lo hi n lower_bound stride')
    hit=z.Bool('member')
    shape=z.And(N>=0,N<2**width,k>=0,k<=N,z.Implies(hit,k<N),w>0,N*w<2**63)
    def inv(l,h):return z.And(0<=l,l<=k,k<=h,h<=N,z.Implies(hit,k<h))
    step=z.And(shape,inv(lo,hi),lo<hi);j=(lo+hi)/2
    equal=z.And(hit,j==k);less=j<k
    l1=z.If(less,j+1,lo);h1=z.If(less,hi,j)
    goals.update({'domain':shape,'domain-empty':z.And(shape,N==0),'domain-found':z.And(step,equal),
      'domain-less':z.And(step,less),'domain-greater':z.And(step,z.Not(less),z.Not(equal)),
      'init':z.And(shape,z.Not(inv(0,N))),
      'memory-safety':z.And(step,z.Or(lo+hi>=2**64,j<lo,j>=hi,(j+1)*w>N*w)),
      'preservation':z.And(step,z.Not(equal),z.Not(inv(l1,h1))),
      'progress':z.And(step,z.Not(equal),h1-l1>=hi-lo),
      'query':z.Or(z.And(step,equal,z.Or(j!=k,z.Not(hit))),z.And(shape,inv(lo,hi),lo>=hi,z.Or(lo!=k,hit)))})
    return dict(c=p.b,rust=q.b,comparator=cmp.b,projection=proj,bits=width,node=node,tree=tree,rnode=nt)

def dispatch(ctx,name):
    f,st=ctx.get('c',name)
    a=Binder(f,'tree node key hit hint depth')
    require(types(f)[-2:]==['uint64_t *','int'] and f['return_type']=='size_t','null hint dispatch')
    first=children(st)[0]
    a(first,'if ( ! @hint && ! @tree -> @custom ) { return @binary ( @tree , @node , @key , @hit ) ; }')
    require('(*'+a['custom']+')(' in struct(ctx,types(f)[0][6:-2]),'custom comparator')
    return a

def lookup(ctx,goals):
    f,st=ctx.target('c')
    a=Binder(f,'tree key')
    a(st,'{ return @get ( @tree , @key , ( ( void * ) 0 ) ) ; }')
    g,gt=ctx.get('c',a['get'])
    require(types(g)==types(f)+['uint64_t *'] and g['return_type']==f['return_type'],'lookup interface')
    p=Binder(g,'tree key hint')
    root,empty,hit,depth,loop=children(gt)
    p(root,'struct @type * @node = @tree -> @root ;')
    p(empty,'if ( ! @node ) { return ( ( void * ) 0 ) ; }')
    p(hit,'_Bool @hit ;');p(depth,'int @depth = 0 ;')
    require(loop.type=='while_statement' and norm(at(loop,'condition'))=='(1)','descent')
    call,ret,leaf,nxt,incr=children(at(loop,'body'))
    p(call,'size_t @i = @dispatch ( @tree , @node , @key , & @hit , @hint , @depth ) ;')
    p(ret,'if ( @hit ) { return @project ( ( void * ) @tree , @node , @i ) ; }')
    p(leaf,'if ( @node -> @leaf ) { return ( ( void * ) 0 ) ; }')
    p(nxt,'@node = @node -> @kids [ @i ] ;');p(incr,'@depth ++ ;')
    rf,rs=ctx.target('rust')
    q=Binder(rf,'key')
    init,rloop=children(rs)
    q(init,'let mut @node = self . @root . as_ref ( ) ? ;')
    q(rloop,'loop { let ( @i , @hit ) = @search ( @node , @key , self . @cmp ) ; if @hit { return Some ( & @node . @values [ @i ] ) ; } if @node . @leaf { return None ; } @node = & @node . @kids [ @i ] ; }')
    sel=dispatch(ctx,p['dispatch'])
    plan=lower(ctx,ctx.get('c',sel['binary']),ctx.get('rust',q['search']),goals)
    require(plan['c']['project']==p['project'] and plan['rust']['values']==q['values'] and
      plan['node']=='struct '+p['type'] and types(f)[0]=='const '+plan['tree']+' *','consistent node view')
    vec(ctx,plan['rnode'],q['values'],q['leaf'],q['kids'])
    N,k,h,d=z.Ints('n lower_bound height depth')
    member=z.Bool('member')
    invariant=z.And(goals['domain'],N>0,h>0,d>=0,d+h<=2**31-1)
    goals['domain-child']=z.And(invariant,h>1,z.Not(member),k==N)
    goals['path']=z.And(invariant,z.Or(z.And(member,k>=N),z.And(z.Not(member),h>1,
       z.Or(k<0,k>=N+1,h-1>=h,d+1>=2**31,d+1+(h-1)>2**31-1))))
    return dict(search=plan,c=p.b,rust=q.b,dispatch=sel.b)


def cursor(ctx,goals):
    f,b=ctx.target('c')
    p=Binder(f,'it')
    *reset,empty,mark,init,loop,end,copy,ret=children(b)
    for op,k in zip(reset,('end','start','live','length'),strict=True):
        p(op,'@it -> @'+k+' = 0 ;')
    require(len({p[k] for k in ('end','start','live','length')})==4,'aliased flags')
    p(empty,'if ( ! @it -> @tree -> @root ) { return 0 ; }')
    p(mark,'@it -> @live = 1 ;')
    p(init,'struct @type * @node = @it -> @tree -> @root ;')
    require(loop.type=='while_statement' and norm(at(loop,'condition'))=='(1)','cursor descent')
    push,branch,next_=children(at(loop,'body'))
    reverse='--' in norm(branch)
    ix='@node -> @count' if reverse else '0'
    p(push,'@it -> @stack [ @it -> @length ++ ] = ( struct @frame ) { . @ptr = @node , . @idx = '+ix+' , } ;')
    dec='@it -> @stack [ @it -> @length - 1 ] . @idx -- ;' if reverse else ''
    p(branch,'if ( @node -> @leaf ) { '+dec+' break ; }')
    p(next_,'@node = @node -> @kids [ '+ix+' ] ;')
    p(end,'struct @frame * @last = & @it -> @stack [ @it -> @length - 1 ] ;')
    p(copy,'@copy ( @it -> @tree , @last -> @ptr , @last -> @idx , @it -> @item ) ;')
    p(ret,'return 1 ;')
    require('int'+p['idx']+';' in struct(ctx,'struct '+p['frame']) and
        'int'+p['length']+';' in struct(ctx,types(f)[0][:-2]),'cursor field widths')
    cf,cb=ctx.get('c',p['copy'])
    tree,node,i,dst=types(cf)
    require(node=='struct '+p['type']+' *' and i=='size_t' and dst=='void *','copy signature')
    cp=Binder(cf,'tree node index dst')
    body='@dst , @project ( @tree , @node , @index ) , @tree -> @stride'
    cp(cb,('{ __builtin___memcpy_chk ( '+body+' , __builtin_object_size ( @dst , 0 ) ) ; }')
        if '__builtin___memcpy_chk' in norm(cb) else '{ memcpy ( '+body+' ) ; }')
    proj=item(ctx,cp['project'],tree[:-2],node[:-2])
    require(cp['stride']==proj['stride'],'entry size')
    if not reverse:
        p.b['count'],=re.findall(r'size_t(\w+):\d+;',struct(ctx,node[:-2]))
    bits=nbits(ctx,node[:-2],p['count'])
    rf,rb=ctx.target('rust')
    q=Binder(rf,'')
    clear,reset,root,active,let,walk,result=children(rb)
    q(clear,'self . @stack . clear ( ) ;')
    q(reset,'self . @live = false ;')
    q(root,'let @root = match self . @tree . @root_field . as_ref ( ) { Some ( @r ) => @r , None => return false , } ;')
    q(active,'self . @live = true ;')
    q(let,'let mut @node = @root ;')
    q(result,'true')
    idx='let @idx = if @node . @leaf { @node . @values . len ( ) . saturating_sub ( 1 ) } else { @node . @values . len ( ) } ;' if reverse else ''
    q(walk,'loop { '+idx+' self . @stack . push ( ( @node , '+('@idx' if reverse else '0')+' ) ) ; if @node . @leaf { break ; } @node = & @node . @kids [ '+('@node . @values . len ( )' if reverse else '0')+' ] ; }')
    n,d,h,capacity,w=z.Ints('count depth height capacity stride')
    leaf=z.Bool('leaf')
    inv=z.And(n>=1,n<2**bits,d>=0,h>=1,d+h<=capacity,capacity<2**31,leaf==(h==1),w>0,n*w<2**63)
    pushed=n if reverse else z.IntVal(0)
    ci=pushed-z.If(z.And(leaf,reverse),1,0)
    ri=z.If(leaf,z.If(n>0,n-1,0),n) if reverse else z.IntVal(0)
    goals.update({'domain':inv,'domain-root':z.And(inv,d==0,leaf),'domain-child':z.And(inv,z.Not(leaf),n>1),
      'memory-safety':z.And(inv,z.Or(d>=capacity,d+1>=2**31,ci<0,pushed>=2**31,
        z.If(leaf,z.Or(ci>=n,(ci+1)*w>n*w),ci>=n+1))),
      'descent':z.And(inv,z.Not(leaf),z.Or(h-1<=0,h-1>=h,d+1+h-1>capacity)),
      'query':z.And(inv,z.Or(ci!=ri,z.And(z.Not(leaf),pushed!=ri)))})
    return dict(c=p.b,rust=q.b,copy=cp.b,project=proj,reverse=reverse,bits=bits)

def derive(ctx,m):
    form=m['form'];goals={}
    common='Paired initialized aligned contiguous C items of fixed positive stride and Rust vector elements. Valid disjoint storage with byte extents below PTRDIFF_MAX. '
    tree='Empty root or a finite nonempty tree of disjoint nonempty nodes, leaf or exactly count + 1 paired children. Depth representable as signed int. '
    compare='Strictly increasing distinct items in each node under paired pure total order comparators. Immutable key, no concurrent mutation. '
    if form=='ordered_slot':
        binding=lower(ctx,ctx.target('c'),ctx.target('rust'),goals)
        pre=common+compare+'One node including zero slots and a separate writable Boolean.'
        obs='C index and written Boolean equal Rust insertion position and membership. All other storage unchanged.'
    elif form=='ordered_borrow':
        binding=lookup(ctx,goals)
        pre=common+tree+compare+'Default search dispatch, no custom search function.'
        obs='Null iff None, otherwise the same borrowed node path and item position. No heap changes.'
    else:
        binding=cursor(ctx,goals)
        pre=common+tree+'Exclusive initialized iterator, separate item buffer and stack capacity at least height. Rust stack holds plain borrowed frames.'
        obs='Success, live flag and entire active path including item indices. Both boundary flags reset in C. C item copy equals the projected Rust element on success, old C buffer unchanged on empty. Unused capacity private. Immutable tree.'
    return dict(inputs=pre,observations=obs,bindings=binding,rank='remaining subtree height then search width',
        model='finite tree induction and ordered sequence refinement',library='standard Vec, Option, slice binary_search_by and memcpy specifications'),goals

