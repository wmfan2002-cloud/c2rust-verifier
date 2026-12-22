"""Compose ordered lower bounds with fail-fast folds at a nullable pivot.
Only a caller that proves the null hint can use this transfer. An exposed
hint has observable writes and therefore cannot be abstracted away.
"""
from .ordered_proof import *
from .fold_proof import derive as check_fold
from .family_proof import txt

def derive(ctx,m):
    left,b=ctx.target('c')
    entry=Binder(left,'tree key visit env')
    entry(b,'{ return @guard ( @tree , @key , @visit , @env , ( ( void * ) 0 ) ) ; }')
    guard,b=ctx.get('c',entry['guard'])
    require(types(guard)==types(left)+['uint64_t *'] and guard['return_type']==left['return_type'],'visit ABI')
    c=Binder(guard,'tree key visit env hint')
    c(b,'{ if ( @tree -> @root ) { if ( ! @key ) { return @all ( @tree , @tree -> @root , @visit , @env ) ; } return @part ( @tree , @tree -> @root , @key , @visit , @env , @hint , 0 ) ; } return 1 ; }')
    right,b=ctx.target('rust')
    r=Binder(right,'key visit')
    r(b,'{ match self . @root . as_ref ( ) { None => true , Some ( @n ) => match @key { Some ( @p ) => Self :: @part ( @n , @p , self . @cmp , & mut @visit ) , None => Self :: @all ( @n , & mut @visit ) , } , } }')
    owner=right['qualified_name'].rsplit('::',1)[0]
    def helper(k):return ctx.get('rust',r[k],owner+'::'+r[k])
    cf,cb=ctx.get('c',c['part']);rf,rb=helper('part')
    require(all('<F:FnMut(&T)->bool>' in norm(t.parent) for t in (rb,b)),'visitor type')
    require(types(cf)[2:]==types(left)[1:]+['uint64_t *','int'] and cf['return_type']==left['return_type']
        and types(rf)[1:]==['&T','fn(&T, &T) -> Ordering','&mut F'] and rf['return_type']=='bool','range signature')
    p=Binder(cf,'tree node pivot visit env hint depth');q=Binder(rf,'node pivot cmp visit')
    p.b.update(recur=c['part'],all=c['all']);q.b.update(recur=r['part'],all=r['all'])
    flag,init,test,loop,ret=children(cb)
    p(flag,'_Bool @hit ;')
    p(init,'size_t @i = @search ( @tree , @node , @pivot , & @hit , @hint , @depth ) ;')
    reverse=loop.type=='while_statement'
    p(test,'if ( ! @hit ) { if ( ! @node -> @leaf ) { if ( ! @recur ( @tree , @node -> @kids [ @i ] , @pivot , @visit , @env , @hint , @depth + 1 ) ) { return 0 ; } } '+
        ('if ( @i == 0 ) { return 1 ; } @i -- ;' if reverse else '')+' }')
    p(ret,'return 1 ;')
    offset='' if reverse else '+ 1'
    p(loop,('while ( 1 )' if reverse else 'for ( ; @i < @node -> @count ; @i ++ )')+
       ' { if ( ! @visit ( @project ( ( void * ) @tree , @node , @i ) , @env ) ) { return 0 ; } if ( ! @node -> @leaf ) { if ( ! @all ( @tree , @node -> @kids [ @i '+offset+' ] , @visit , @env ) ) { return 0 ; } } '+
       ('if ( @i == 0 ) break ; @i -- ;' if reverse else '')+' }')
    init,test,loop,ret=children(rb)
    q(init,'let ( '+('mut ' if reverse else '')+'@i , @hit ) = @search ( @node , @pivot , @cmp ) ;')
    q(test,'if ! @hit '+('{ if ! @node . @leaf' if reverse else '&& ! @node . @leaf')+
      ' { if ! Self :: @recur ( & @node . @kids [ @i ] , @pivot , @cmp , @visit ) { return false ; } } '+
      ('if @i == 0 { return true ; } @i -= 1 ; }' if reverse else ''))
    if reverse:q.b['j']=q['i']
    q(loop,('loop' if reverse else 'for @j in @i .. @node . @values . len ( )')+
       ' { if ! @visit ( & @node . @values [ @j ] ) { return false ; } if ! @node . @leaf && ! Self :: @all ( & @node . @kids [ @j '+offset+' ] , @visit ) { return false ; } '+
       ('if @i == 0 { break ; } @i -= 1 ;' if reverse else '')+' }')
    q(ret,'true')
    sel=dispatch(ctx,p['search'])
    goals={}
    search=lower(ctx,ctx.get('c',sel['binary']),ctx.get('rust',q['search']),goals)
    class Projection:
        roots=ctx.roots;unit=ctx.unit
        def target(self,lang):return ctx.get('c',c['all']) if lang=='c' else helper('all')
        def get(self,*a):return ctx.get(*a)
    fold,checks=check_fold(Projection(),{})
    require(p['project']==search['c']['project'] and search['c']['count']==fold['c_fields']['count']
       and search['projection']['data']==fold['c_fields']['values'] and search['projection']['stride']==fold['c_fields']['stride']
       and search['rust']['values']==fold['rust_fields']['values']==q['values'] and
       (reverse or p['count']==search['c']['count']),'inconsistent item projections')
    for bnd,fields in [(p,fold['c_fields']),(q,fold['rust_fields'])]:
        require(bnd['leaf']==fields['leaf'] and bnd['kids']==fields['children'],'inconsistent subtree')
    for k,v in checks.items():goals[('domain-fold-'+k if k.startswith('domain') else 'fold-'+k)]=v
    n,k,h,d,t=z.Ints('n lower_bound height depth visited')
    hit=z.Bool('member')
    a=z.And(goals['domain'],n>0,h>=1,d>=0,d+h<=2**31-1)
    count=z.If(hit,k+1,k) if reverse else n-k
    step=z.And(a,0<=t,t<count)
    i=count-1-t if reverse else k+t
    j=z.If(hit,k,k-1)-t if reverse else k+t
    child=i if reverse else i+1
    goals.update({'domain-empty-range':z.And(a,count==0),'domain-partial':z.And(step,h>1,t>0),
      'visit-exit':z.And(a,z.Or(count<0,count>n)),
      'visit-induction':z.And(step,z.Or(i!=j,i<0,i>=n,child<0,child>=n+1,count-(t+1)>=count-t)),
      'visit-child':z.And(a,h>1,z.Or(h-1>=h,d+1>=2**31,z.And(z.Not(hit),z.Or(k<0,k>=n+1))))})
    return dict(inputs=fold['inputs']+' Empty root allowed. Optional borrowed pivot, paired stable pure total order on strictly increasing node items, default search, representable signed depths. Closures have no extra destructor effects.',
       observations=fold['observations']+' Either absent pivot uses the full fold or a present pivot uses the matched lower bound at every level. Comparator effects prohibited.',
       rank='subtree height then unvisited range length',reverse=reverse,search=search,fold=fold,
       mapping=[entry.b,c.b,r.b,p.b,q.b,sel.b]),goals

