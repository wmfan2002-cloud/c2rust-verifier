"""Compose a pointer/arena traversal with a verified owning append.

The heap predicate pairs each reachable pointer to a unique in-range
arena index. The disjoint subheaps are immutable. Their summaries consume
and return the same exclusive accumulator, in source order. The measure
is the cardinality of the remaining reachable subheap, never a depth cap.
"""
from .ordered_proof import Binder,struct
from .family_proof import norm,children,at,require
from .token_fold import types,capture
from .vector_proof import append
from .extract import _mask_trivia
import re
import z3 as z

def shape(ctx,ty):
    bodies=[b for p in (ctx.roots['rust']/'src').rglob('*.rs')
        for b in re.findall(r'\bstruct\s+'+ty+r'\s*\{([^{}]*)\}',_mask_trivia(p.read_text()))]
    b,=bodies
    return re.sub(r'\s','',b)

def derive(ctx,m):
    c,b=ctx.target('c')
    p=Binder(c,'tree node out')
    t,n,o=types(c)
    ct,=capture(r'const (\w+) \*',t)
    nt,=capture(r'const (struct \w+) \*',n)
    cond,=children(b)
    require(cond.type=='if_statement','binary visit')
    p(at(cond,'condition'),'( @leaf ( @node ) )')
    p(at(cond,'consequence'),'{ @emit ( @out , @tree -> @points [ @node -> @point ] . @value ) ; }')
    p.b['call']=c['name']
    p(at(cond,'alternative'),'else { @call ( @tree , @node -> @left , @out ) ; @call ( @tree , @node -> @right , @out ) ; }')
    pred,body=ctx.get('c',p['leaf'])
    require(types(pred)==[n] and pred['return_type'] in ('int','bool'),'leaf predicate')
    a=Binder(pred,'node')
    a.b.update(left=p['left'],right=p['right'])
    a(body,'{ return ( ( @node -> @left == ( ( void * ) 0 ) ) && ( @node -> @right == ( ( void * ) 0 ) ) ) ; }')
    require(p['left']!=p['right'],'duplicate edge')
    nd=struct(ctx,nt)
    for k in ('left','right'):require(nt.replace(' ','')+'*'+p[k]+';' in nd,'child type')
    require('size_t'+p['point']+';' in nd,'point index')
    td,=re.findall(r'typedef\s+struct\s*\{([^{}]*)\}\s*'+ct+';',ctx.unit)
    pt,=re.findall(r'(struct \w+)\s*\*'+p['points']+';',td)
    require('size_t'+p['value']+';' in struct(ctx,pt),'emitted word type')
    r,b=ctx.target('rust')
    tree=r['qualified_name'].rsplit('::',1)[0]
    q=Binder(r,'idx out')
    q.b['call']=r['name']
    init,cond,ret=children(b)
    q(init,'let @node = self . @resolve ( @idx ) ? ;')
    q(ret,'Ok ( ( ) )')
    q(cond,'if @node . @leaf ( ) { let @point = self . @points . get ( @node . @point_idx ) . ok_or ( @err :: @case ( @node . @point_idx , self . @points . len ( ) ) ) ? ; @out . @emit ( @point . @value ) ; } else { '+
         ' '.join('if let Some ( @v'+k+' ) = @node . @'+k+' { self . @call ( @v'+k+' , @out ) ? ; }' for k in ('left','right'))+' }')
    require(all(p[k]==q[k] for k in ('left','right','points','value')) and p['point']==q['point_idx'],'ambiguous edge or payload mapping')
    resolve,b=ctx.get('rust',q['resolve'],tree+'::'+q['resolve'])
    require(resolve['receiver']['type']=='&self' and types(resolve)==['usize'],'arena lookup parameters')
    node,=capture(r'Result<&(\w+), '+q['err']+'>',resolve['return_type'])
    a=Binder(resolve,'i')
    a.b.update(err=q['err'],case=q['case'])
    a(b,'{ self . @arena . get ( @i ) . ok_or ( @err :: @case ( @i , self . @arena . len ( ) ) ) }')
    arena_binding=a.b;tr=shape(ctx,tree);nr=shape(ctx,node)
    require(a['arena']+':Vec<'+node+'>' in tr and q['point_idx']+':usize' in nr,'arena type')
    for k in ('left','right'):require(q[k]+':Option<usize>' in nr,'link representation')
    elem,=re.findall(q['points']+r':Vec<(\w+)>',tr)
    require(q['value']+':usize' in shape(ctx,elem),'payload field')
    test,b=ctx.get('rust',q['leaf'],node+'::'+q['leaf'])
    require(test['receiver']['type']=='&self' and test['return_type']=='bool' and not types(test),'Rust leaf predicate')
    q(b,'{ self . @left . is_none ( ) && self . @right . is_none ( ) }')
    dest,=capture(r'&mut (\w+)',types(r)[1])
    cf,cb=ctx.get('c',p['emit'])
    rf,rb=ctx.get('rust',q['emit'],dest+'::'+q['emit'])
    require(types(cf)==[o,'size_t'] and cf['return_type']=='void' and types(rf)==['usize'] and rf['return_type']=='()'
       and rf['receiver']['type']=='&mut self','incompatible append')
    summary,goals=append(ctx,cf,cb,rf,rb)
    # A full binary tree has two smaller nonempty subheaps or one leaf.
    # The append theorem is applied at an arbitrary reachable state.
    L,R,na,nb=z.Ints('leaves_left leaves_right size_left size_right')
    idx,arena,slot,pts=z.Ints('arena_index arena_length payload_index points_length')
    n,a,b,j=z.Ints('used alloc rust_capacity observer')
    bound=(2**63-1)//8;factor=summary['expansion']
    domain=z.And(0<=idx,idx<arena,arena<2**63,pts>0,pts<2**63)
    branch=z.And(domain,na>=L,nb>=R,L>0,R>0,n>=0,n+L+R<=bound)
    leaf=z.And(domain,0<=slot,slot<pts,n>=0,n<=a,n<=b,a>=1,a<=bound,b<=bound,n+1<=bound,
               z.Implies(n==a,a*factor<=bound))
    # Separate pointwise symbolic sequence for each child permits arbitrary
    # leaf values. Checking every observer also checks prefix preservation.
    old,left,right=[z.Array(k,z.IntSort(),z.IntSort()) for k in ('initial','left','right')]
    midway=z.If(j<n,old[j],left[j-n])
    final=z.If(j<n+L,midway,right[j-n-L])
    wanted=z.If(j<n,old[j],z.If(j-n<L,left[j-n],right[j-(n+L)]))
    goals['domain-node']=branch
    goals['domain-leaf']=z.And(leaf,n==a)
    goals['transfer']=z.And(leaf,z.Not(goals['domain']))
    goals['structural-rank']=z.And(branch,z.Or(na>=na+nb+1,nb>=na+nb+1,n+L>bound,n+L+R>bound))
    goals['concatenation']=z.And(branch,j>=0,j<n+L+R,final!=wanted)
    goals['memory-safety']=z.Or(goals['memory-safety'],z.And(leaf,z.Or(idx<0,idx>=arena,slot<0,slot>=pts)))
    return dict(inputs='Finite full binary subtree paired by an injective live pointer to arena index relation. Each child present on both sides or neither. Corresponding leaf point indices in range, paired size_t values. Immutable tree, nodes and points disjoint from the exclusive destination. '+summary['inputs']+' Allocation and representability conditions apply to every prefix of the complete leaf stream.',
        observations='C returns normally, Rust returns Ok. Append exactly the leaf payloads in child order. Same cursor, old sequence prefix, and disjoint frame. No arena or point writes.',
        rank='strict child subheap size',bindings=[p.b,q.b,arena_binding],callee=summary,model='binary heap to index arena with linear accumulator'),goals

