"""Extensional half-open range summaries over arbitrary valid slices.

Observations include every in-place destination slot, or the full cursor
record on both success and failure. Configuration and sentinel handling
are checked before transferring any summarized scan endpoint.
"""
import re,ast
import z3 as z
from .family_proof import require,children,at,norm
from .ordered_proof import Binder,struct
from .decision_ir import un
from .stream_proof import same,assertion,condensed,result
from .token_fold import params,types,capture

def rotate(src):
    c,b=src.target('c');r,rb=src.target('rust')
    p=Binder(c,'o first');q=Binder(r,'o first')
    save,local,loop,end=children(b)
    p(save,'char * @v = @o -> @items [ @first ] ;')
    p(local,'int @i ;')
    p(loop,'for ( @i = @first ; @i < @o -> @stop - 1 ; @i ++ ) @o -> @items [ @i ] = @o -> @items [ @i + 1 ] ;')
    p(end,'@o -> @items [ @o -> @stop - 1 ] = @v ;')
    g,idx,h,save,local,loop,end=children(rb)
    q(g,'if @first >= @o . @items . len ( ) || @o . @stop == 0 { return ; }')
    q(idx,'let @last = @o . @stop - 1 ;')
    q(h,'if @last >= @o . @items . len ( ) || @first > @last { return ; }')
    q(save,'let @v = @o . @items [ @first ] . clone ( ) ;')
    q(local,'let mut @i = @first ;')
    q(loop,'while @i < @last { @o . @items [ @i ] = @o . @items [ @i + 1 ] . clone ( ) ; @i += 1 ; }')
    q(end,'@o . @items [ @last ] = @v ;')
    for key in ('items','stop'):same(p[key],q[key])
    ct=struct(src,types(c)[0][:-2])
    rt=condensed((src.roots['rust']/'src/lib.rs').read_text())
    body,=re.findall(r'struct'+types(r)[0].removeprefix('&mut ')+r'\{([^{}]*)\}',rt)
    require('char**'+p['items']+';' in ct and 'int'+p['stop']+';' in ct and
        q['items']+':Vec<Vec<u8>>,' in body and q['stop']+':usize,' in body,'owned slice shape')
    n,a,b,i,j=z.Ints('count begin stop cursor observer')
    pre=z.And(0<=a,a<b,b<=n,n<=2**31-1)
    step=z.And(pre,a<=i,i<b-1);last=b-1
    # Compare provenance indices, stronger than equality for duplicate strings.
    def origin(at,x):return z.If(z.And(a<=x,x<at),x+1,x)
    advanced=z.If(j==i,origin(i,i+1),origin(i,j))
    final=z.If(j==last,a,origin(last,j))
    expected=z.If(z.Or(j<a,j>=b),j,z.If(j+1<b,j+1,a))
    return result('Exclusive pointer array paired elementwise with owned byte vectors. Initialized strings and no mutation of the backing bytes. Valid range 0 <= index < stop <= argument count <= INT_MAX. Internal clone allocations succeed.',
        'Rotate the selected half-open range left by one. C reorders pointers and preserves pointees. Rust preserves paired byte values. Every slot outside the range, trailing sentinel, other fields and unrelated state remain unchanged.',
        'last index minus cursor',c=p.b,rust=q.b),{
        'domain':pre,'domain-one':z.And(pre,a==last),'domain-many':z.And(step,a>0,b<n),
        'init':z.And(pre,z.Or(origin(a,j)!=j,a>=n,b==0,last>=n,a>last)),
        'memory-safety':z.And(step,z.Or(i<0,i+1>=n,i+1>=2**31,origin(i,i+1)!=i+1)),
        'progress':z.And(step,z.Or(last-(i+1)>=last-i,i+1>last)),
        'induction':z.And(step,advanced!=origin(i+1,j)),
        'query':z.And(pre,z.Or(final!=expected,z.And(j>=0,j<n,z.Or(final<0,final>=n))))}

def path_context(src,root,base,style,collect,g):
    # Prove the same configured separator set and prefix extent. An
    # arbitrary nonseparator-run end abstracts the loops after its
    # initialization and progress are verified on both sides.
    c,body=src.get('c',root)
    t=Binder(c,'s n')
    t(body,'{ if ( @style == @windows ) { @win ( @s , @n ) ; } else { @unix ( @s , @n ) ; } }')
    c,body=src.get('c',t['unix']);p=Binder(c,'s n')
    p(body,'{ if ( @sep ( @s ) ) { * @n = 1 ; } else { * @n = 0 ; } }')
    same(collect['sep'],p['sep'])
    c,body=src.get('c',p['sep']);d=Binder(c,'s')
    d(body,'{ const char * @p ; @p = @list [ @style ] ; while ( * @p ) { if ( * @p == * @s ) { return 1 ; } ++ @p ; } return 0 ; }')
    same(d['style'],t['style'])
    ty,=re.findall(r'static\s+enum\s+(\w+)\s+'+d['style']+r'\s*=',src.unit)
    values,=re.findall(r'enum\s+'+ty+r'\s*\{([^}]+)\}',src.unit)
    win,unix=[v.strip() for v in values.split(',')]
    same(win,t['windows']);require(unix.isidentifier(),'explicit style discriminant')
    table,=re.findall(r'static\s+const\s+char\s*\*'+d['list']+r'\[\]\s*=\s*\{([^}]+)\}',src.unit)
    sets=ast.literal_eval('['+table+']')
    same(sets,['\\/','/'])
    f,body=src.get('c',collect['scan'])
    zc=Binder(f,'s');zc.b['sep']=p['sep']
    same(norm(body),"{while(*"+zc['s']+"!='\\0'&&!"+p['sep']+"("+zc['s']+")){++"+zc['s']+";}return"+zc['s']+";}")
    f,body=src.get('c',t['win']);w=Binder(f,'s n')
    w.b.update(sep=p['sep'],scan=collect['scan'])
    decl,flag,init,start,empty,unc,drive=children(body)
    w(decl,'const char * @c ;');w(flag,'_Bool @device ;');w(init,'@c = @s ;');w(start,'* @n = 0 ;')
    w(empty,'if ( ! * @c ) { return ; }')
    require(unc.type=='if_statement' and not at(unc,'alternative'),'prefix test')
    w(at(unc,'condition'),'( @sep ( @c ) )')
    inc,single,step,special,device,server,skip,share,optional,span,ret=children(at(unc,'consequence'))
    w(inc,'++ @c ;');w(single,'if ( ! @sep ( @c ) ) { ++ ( * @n ) ; return ; }');w(step,'++ @c ;')
    c=w['c']
    same(norm(special),w['device']+"=(*"+c+"=='?'||*"+c+"=='.')&&"+w['sep']+"(++"+c+");")
    w(device,'if ( @device ) { * @n = 4 ; return ; }')
    for op in (server,share):w(op,'@c = @scan ( @c ) ;')
    w(skip,'while ( @sep ( @c ) ) { ++ @c ; }')
    w(optional,'if ( @sep ( @c ) ) { ++ @c ; }')
    w(span,'* @n = ( size_t ) ( @c - @s ) ;');w(ret,'return ;')
    same(norm(drive),"if(*++"+c+"==':'){*"+w['n']+"=2;if("+w['sep']+"(++"+c+")){*"+w['n']+"=3;}}")
    f,body=src.get('rust',base)
    s,path=params(f)
    win,helper,unix=capture(r'\{match'+s+r'\{'+style+r'::(\w+)=>(\w+)\('+path+r'\),'+style+r"::(\w+)=>if"+path+r"\.as_bytes\(\)\.first\(\)==Some\(&b'/'\)\{1\}else\{0\},\}\}",norm(body))
    rt=condensed((src.roots['rust']/'src/lib.rs').read_text())
    require('enum'+style+'{'+win+'=0,'+unix+'=1}' in rt,'Rust style')
    f,body=src.get('rust',helper)
    name,=capture(r'\{(\w+)\('+style+'::'+win+','+params(f)[0]+r'\)\}',norm(body))
    f,b=src.get('rust',name)
    q=Binder(f,'st s')
    init,end,empty,first,drive=children(b)
    q(init,'let @b = @s . as_bytes ( ) ;');q(end,'let @n = @b . len ( ) ;')
    q(empty,'if @n == 0 { return 0 ; }')
    first=un(first)
    require(first.type=='if_expression' and not at(first,'alternative'),'root test')
    q(at(first,'condition'),'@sep ( @st , @b [ 0 ] )')
    short,device,init,loop1,loop2,loop3,last,done=children(at(first,'consequence'))
    q(short,'if @n < 2 || ! @sep ( @st , @b [ 1 ] ) { return 1 ; }')
    x=q['b'];n=q['n'];sep=q['sep'];st=q['st']
    same(norm(device),'if'+n+">=4&&("+x+"[2]==b'?'||"+x+"[2]==b'.')&&"+sep+'('+st+','+x+'[3]){return4;}')
    q(init,'let mut @i = 2usize ;')
    for op,sign in [(loop1,'!'),(loop2,''),(loop3,'!')]:q(op,'while @i < @n && '+sign+' @sep ( @st , @b [ @i ] ) { @i += 1 ; }')
    q(last,'if @i < @n && @sep ( @st , @b [ @i ] ) { @i += 1 ; }');q(done,'return @i ;')
    same(norm(drive),'if'+n+">=2&&"+x+"[1]==b':'{if"+n+'>=3&&'+sep+'('+st+','+x+'[2]){3}else{2}}else{0}')
    f,b=src.get('rust',sep)
    sty,byte=params(f)
    same(norm(b),'{'+byte+"==b'/'||("+sty+'=='+style+'::'+win+'&&'+byte+'==92)}')
    v,sz,j,end=z.Ints('byte path_len cursor run_end')
    windows=z.Bool('windows')
    member=z.Or(v==47,z.And(windows,v==92))
    csep=z.If(windows,z.Or(*[v==ord(ch) for ch in sets[0]]),v==ord(sets[1]))
    running=z.And(0<=j,j<sz,sz<2**63)
    g['separator']=z.And(0<=v,v<=255,z.Or(csep!=member,z.And(csep,z.Or(v==0,v==46,v==63))))
    g['scan']=z.And(running,z.Or(j+1>sz,sz-(j+1)>=sz-j))
    # C advances one byte when testing a device marker even if the
    # fourth byte is not a separator. That marker belongs to the first
    # non-separator run and Rust consumes it in the loop.
    g['device']=z.And(sz>2,z.Or(v==63,v==46),z.Or(csep,3>sz))
    g['optional']=z.And(0<=end,end<=sz,z.Or(z.And(end<sz,end+1>sz),z.And(end==sz,v==0,csep)))
    return sep

def segment(src):
    c,b=src.target('c');r,rb=src.target('rust')
    style=types(r)[0]
    require(style.isidentifier(),'style type')
    st,path=params(r)
    outer,order=capture(r'\{(\w+)\('+st+','+path+r'\)\.into_iter\(\)\.(next|last)\(\)\}',norm(rb))
    f,body=src.get('rust',outer)
    st,path=params(f)
    collect,root=capture(r'\{(\w+)\('+st+','+path+r',(\w+)\('+st+','+path+r'\)\)\}',norm(body))
    g={}
    nxt=None
    if order=='last':
        a=Binder(c,'s seg');a(b,'{ if ( ! @first ( @s , @seg ) ) { return 0 ; } while ( @next ( @seg ) ) { } return 1 ; }')
        nxt=a['next'];c,b=src.get('c',a['first'])
    p=Binder(c,'s seg')
    p(b,'{ size_t @length ; const char * @start ; @root ( @s , & @length ) ; @start = @s + @length ; return @fetch ( @s , @start , @seg ) ; }')
    cf,b=src.get('c',p['fetch'])
    a=Binder(cf,'s it seg')
    path0,base,lo,hi,size,empty,skip,begin,scan,width,end,ret=children(b)
    a(path0,'@seg -> @path = @s ;');a(base,'@seg -> @base = @it ;')
    for op,key in [(lo,'begin'),(hi,'end')]:a(op,'@seg -> @'+key+' = @it ;')
    a(size,'@seg -> @width = 0 ;')
    require(len({a[k] for k in ('path','base','begin','end','width')})==5,'aliased view')
    ct=struct(src,types(c)[1][:-2])
    for key in ('path','base','begin','end'):require('constchar*'+a[key]+';' in ct,'view type')
    require('size_t'+a['width']+';' in ct,'view width')
    same(norm(empty),"if(*"+a['it']+"=='\\0'){return0;}")
    a(at(skip,'condition'),'( @sep ( @it ) )')
    same(skip.type,'while_statement')
    step,stop=children(at(skip,'body'));a(step,'++ @it ;');same(norm(stop),norm(empty))
    a(begin,'@seg -> @begin = @it ;')
    a(scan,'@it = @scan ( @it ) ;')
    a(width,'@seg -> @width = ( size_t ) ( @it - @seg -> @begin ) ;')
    a(end,'@seg -> @end = @it ;');a(ret,'return 1 ;')
    if nxt:
        f,body=src.get('c',nxt);bnd=Binder(f,'seg')
        bnd.b.update({k:a[k] for k in ('begin','end','width','sep','scan')})
        local,start,zero,test,advance,empty,first,run,last,width,ret=children(body)
        bnd(local,'const char * @cur ;')
        bnd(start,'@cur = @seg -> @begin + @seg -> @width ;')
        same(norm(zero),"if(*"+bnd['cur']+"=='\\0'){return0;}");same(norm(empty),norm(zero))
        assertion(test,a['sep']+'('+bnd['cur']+')')
        bnd(advance,'do { ++ @cur ; } while ( @sep ( @cur ) ) ;')
        bnd(first,'@seg -> @begin = @cur ;');bnd(run,'@cur = @scan ( @cur ) ;')
        bnd(last,'@seg -> @end = @cur ;')
        bnd(width,'@seg -> @width = ( size_t ) ( @cur - @seg -> @begin ) ;')
        bnd(ret,'return 1 ;')
    sep=path_context(src,p['root'],root,style,a,g)
    rf,rb=src.get('rust',collect)
    q=Binder(rf,'st s start');q.b['sep']=sep
    q(rb,'{ let @b = @s . as_bytes ( ) ; let mut @i = @start . min ( @b . len ( ) ) ; let mut @out = Vec :: new ( ) ; while @i < @b . len ( ) { while @i < @b . len ( ) && @sep ( @st , @b [ @i ] ) { @i += 1 ; } if @i >= @b . len ( ) { break ; } let @first = @i ; while @i < @b . len ( ) && ! @sep ( @st , @b [ @i ] ) { @i += 1 ; } @out . push ( ( @first , @i ) ) ; } @out }')
    n,base,prev,begin,end,which,first,last=z.Ints('path_len root previous_end begin end count first last')
    dom=z.And(0<=base,base<=n,n<2**63)
    step=z.And(dom,base<=prev,prev<=begin,begin<end,end<=n)
    # One unknown point of the range vector represents either endpoint.
    # Appending at count stores the newly emitted endpoint only there.
    history=z.Array('emitted',z.IntSort(),z.IntSort())
    current=z.Int('new_endpoint')
    target=z.If(which==0,current,first) if order=='next' else current
    index=z.IntVal(0) if order=='next' else which
    relate=z.And(which>=0,z.Implies(which>0,z.And(history[0]==first,history[which-1]==last)))
    g.update({'domain':dom,'domain-empty':z.And(dom,n==0),'domain-run':z.And(step,prev<begin,end<n),
       'domain-trailing':z.And(step,begin==prev,end==n),
       'memory-safety':z.And(step,z.Or(begin<0,end>n,begin+(end-begin)!=end,n-end>=n-prev)),
       'query':z.And(step,z.Or(begin+(end-begin)!=end,z.If(base<n,base,n)!=base)),
       'selection':z.And(relate,z.Store(history,which,current)[index]!=target)})
    return result('Any NUL-free UTF-8 input in a terminated C object with a separate writable segment. Either fixed style paired to the C global configuration. No concurrent changes. The temporary range vector and all byte offsets must be addressable.',
        'Same presence and '+order+' range. C path and segment-base pointers retain the path and root-end. Size equals end minus begin. Absent range leaves both C endpoints at the root-end and size zero. Inputs and configuration unchanged.',
        'unread suffix length for every maximal separator or nonseparator run',order=order,c=a.b,rust=q.b),g

def derive(ctx,m):return (rotate if m['form']=='rotate_slice' else segment)(ctx)

