"""Relate a deletion cursor on a terminated buffer to filter/collect.

At the loop head, live memory is the emitted prefix followed by the
unprocessed suffix. Each deletion moves the terminator too. Thus the
entire old tail is zero on successful completion, including the final NUL.
"""
from .family_proof import at,norm,children,txt,require
from .token_fold import params,types,capture
from .ordered_proof import Binder
import re,ast
import z3 as z

def derive(ctx,m):
    c,b=ctx.target('c')
    a=Binder(c,'s')
    decl,status,guard,length,table,loop,ret=children(b)
    a(decl,'size_t @i , @n , @m ;')
    a(status,'int @rc ;')
    a(guard,'if ( @length ( @s ) == 0 ) return - 1 ;')
    a(length,'@n = strlen ( @s ) ;')
    a(ret,'return 0 ;')
    s,i,n,width,rc=[a[k] for k in ('s','i','n','m','rc')]
    lit,=capture(width+r'=strlen\(("[a-zA-Z0-9._+/@\-"]+")\);',norm(table))
    require(re.fullmatch(r'(?:"[^"]*")+',lit),'alphabet literals')
    alphabet=ast.literal_eval(lit)
    require(0<len(alphabet)<2**31,'alphabet extent')
    fields=norm(loop)
    member,cut=capture('for\\('+i+'=0;'+i+'<'+n+';'+i+r'\+\+\)\{if\((\w+)\('+s+r'\['+i+r'\],'+re.escape(lit)+','+width+
        r'\)==0\)\{'+rc+r'=(\w+)\('+s+','+i+',1\\);if\\('+rc+'==-1\\)return-1;--'+n+';--'+i+r';\}\}',fields)
    f,b=ctx.get('c',a['length'])
    require(types(f)==['const char *'] and f['return_type']=='int','length signature')
    mx,=capture(r'\{returnstrlen\('+params(f)[0]+r'\)<=(\w+);\}',norm(b))
    num,=re.findall(r'static\s+const\s+size_t\s+'+mx+r'\s*=\s*sizeof\(char\)\s*\*\s*([1-9]\d*)\s*;',ctx.unit)
    limit=int(num);require(limit<2**31,'index conversion')
    f,b=ctx.get('c',member)
    require(types(f)==['const char','const char *','size_t'] and f['return_type']=='int','membership signature')
    q=Binder(f,'ch bytes n')
    q(b,'{ size_t @i ; for ( @i = 0 ; @i < @n ; @i ++ ) if ( ( char ) @bytes [ @i ] == @ch ) return 1 ; return 0 ; }')
    f,b=ctx.get('c',cut)
    require(types(f)==['char *','int','int'] and f['return_type']=='int','deletion signature')
    q=Binder(f,'s start step')
    local,measure,check,negative,over,shift,ret=children(b)
    q(local,'size_t @n ;');q(measure,'@n = strlen ( @s ) ;')
    q(check,'if ( ( int ) @n < 0 || ( int ) @n > @max ) return - 1 ;')
    require(len(re.findall(r'static\s+const\s+int\s+'+q['max']+r'\s*=\s*\(unsigned int\)\s*-\s*1\s*>>\s*1\s*;',ctx.unit))==1,'length guard')
    q(negative,'if ( @step < 0 ) @step = @n - @start + 1 ;')
    q(over,'if ( @start + @step > ( int ) @n ) @step = @n - @start ;')
    move='@s + @start , @s + @start + @step , @n - @step + 1 - @start'
    q(shift,'__builtin___memmove_chk ( '+move+' , __builtin_object_size ( @s + @start , 0 ) ) ;'
       if '__builtin___memmove_chk' in norm(shift) else 'memmove ( '+move+' ) ;')
    q(ret,'return @step ;')
    r,b=ctx.target('rust')
    if '.filter(' not in norm(b):
        mod,name=capture(r'\{(\w+)::(\w+)\('+params(r)[0]+r'\)\}',norm(b))
        r,b=ctx.get('rust',name)
        require(r['file']=='src/'+mod+'.rs' and types(r)==['&str'] and r['return_type']=='Option<String>','module binding')
    q=Binder(r,'s')
    q(b,'{ if @s . len ( ) > @max { return None ; } Some ( @s . chars ( ) . filter ( | @ch | @accept ( * @ch ) ) . collect ( ) ) }')
    num,=re.findall(r'\bconst\s+'+q['max']+r'\s*:\s*usize\s*=\s*([1-9]\d*)\s*;',ctx.path('rust',r).read_text())
    f,b=ctx.get('rust',q['accept'])
    require(f['file']==r['file'] and types(f)==['char'] and f['return_type']=='bool','scalar predicate')
    v,=params(f)
    lits,=capture(r'\{'+v+r'\.is_ascii_digit\(\)\|\|'+v+r'\.is_ascii_alphabetic\(\)\|\|matches!\('+v+r",('[ -~]'(?:\|'[ -~]')*)\)\}",norm(b))
    specials=[ord(x[1]) for x in lits.split('|')]
    total,n,i,j,x,t=z.Ints('length live prefix index byte scalar')
    dom=z.And(0<=total,total<2**63-1)
    inv=z.And(dom,total<=limit,n<=total,i>=0,i<=n)
    step=z.And(inv,i<n)
    keep=z.Or(*[x==ord(a) for a in alphabet])
    def accept(x):return z.Or(z.And(48<=x,x<=57),z.And(65<=x,x<=90),z.And(97<=x,x<=122),*[x==y for y in specials])
    # In UTF-8 every byte of a non-ASCII scalar has its high bit set.
    utf=z.Or(z.And(t==x,0<x,x<128),z.And(128<=t,t<=0x10ffff,128<=x,x<256))
    delta=z.If(keep,0,1)
    n1=n-delta
    # Dec/Inc cancellation uses unsigned size_t, even for position zero.
    next_i=z.If(keep,i+1,((i-1)%2**64+1)%2**64)
    old=z.Array('unread',z.IntSort(),z.IntSort())
    seen=z.And(0<=j,j<=total,z.Implies(j>=n,old[j]==0),old[n]==0)
    post=z.If(z.And(z.Not(keep),i<=j,j<n),old[j+1],old[j])
    expected=z.If(j>=n1,0,z.If(j<i,old[j],old[j+delta]))
    return dict(inputs='NUL-free UTF-8 of any representable length paired with an exclusive C buffer including the terminator. All bytes initialized. Standard UTF-8 iteration and overlapping memmove semantics.',
       observations='C returns -1 iff Rust returns None, leaving rejected input untouched. Otherwise return zero with filtered bytes equal to Some(String) and all remaining bytes through the original NUL zero. Unchanged disjoint frame.',
       alphabet=alphabet,limit=limit,rank='remaining original bytes then alphabet length',model='sequence filter with shrinking heap extent'),{
       'domain':dom,'domain-reject':z.And(dom,total>limit),'domain-zero':z.And(inv,total==0),
       'domain-delete':z.And(step,utf,z.Not(keep),i==0),'domain-retain':z.And(step,utf,keep),
       'domain-last':z.And(step,utf,i==n-1),
       'membership':z.And(utf,keep!=accept(t)),'threshold':z.And(dom,(total>limit)!=(total>int(num))),
       'memory-safety':z.And(step,z.Or(n>=2**31,i+1>n,n-1+1-i<=0,i+1+(n-i)>total+1,i+(n-i)>total)),
       'induction':z.And(step,z.Or(next_i<0,next_i>n1,n1>total,n1-next_i!=n-i-1)),
       'query':z.And(step,seen,post!=expected)}

