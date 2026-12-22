"""Translation validation for buffered block expansion into an ASCII alphabet.
Infer chunk width, output stride, per-lane bit expressions, allocation
quantum, alphabet, tail length branches and padding from both programs.
No sample input or cryptographic property is used.
"""
from .ordered_proof import Binder
from .family_proof import at,norm,children,one,require,txt
from .decision_ir import un
from .token_fold import capture,params,types,bind
import z3 as z
import re,ast

def arithmetic(node,env,risks):
    """The common no-wrap fragment of C promoted int and Rust u8."""
    node=un(node);s=norm(node)
    if s in env:return env[s]
    if node.type in ('number_literal','integer_literal'):
        v=int(s,0)
        require(0<=v<=255,'byte mask')
        return z.BitVecVal(v,32)
    require(node.type=='binary_expression','unsupported bit operation')
    a=arithmetic(at(node,'left'),env,risks)
    b=arithmetic(at(node,'right'),env,risks)
    op=txt(at(node,'operator'))
    if op in ('<<','>>'):require(z.is_bv_value(b) and b.as_long()<8,'byte shift')
    value={'<<':lambda:a<<b,'>>':lambda:z.LShR(a,b),'&':lambda:a&b,'|':lambda:a|b,'+':lambda:a+b}[op]()
    risks.append(z.UGT(value,255))
    return value

def allocation(ctx,ty,malloc,grow,field):
    alloc,b=ctx.get('c',malloc)
    resize,r=ctx.get('c',grow)
    require(types(alloc)==[ty+' *'] and types(resize)==[ty+' *','size_t'] and
        alloc['return_type']==resize['return_type']=='int','allocation interface')
    x,=params(alloc);y,n=params(resize)
    prefix=x+'->'+field
    a,b0,count=capture(r'\{'+prefix+r'=malloc\(\(([1-9]\d*)\*([1-9]\d*)\)\);if\(!'+prefix+r'\)return-1;'+x+r'->(\w+)=1;return0;\}',norm(b))
    quantum=int(a)*int(b0)
    require(1<quantum<2**31,'invalid extent constant')
    p=y+'->'+field;k=y+'->'+count;cap='('+a+'*'+b0+')'
    g='('+n+'>'+k+'*'+cap+')'
    require(norm(r)=='{if'+g+'{while'+g+k+'++;'+p+'=realloc('+p+','+cap+'*'+k+');if(!'+p+')return-1;}return0;}','unsupported reserve')
    for unit in [ctx.unit,ctx.aux[alloc['file']]]:
        decl,=re.findall(r'typedef\s+struct\s+\w+\s*\{([^{}]*)\}\s*'+ty+r';',unit)
        require(re.sub(r'\s','',decl)=='char*'+field+';size_t'+count+';','inconsistent buffer layout')
    require(alloc['file']==resize['file'],'inconsistent allocator unit')
    return quantum

def derive(ctx,m):
    c,b=ctx.target('c')
    a=Binder(c,'src n')
    i,j,decl,output,buf,tmp,alloc,loop,tail,reserve,zero,ret=children(b)
    a(i,'int @i = 0 ;');a(j,'int @j = 0 ;');a(decl,'@ty @out ;');a(output,'size_t @pos = 0 ;')
    target,w=capture(r'unsignedchar(\w+)\[([1-9]\d*)\];',norm(buf))
    source,u=capture(r'unsignedchar(\w+)\[([1-9]\d*)\];',norm(tmp))
    width,k=int(w),int(u)
    require(1<k<width<=16 and width==k+1,'unsupported expansion')
    a.b.update(target=target,source=source)
    a(alloc,'if ( @alloc ( & @out ) == - 1 ) { return ( ( void * ) 0 ) ; }')
    require(loop.type=='while_statement','input cycle')
    a(at(loop,'condition'),'( @n -- )')
    take,full=children(at(loop,'body'))
    a(take,'@source [ @i ++ ] = * ( @src ++ ) ;')
    require(all(n.type=='if_statement' and not at(n,'alternative') for n in (full,tail)),'tail partition')
    a(at(full,'condition'),'( '+u+' == @i )')
    a(at(tail,'condition'),'( @i > 0 )')
    *regular,room,emit,reset=children(at(full,'consequence'))
    check='if ( @grow ( & @out , @pos + {} ) == - 1 ) return ( ( void * ) 0 ) ;'
    a(room,check.format(w))
    a(emit,'for ( @i = 0 ; @i < '+w+' ; ++ @i ) { @out . @ptr [ @pos ++ ] = @table [ @target [ @i ] ] ; }')
    a(reset,'@i = 0 ;')
    pad,*partial,emit,finish=children(at(tail,'consequence'))
    i,j,ptr,pos,out,table,grow=(a[key] for key in ('i','j','ptr','pos','out','table','grow'))
    require(norm(pad)=='for('+j+'='+i+';'+j+'<'+u+';++'+j+'){'+source+'['+j+"]=\'\\0\';}",'zero fill')
    a(emit,'for ( @j = 0 ; ( @j < @i + 1 ) ; ++ @j ) { '+check.format(1)+' @out . @ptr [ @pos ++ ] = @table [ @target [ @j ] ] ; }')
    retry='if('+grow+'(&'+out+','+pos+'+1)==-1)return((void*)0);'
    padchar,=capture(re.escape('while(('+i+'++<'+u+')){'+retry+out+'.'+ptr+'['+pos+"++]='")+r"([ -~])';\}",norm(finish))
    a(reserve,check.format(1))
    require(norm(zero)==out+'.'+ptr+'['+pos+"]=\'\\0\';",'output terminator')
    a(ret,'return @out . @ptr ;')
    quantum=allocation(ctx,a['ty'],a['alloc'],grow,ptr)
    letters,=re.findall(r'static\s+const\s+char\s+'+table+r'\[\]\s*=\s*\{([^{}]+)\}',ctx.unit)
    require(re.fullmatch(r"(?:\s*'[^'\\]'\s*,?)+\s*",letters),'alphabet constants')
    alphabet=''.join(ast.literal_eval('['+letters+']'))
    r,rb=ctx.target('rust')
    start,body,end=children(rb)
    result,init=bind(start);src,=params(r)
    require(norm(init)=='String::with_capacity(('+src+'.len()+'+str(k-1)+')/'+u+'*'+w+')' and norm(end)==result,'reserve expression')
    it=un(body);require(it.type=='for_expression' and norm(at(it,'value'))==src+'.chunks('+u+')','chunk stream')
    chunk=norm(at(it,'pattern'));require(chunk.isidentifier(),'chunk binding')
    sts=children(at(it,'body'))
    lanes=[]
    for h in range(k):
        x,v=bind(sts.pop(0))
        slot=chunk+'['+str(h)+']'
        require(norm(v)==(slot if h==0 else 'if'+chunk+'.len()>'+str(h)+'{'+slot+'}else{0}'),'padded lane')
        lanes.append(x)
    exprs=[bind(sts.pop(0)) for _ in range(width)]
    names=[n for n,_ in exprs]
    require(len(set(lanes+names+[result,chunk]))==len(lanes+names)+2,'shadowed block variable')
    *common,case=sts;case=un(case)
    require(case.type=='match_expression' and norm(at(case,'value'))==chunk+'.len()','remainder cases')
    arms=children(at(case,'body'))
    require([norm(at(t,'pattern')) for t in arms]==list(map(str,range(1,k)))+['_'],'incomplete remainder partition')
    rusttable,=capture(result+r'\.push\((\w+)\['+names[0]+r'asusize\]aschar\);',norm(common[0]))
    require(re.search(r'\buse\s+crate::'+rusttable+';',ctx.path('rust',r).read_text()),'unresolved alphabet')
    (count,chars),=re.findall(r'\bconst\s+'+rusttable+r'\s*:\s*&\[u8;\s*(\d+)\]\s*=\s*b"([^"\\]*)"\s*;',(ctx.roots['rust']/'src/lib.rs').read_text())
    require(ord(padchar)<128 and len(set(a.b[key] for key in ('i','j','pos','source','target','out','src','n')))==8,'buffer identities')
    require(alphabet==chars and 1<=len(chars)==int(count)<=255 and all(0<ord(x)<128 for x in chars),'alphabet agreement')
    goals={}
    X=[z.BitVec('lane_'+str(i),8) for i in range(k)]
    for size,arm in enumerate(arms,1):
        writes=common+children(at(arm,'value'))
        require(len(writes)==width,'output stride')
        for h,op in enumerate(writes):
            value=rusttable+'['+names[h]+'asusize]aschar' if h<size+1 else "'"+padchar+"'"
            require(norm(op)==result+'.push('+value+');','write order')
        env={}
        for h,x in enumerate(lanes):
            v=z.ZeroExt(24,X[h]) if h<size else z.BitVecVal(0,32)
            env[x]=env[source+'['+str(h)+']']=v
        risk=[];mismatch=[]
        for h,(st,(_,exp)) in enumerate(zip(regular if size==k else partial,exprs,strict=True)):
            op=un(st)
            require(op.type=='assignment_expression' and norm(at(op,'left'))==target+'['+str(h)+']' and txt(at(op,'operator'))=='=','lane write')
            left=arithmetic(at(op,'right'),env,risk);right=arithmetic(exp,env,risk)
            if h<=size:
                risk.extend([z.UGE(left,len(chars)),z.UGE(right,len(chars))])
                mismatch.append(left!=right)
        goals['lane-safety-'+str(size)]=z.Or(*risk)
        goals['lanes-'+str(size)]=z.Or(*mismatch)
    n,done,cp,ask=z.Ints('input_count complete_chunks pages request')
    # Euclidean division of the nonnegative Rust capacity expression.
    # An explicit quotient and remainder keep the product in linear arithmetic.
    blocks,mod=z.Ints('blocks remainder')
    quotient=z.And(n+k-1==blocks*k+mod,mod>=0,mod<k)
    total=blocks*width;maxmem=2**63-1
    # Largest allocatable integral page multiple.
    dom=z.And(quotient,n>=0,n<=maxmem,total+1<=(maxmem//quantum)*quantum)
    pre=z.And(dom,done>=0,done*k<=n)
    rem=n-done*k;offset=done*width
    need=z.And(dom,cp>=1,cp*quantum<=maxmem,ask>=1,ask<=total+1,ask>cp*quantum)
    goals.update({'domain':dom,'domain-zero':z.And(dom,n==0),'domain-resize':need,
        'memory-safety':z.And(pre,z.Or(n+k-1>=2**64,offset>total,z.And(rem>0,offset+width>total),total+1>maxmem)),
        'ownership':z.And(need,z.Or((cp+1)*quantum>maxmem,ask-(cp+1)*quantum>=ask-cp*quantum)),
        'progress':z.And(pre,rem>=k,z.Or(rem-k<0,rem-k>=rem,(done+1)*width!=offset+width)),
        'query':z.And(pre,rem<k,offset+z.If(rem>0,width,0)!=total)})
    for s in range(1,k+1):goals['domain-block-'+str(s)]=z.And(pre,rem==s)
    return dict(inputs='Any initialized byte slice including empty. Standard successful malloc/realloc and Vec allocation with rounded buffer and terminator addressable. No custom allocator.',
        observations='Identical logical ASCII output bytes, length, consumed input and unchanged caller frame. Fresh owned C allocation with trailing zero paired with the owned Rust string. Capacity and address private.',
        model='buffered block expansion',rank='remaining input, then reserve deficit',quantum=quantum,alphabet=alphabet,
        input_width=k,output_width=width,bindings=a.b),goals

