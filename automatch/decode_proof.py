"""Translation validator for table decoders with two literal escape forms.
Frontier variables denote the full remaining input/output, including the
capacity-exhaustion path. A single symbolic byte observes the entire frame.
"""
import ast,hashlib,json,re
import z3 as z
from .family_proof import children,at,txt,norm,require,one
from .token_fold import params,capture
from .decision_ir import un

def table(src,cname,rname):
    text,=re.findall(r'static\s+char\s*\*\s*'+cname+r'\s*\[\s*(\d+)\s*\]\s*=\s*\{([^{}]*)\}',src.unit)
    n=int(text[0])
    require(n<=256 and re.fullmatch(r'(?:\s*"(?:[^"\\]|\\[nrt"\\])*"\s*,?)+\s*',text[1]),'nonliteral dictionary')
    left=[s.encode('ascii') for s in ast.literal_eval('['+text[1]+']')]
    file=src.path('rust',src.r)
    mod,=re.findall(r'\buse\s+crate::(\w+)::'+rname+';',file.read_text())
    target=src.roots['rust']/'src'/(mod+'.rs')
    count,arr=re.fullmatch(r'\s*(?:pub\s+)?static\s+'+rname+r'\s*:\s*\[&\[u8\];\s*(\d+)\]\s*=\s*(\[[&\d,\s\[\]]*\])\s*;\s*',target.read_text()).groups()
    right=[bytes(t) for t in ast.literal_eval(arr.replace('&',''))]
    require(n==len(left)==len(right)==int(count) and right==left and all(s and b'\0' not in s for s in left),'codebook mismatch')
    return dict(entries=n,sha256=hashlib.sha256(json.dumps([x.hex() for x in left]).encode()).hexdigest(),max_width=max(map(len,left)))

def branches(node,tag):
    a=un(node);result=[]
    while a.type in ('if_statement','if_expression'):
        code,=capture(re.escape(tag)+r'==(\d+)',norm(un(at(a,'condition'))))
        result.append((int(code),children(at(a,'consequence'))))
        a=un(at(a,'alternative'))
    result.append((None,children(a)))
    return result

def copy_op(s,dest,src,n):
    require(s in ('memcpy('+dest+','+src+','+n+');',
        '__builtin___memcpy_chk('+dest+','+src+','+n+',__builtin_object_size('+dest+',0));'),'unverified copy')
def plus(expr,bindings):
    def term(s):
        if s in bindings:return bindings[s]
        require(s.isdigit() and int(s)<65536,'unmodeled increment')
        return int(s)
    return sum(term(x) for x in expr.split('+'))

def c_program(fn,body,size,byte):
    data,n,out,cap=params(fn);a,b,c,loop,ret=children(body)
    p,=capture(r'unsignedchar\*(\w+)=\(unsignedchar\*\)'+data+';',norm(a))
    base,=capture(r'char\*(\w+)='+out+';',norm(b))
    maxout,=capture(r'int(\w+)='+cap+';',norm(c))
    require(loop.type=='while_statement' and norm(un(at(loop,'condition')))==n and norm(ret)=='return'+out+'-'+base+';','remaining length loop')
    ops=[];name=None
    for code,arm in branches(one(at(loop,'body')),'*'+p):
        items=list(map(norm,arm));names={}
        if code is None:
            word,name=capture(r'char\*(\w+)=(\w+)\[\*'+p+r'\];',items.pop(0))
            width,=capture(r'int(\w+)=strlen\('+word+r'\);',items.pop(0))
            names[width]=size;payload='dictionary'
        elif arm[0].type=='declaration':
            width,bias=capture(r'int(\w+)=\(\*\('+p+r'\+1\)\)\+(\d+);',items.pop(0))
            names[width]=byte+int(bias);payload='span'
        else:width='1';payload='single'
        require(items.pop(0)=='if('+cap+'<'+width+')return'+maxout+'+1;','capacity return')
        copy,od,oc,inc,dec=items
        if payload=='single':
            require(copy=='*'+out+'=*('+p+'+1);' and od==out+'++;' and oc==cap+'--;','literal copy')
        else:
            copy_op(copy,out,p+'+2' if payload=='span' else word,width)
            require(od==out+'+='+width+';' and oc==cap+'-='+width+';','output movement')
        if inc==p+'++;':require(dec==n+'--;','input movement');move='1'
        else:
            move,=capture(p+r'\+=(.+);',inc)
            require(dec==n+'-='+move+';','input movement')
        ops.append((code,payload,plus(width,names),plus(move,names)))
    return name,ops

def rust_program(fn,body,size,byte):
    source,out=params(fn)
    a,b,loop,ret=children(body)
    i,j=[capture(r'letmut(\w+)=0usize;',norm(t))[0] for t in (a,b)]
    loop=un(loop)
    require(loop.type=='while_expression' and norm(at(loop,'condition'))==i+'<'+source+'.len()' and norm(ret)==j+'asi32','output length result')
    tag,body=children(at(loop,'body'))
    ch,=capture(r'let(\w+)='+source+r'\['+i+r'\];',norm(tag))
    ops=[];name=None
    for code,arm in branches(body,ch):
        items=list(map(norm,arm));names={}
        error='{return'+out+'.len()asi32+1;}'
        if code is None:
            word,name=capture(r'let(\w+)=(\w+)\['+ch+r'asusize\];',items.pop(0))
            width,=capture(r'let(\w+)='+word+r'\.len\(\);',items.pop(0))
            names[width]=size;payload='dictionary'
        else:
            require(items.pop(0)=='if'+i+'+2>'+source+'.len()'+error,'literal length check')
            if items[0].startswith('let'):
                width,bias=capture(r'let(\w+)='+source+r'\['+i+r'\+1\]asusize\+(\d+);',items.pop(0))
                names[width]=byte+int(bias);payload='span'
            else:width='1';payload='single'
        bounds=i+'+2+'+width+'>'+source+'.len()||' if payload=='span' else ''
        require(items.pop(0)=='if'+bounds+j+'+'+width+'>'+out+'.len()'+error,'capacity exit')
        copy,advance,inc=items
        if payload=='single':
            require(copy==out+'['+j+']='+source+'['+i+'+1];','single-byte write')
        else:
            data='&'+source+'['+i+'+2..'+i+'+2+'+width+']' if payload=='span' else word
            require(copy==out+'['+j+'..'+j+'+'+width+'].copy_from_slice('+data+');','span write')
        require(advance==j+'+='+width+';','output cursor')
        move,=capture(i+r'\+=(.+);',inc)
        ops.append((code,payload,plus(width,names),plus(move,names)))
    return name,ops

def derive(src,m):
    k,b,remain,cap,total,j,old,v=z.Ints('entry_size length_byte remaining available capacity observer previous payload')
    left,cl=c_program(*src.target('c'),k,b)
    right,rl=rust_program(*src.target('rust'),k,b)
    book=table(src,left,right)
    require(len(cl)==len(rl)==3 and {t[0] for t in cl}=={book['entries'],book['entries']+1,None} and book['entries']+2==256,'tag partition')
    pre=z.And(k>=1,k<=book['max_width'],b>=0,b<256,total>=0,total<2**31-1,cap>=0,cap<=total,remain>=0,remain<=2**31-1)
    goals={'domain':pre,'domain-empty':z.And(pre,remain==0)}
    safety=[];diff=[];rank=[]
    for (code,kind,a,di),(tag,op,bw,dj) in zip(cl,rl):
        require((code,kind)==(tag,op),'different token semantics')
        base={'span':2,'dictionary':1,'single':1}[kind]
        record=base+(a if kind!='dictionary' else 0)
        valid=z.And(pre,remain>=record)
        suffix=str(kind)
        goals['domain-write-'+suffix]=z.And(valid,a<=cap)
        goals['domain-stop-'+suffix]=z.And(valid,a>cap)
        step=z.And(valid,a<=cap)
        safety.append(z.And(step,z.Or(di>remain,dj>remain,a<=0,bw>cap,total-cap+bw>total,di!=record,dj!=record)))
        rank.append(z.And(step,z.Or(remain-di>=remain,remain-dj>=remain)))
        # Every accessed input byte or dictionary entry is identical by
        # construction. A byte outside the write interval retains old state.
        before=total-cap
        cval=z.If(z.And(before<=j,j<before+a),v,old)
        rval=z.If(z.And(0<=j-before,j-before<bw),v,old)
        diff.extend([z.And(valid,(cap<a)!=(before+bw>total)),
            z.And(step,z.Or(di!=dj,cap-a!=total-(before+bw),cval!=rval))])
    goals.update({'memory-safety':z.Or(*safety),'query':z.Or(*diff),'strict-progress':z.Or(*rank)})
    return dict(inputs='Well-formed streams of literal, counted or dictionary tokens, with nonnegative int length. Disjoint writable output and immutable input. All capacities with representable int error status capacity+1. Dictionary initialized as declared.',
        observations='Output length or exact exhaustion status, written prefix and entire untouched suffix including the error path. All token bytes and addressable token counts under the ABI. Malformed input and C signed overflow excluded.',
        algorithm='Induction on remaining encoded length, symbolic output index',dictionary=book),goals

