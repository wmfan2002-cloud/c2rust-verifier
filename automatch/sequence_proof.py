"""Pointwise framing and read-only scan induction over symbolically sized bytes."""
from .decision_ir import *
from .token_fold import params,types,capture
from .extract import _mask_trivia
import hashlib

def ctype(ctx):
    for name,effect in [('tolower','__tolower(_c)'),('toupper','__toupper(_c)'),('isdigit','__isctype(_c,0x00000400L)')]:
        if name in ctx.cdefs:
            definition,=ctx.cdefs[name]
            require(norm(definition)=='inlineint'+name+'(int_c){return('+effect+');}','unmodeled character operation')
    require('target' not in ctx.c.get('compile_flags',[]),'different host')
    return 'C locale, signed char. All executed ctype arguments are in the ISO C domain (0..127 or EOF as byte 255). Other negative arguments have undefined behavior. No locale or concurrent mutation.'
def convert(b,mode,impl):
    require(mode in ('upper','lower'),'invalid case conversion')
    lo=97 if mode=='upper' else 65
    if impl=='c':
        code=z.If(b<128,b,b-256)
        return z.If(code==-1,255,z.If(z.And(code>=lo,code<lo+26),code+(-32 if lo==97 else 32),code))
    return z.If(z.And(b-lo>=0,b-lo<=25),b+(32 if lo==65 else -32),b)
def frame(i,n,size,guard,step=1):
    return z.And(guard,z.Or(i<0,i>=n,i+step>size,n-i-step>=n-i))
def digit(ctx,c,cb,r,rb):
    owner,=params(c)
    require(types(c)[0].startswith('const ') and r['receiver']['type']=='&self','reader permissions')
    decl,assign,check,guard,loop,final=children(cb)
    p,=capture(r'constchar\*(\w+);',norm(decl))
    field,=capture(p+'='+owner+r'->(\w+);',norm(assign))
    require(re.fullmatch(r'\(__builtin_expect\(!\('+p+r'\),0\)\?__assert_rtn\(__func__,"[^"]+",\d+,"'+p+r'"\):\(void\)0\);',norm(check)),'pointer assertion')
    require(norm(guard)=='if(!isdigit(*'+p+'))return0;' and norm(loop)=='do'+p+'++;while(isdigit(*'+p+'));','positive digit scan')
    ch,=capture(r'return\*'+p+r"==('.');",norm(final))
    cur,first,run,result=children(rb)
    ix,pos=capture(r'letmut(\w+)=self\.(\w+);',norm(cur))
    arr,v=capture(r'if!self\.(\w+)\.get\('+ix+r'\)\.map\(\|(\w+)\|\2\.is_ascii_digit\(\)\)\.unwrap_or\(false\)\{returnfalse;\}',norm(first))
    capture(r'whileletSome\((\w+)\)=self\.'+arr+r'\.get\('+ix+r'\)\{if!\1\.is_ascii_digit\(\)\{break;\}'+ix+r'\+=1;\}',norm(run))
    delim,=capture(r'self\.'+arr+r'\.get\('+ix+r"\)\.copied\(\)==Some\(b('.')\)",norm(result))
    require(ch==delim and 0<ord(ch[1])<128,'sentinel/character conflict')
    ty=types(c)[0].removeprefix('const ').removesuffix(' *')
    decls=re.findall(r'typedef\s+struct\s*\{([^{}]*)\}\s*'+ty+r';',ctx.unit)
    require(len(decls)==1 and re.search(r'const\s+char\s*\*'+field+';',decls[0]),'pointer field')
    src=_mask_trivia(ctx.path('rust',r).read_text())
    require(re.search(r'\b'+arr+r":\s*&'\w+\s*\[u8\]",src) and re.search(r'\b'+pos+r':\s*usize\b',src),'slice representation')
    i,n,b=z.Ints('i length byte')
    pre=z.And(0<=i,i<=n,n<2**63,z.If(i==n,b==0,z.And(0<=b,z.Or(b<=127,b==255))))
    cval=z.If(b<128,b,b-256)
    cd=z.And(cval>=48,cval<=57);rd=z.And(i<n,b-48>=0,b-48<10)
    return dict(inputs=ctype(ctx)+' Non-null pointer to the remaining bytes and a readable sentinel at the end. Offset within a paired slice. Interior NULs are permitted.',
        observations='Same nonempty digit run and following delimiter predicate. No writes to the reader, source bytes or disjoint storage.',model='ctype_defined_only',
        projection=[field,arr,pos],rank='remaining bytes'),dict(domain=pre,**{
        'domain-end':z.And(pre,i==n),'domain-repeat':z.And(pre,cd),'memory-safety':z.And(pre,z.Or(z.And(cd,i==n),i>n)),
        'progress':frame(i,n,2**63-1,z.And(pre,cd)),
        'query':z.And(pre,z.Or(cd!=rd,z.And(z.Not(cd),(cval==ord(ch[1]))!=z.And(i<n,b==ord(delim[1])))))})
def tagged_length(ctx,helper):
    node,=ctx.cdefs[helper]
    body=at(node,'body')
    require(not body.has_error and norm(at(node,'type'))=='size_t','header accessor syntax')
    arg=norm(at(one(at(at(node,'declarator'),'parameters')),'declarator'))
    bind,switch,default=children(body)
    tag,=capture(r'unsignedchar(\w+)='+arg+r'\[-1\];',norm(bind))
    mask,=capture(tag+r'&(\d+)',norm(un(at(switch,'condition'))))
    shift=int(mask).bit_length()
    require(int(mask)==2**shift-1 and norm(default)=='return0;','tag mask')
    fields=[]
    for i,case in enumerate(children(at(switch,'body'))):
        require(case.type=='case_statement' and int(txt(at(case,'value')))==i,'tag cases')
        ret=children(case)[-1]
        require(len(children(case))==2 and ret.type=='return_statement','length projection')
        if not i:
            require(norm(one(ret))=='(('+tag+')>>'+str(shift)+')','embedded length');continue
        ty,field=capture(r'\(\(struct(\w+)\*\)\(\('+arg+r'\)-\(sizeof\(struct\1\)\)\)\)->(\w+)',norm(one(ret)))
        hdr,=re.findall(r'struct\s+__attribute__\s*\(\(__packed__\)\)\s+'+ty+r'\s*\{([^{}]*)\}',ctx.unit)
        width,=capture(r'uint(8|16|32|64)_t'+field+r';uint\1_t\w+;unsignedchar\w+;char\w+\[\];',re.sub(r'\s','',hdr))
        fields.append((i,ty,field,int(width)))
    require(fields and len(fields)<=int(mask),'tag coverage')
    return fields,shift

def mapped(ctx,c,cb,r,rb):
    owner,=params(c)
    defs,loop=children(cb)
    n,helper,ix=capture(r'size_t(\w+)=(\w+)\('+owner+r'\),(\w+);',norm(defs))
    require(norm(at(loop,'initializer'))==ix+'=0' and norm(at(loop,'condition'))==ix+'<'+n and norm(at(loop,'update'))==ix+'++','map iteration')
    ptr=owner+'['+ix+']'
    mode,=capture(re.escape(ptr)+r'=to(lower|upper)\('+re.escape(ptr)+r'\);',norm(at(loop,'body')))
    each=un(one(rb))
    require(each.type=='for_expression','Rust iteration')
    name=norm(at(each,'pattern'))
    arr,=capture(r'&mutself\.(\w+)',norm(at(each,'value')))
    op,=capture(r'\*'+name+'='+name+r'\.to_ascii_(lower|upper)case\(\);',norm(one(at(each,'body'))))
    require(re.search(r'\b'+arr+r'\s*:\s*Vec<u8>',ctx.path('rust',r).read_text()),'byte ownership')
    fields,shift=tagged_length(ctx,helper)
    i,j,l,b,flag=z.Ints('index observer length byte tag')
    pre=z.And(l>=0,l<2**63,0<=i,i<l,0<=b,z.Or(b<=127,b==255))
    newc=z.If(j==i,convert(b,mode,'c'),b);newr=z.If(j==i,convert(b,op,'rust'),b)
    embedded=z.And(flag>=0,flag<256,flag%(2**shift)==0,l==flag/(2**shift))
    return dict(inputs=ctype(ctx)+' Valid tagged header and unique Vec<u8> paired with every active byte. Embedded and external lengths must equal initialized data lengths. Any addressable length including zero.',
        observations='Each resulting byte, length, terminator and header frame. No allocation, no writes beyond the initialized data.',model='ctype_defined_only',
        header_views=fields,rank='length minus index'),dict(domain=pre,**{'domain-empty':z.And(embedded,l==0),
        'memory-safety':z.Or(frame(i,l,2**63-1,pre),z.And(embedded,z.Or(l<0,l>=2**(8-shift)))),
        'query':z.And(pre,newc!=newr)})
def derive(ctx,m):
    return (digit if m['form']=='digit_scan' else mapped)(ctx,*ctx.target('c'),*ctx.target('rust'))

