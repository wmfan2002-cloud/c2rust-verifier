"""Induction for delimiter folds over optional UTF-8 byte sequences.

The step compares arbitrary tokens. A fresh comparison result stands for
the next pair only on a strict suffix. Prefix order is the standard unsigned
byte lexicographic library operation. Numeric parsing uses the C locale.
"""
from .decision_ir import *
from dataclasses import dataclass

def capture(p,s):
    m=re.fullmatch(p,s)
    require(m is not None,'unsupported operation '+s[:100])
    return m.groups()
def params(fn):return [x['name'] for x in fn['params']]
def types(fn):return [x['type'] for x in fn['params']]
def bind(n):
    require(n.type=='let_declaration' and at(n,'pattern').type=='identifier','expected binding')
    return txt(at(n,'pattern')),at(n,'value')
def check_numeric(ctx,name,goals):
    # Parse a decimal fold into whitespace, sign, digit and saturating
    # accumulator operations. Compute the radix from the source transition.
    fn,block=ctx.get('rust',name)
    require(types(fn)==['&str'] and fn['return_type']=='Option<i32>','decimal result')
    s,=params(fn)
    a=children(block)
    if a and a[0].type=='use_declaration':
        require(norm(a.pop(0))=='usestd::ffi::c_long;','long type')
    empty,strip,sign,tail,none,init,loop,final=a
    raw,stripval=bind(strip);neg,signval=bind(sign);digits,tailval=bind(tail);acc,zero=bind(init)
    require(len({raw,neg,digits,acc,s})==5,'shadowed decimal state')
    require(norm(empty)=='if'+s+'.is_empty(){returnSome(0);}' and norm(none)=='if'+digits+'.is_empty(){returnNone;}','empty token behavior')
    whitespace,=capture(s+r'\.trim_start_matches\((\[.*\])\)',norm(stripval))
    require(sorted(ast.literal_eval(whitespace))==sorted(' \n\t\r\v\f'),'whitespace class')
    require(norm(signval)==raw+".starts_with('-')" and
        norm(tailval)==raw+".strip_prefix(['+','-']).unwrap_or("+raw+')','decimal sign')
    require(norm(at(init,'type')) in ('c_long','i64') and norm(zero)=='0','signed accumulator')
    step=un(loop);ch=txt(at(step,'pattern'))
    require(step.type=='for_expression' and norm(at(step,'value'))==digits+'.bytes()','byte induction')
    guard,project,update=children(at(step,'body'))
    require(norm(guard)=='if!'+ch+'.is_ascii_digit(){returnNone;}','digit predicate')
    digit,projection=bind(project)
    require(len({ch,neg,acc,digit})==4 and norm(projection) in (f"c_long::from({ch}-b'0')",f"i64::from({ch}-b'0')"),'digit value')
    u=un(update)
    require(u.type=='assignment_expression' and norm(at(u,'left'))==acc,'nonlocal fold update')
    decision=at(u,'right')
    require(decision.type=='if_expression' and norm(at(decision,'condition'))==neg,'sign branch')
    require(norm(final)=='Some('+acc+'asi32)','narrowing')
    x,d=z.Ints('decimal_value decimal_digit')
    lo,hi=-2**63,2**63-1
    def clamp(v):return z.If(v<lo,lo,z.If(v>hi,hi,v))
    for negative,k in [(True,'consequence'),(False,'alternative')]:
        op=norm(one(un(at(decision,k))))
        radix,action=capture(acc+r'\.saturating_mul\((\d+)\)\.saturating_(add|sub)\('+digit+r'\)',op)
        term=clamp(clamp(x*int(radix))+(d if action=='add' else -d))
        math=clamp(10*x+(-d if negative else d))
        pre=z.And(lo<=x,x<=hi,d>=0,d<10,x<=0 if negative else x>=0)
        goals['decimal-'+k]=z.And(pre,z.Or(term!=math,term>0 if negative else term<0))
    # Clamping is absorbing for runs of digits of the same sign.
    goals['decimal-absorption']=z.And(d>=0,d<10,z.Or(clamp(lo*10-d)!=lo,clamp(hi*10+d)!=hi))
    goals['domain-decimal']=z.And(x==0,d>=0,d<=9)

@dataclass
class Token:
    length:object
    numeric:object
    value:object
    more:object
    remain:object

def token(i):
    n,v,r=z.Ints('width%d signed%d remaining%d'%(i,i,i))
    return Token(n,z.Bool('numeric%d'%i),v,z.Bool('more%d'%i),r)

def option_cases(a):
    choices={}
    for pat,arm in match_arms(a):
        l,r=capture(r'\((None|Some\(\w+\)),(None|Some\(\w+\))\)',pat)
        key=l!='None',r!='None'
        require(key not in choices,'ambiguous arm')
        choices[key]=(arm,(l[5:-1],r[5:-1]))
    require(len(choices)==4,'partial optional match')
    return choices
def opt_ite(l,r,f):
    return ite(l,ite(r,f(True,True),f(True,False)),ite(r,f(False,True),f(False,False)))
def rust_identifier(ctx,name,tokens,lex,goals):
    fn,block=ctx.get('rust',name)
    require(types(fn)==['&str','&str'] and fn['return_type']=='i32','identifier signature')
    a,b=params(fn);x,y,match=children(block)
    l,left=bind(x);r,right=bind(y)
    parse,=capture(r'(\w+)\('+a+r'\)',norm(left))
    require(norm(right)==parse+'('+b+')' and len({l,r,a,b})==4,'symmetric numeric classification')
    check_numeric(ctx,parse,goals)
    m=un(match);require(norm(at(m,'value'))=='('+l+','+r+')','identifier input order')
    arms=option_cases(m);engine=Decision()
    def arm(i,j):
        n,(p,q)=arms[i,j]
        if i or j:
            env={}
            for param,t in zip((p,q),tokens):
                if param and param!='_':env[param]=t.value
            return engine.run([n],env)
        require(n.type=='match_expression' and norm(at(n,'value'))==a+'.as_bytes().cmp('+b+'.as_bytes())','byte order')
        res={k:engine.run([expr],{}) for k,expr in match_arms(n)}
        require(set(res)=={'Ordering::Less','Ordering::Equal','Ordering::Greater'},'order arms')
        return ite(lex<0,res['Ordering::Less'],ite(lex>0,res['Ordering::Greater'],res['Ordering::Equal']))
    return opt_ite(tokens[0].numeric,tokens[1].numeric,arm)

def rust_step(ctx,fn,block,ts,lex,goals,present,again):
    require(types(fn)==['Option<&str>']*2 and fn['return_type']=='i32','optional text signature')
    entry,*splits,init,loop=children(block)
    m=at(entry,'value')
    require(norm(at(m,'value'))=='('+','.join(params(fn))+')','optional input order')
    cases=option_cases(m)
    taken,bound=cases[True,True]
    require(norm(taken)=='('+','.join(bound)+')' and bound[0]!=bound[1],'unwrapped subjects')
    names=[txt(x) for x in children(at(entry,'pattern'))]
    require(len(names)==len(splits)==2 and len(set(names))==2,'sequence pair')
    delimiters=[];vectors=[]
    for p,node in zip(names,splits):
        v,x=bind(node);vectors.append(v)
        delim,=capture(p+r"\.split\(('.')\)\.collect\(\)",norm(x))
        require(norm(at(node,'type'))=='Vec<&str>','unrecognized split container')
        delimiters.append(ord(ast.literal_eval(delim)))
    idx,zero=bind(init)
    require(len(set([idx]+vectors+names))==5 and norm(zero)=='0','split index')
    lp=un(loop);require(lp.type=='loop_expression','missing iteration')
    step=un(one(at(lp,'body')))
    require(norm(at(step,'value'))=='('+','.join(v+'.get('+idx+')' for v in vectors)+')','unequal cursor')
    edges=option_cases(step)
    arm,args=edges[True,True]
    head,*middle,end=children(arm)
    res,call=bind(head)
    target,=capture(r'(\w+)\('+','.join(args)+r'\)',norm(call))
    require(norm(end)==idx+'+=1;' and res!=idx and args[0]!=args[1] and idx not in args,'bad iteration progress')
    require(all(x.type=='expression_statement' and un(x).type=='if_expression' and not at(un(x),'alternative')
                and un(one(at(un(x),'consequence'))).type=='return_expression' for x in middle),'unmodeled match continuation')
    v=rust_identifier(ctx,target,ts,lex,goals)
    engine=Decision()
    def absent(case):
        def val_(i,j):
            if i and j:return again
            a=case[i,j][0]
            require(a.type=='return_expression','nonterminal option branch')
            return engine.run([a],{})
        return val_
    null=opt_ite(*present,absent(cases))
    tail=opt_ite(ts[0].more,ts[1].more,absent(edges))
    return null,engine.run(middle,{res:v},tail),delimiters

class CToken(Decision):
    def __init__(self,ptrs,positions,ends,prefix,goals,domain):
        super().__init__()
        self.ptrs=ptrs;self.positions=positions;self.ends=ends;self.prefix=prefix;self.goals=goals;self.domain=domain
    def expr(self,n,e):
        n=un(n);s=norm(n)
        if s=='(void*)0':return z.IntVal(0)
        if s in self.ptrs:return self.ptrs[s]
        if n.type=='call_expression' and norm(at(n,'function'))=='strncmp':
            a,b,l=children(at(n,'arguments'))
            require([norm(a),norm(b)]==self.positions,'lex operands')
            width=self.expr(l,e)
            goal=z.If(self.ends[0]<self.ends[1],*self.ends)
            problem=z.And(self.domain,width!=goal)
            self.goals['prefix-bounds']=z.Or(self.goals.get('prefix-bounds',False),problem)
            return self.prefix
        return super().expr(n,e)

def c_step(ctx,fn,block,ts,prefix,goals,present,again,domain):
    require(types(fn)==['char *','char *'] and fn['return_type']=='int','pointer signature')
    roots=params(fn)
    ops=children(block)
    local={}
    while ops and ops[0].type=='declaration':
        a=ops.pop(0);ty=norm(at(a,'type'))
        for x in children(a)[1:]:
            name=norm(x)
            require(re.fullmatch(r'\w+',name) and ty=='int' or re.fullmatch(r'\*\w+',name) and ty=='char','local type')
            local[name.lstrip('*')]=ty
    guards=[]
    while ops and ops[0].type=='if_statement':
        g=ops.pop(0)
        require(not at(g,'alternative') and at(g,'consequence').type=='return_statement','null guard')
        text=norm(at(g,'condition'))
        for x in roots:
            text=text.replace(x+'==((void*)0)','~')
        require(text in ('(~&&~)','(~&&'+roots[0]+')','(~&&'+roots[1]+')','(~)'),'null test form')
        require(re.fullmatch(r'return-?[01];',norm(at(g,'consequence'))),'entry return')
        guards.append(g)
    require(len(ops)==6,'scanner prefix')
    pos=[];length=[];stop=[];delims=[]
    for j,key in enumerate(roots):
        p,=capture(r'(\w+)='+key+';',norm(ops[j]))
        l,=capture(r'(\w+)=strlen\('+key+r'\);',norm(ops[2+j]))
        require(local[p]=='char' and local[l]=='int','cursor type')
        pos.append(p);length.append(l)
    loop=ops[-2];require(loop.type=='while_statement' and norm(at(loop,'condition'))=='(1)','loop form')
    body=children(at(loop,'body'))
    for i,p in enumerate(pos):
        clause=body.pop(0)
        cond=norm(at(clause,'condition'))
        var,ch=capture(r'\(\((\w+)=strchr\('+p+r',"(.)"\[0\]\)\)==\(\(void\*\)0\)\)',cond)
        require(not at(clause,'alternative') and norm(at(clause,'consequence'))==var+'='+roots[i]+'+'+length[i]+';' and local[var]=='char','scan limit')
        delims.append(ord(ch));stop.append(var)
    values={};temps=set()
    for i,p in enumerate(pos):
        dst,tail=capture(r'(\w+)=strtol\('+p+r',&(\w+),10\);',norm(body.pop(0)))
        key,=capture(r'(\w+)='+tail+'=='+stop[i]+r'\?1:0;',norm(body.pop(0)))
        require(local[tail]=='char' and local[dst]==local[key]=='int' and dst!=key and dst not in values and key not in values,'parser variables')
        temps.add(tail);values.update({dst:ts[i].value,key:integer(ts[i].numeric)})
    roles=pos+stop+length+list(temps)
    require(len(set(roles))==len(roles) and not set(roles)&set(values),'role collision')
    for i in [0,1]:
        require(norm(body[-5+i])==pos[i]+'='+stop[i]+'+1;','nonprogress')
    # Only cursor equality and strict return/break branches may follow advance.
    tail=body[-3:]
    require(all(a.type=='if_statement' and not at(a,'alternative') and at(a,'consequence').type in ('break_statement','return_statement') for a in tail),'bad exit')
    env={k:None for k in local if local[k]=='int' and k not in length};env.update(values)
    step={}
    for j,t in enumerate(ts):
        step[stop[j]+'-'+pos[j]]=t.length
        step[pos[j]+'=='+roots[j]+'+'+length[j]+'+1']=z.Not(t.more)
    entry=CToken({},[],[],prefix,goals,domain)
    null=entry.run(guards,dict(zip(roots,[integer(x) for x in present])),again)
    # A null string cannot reach strlen.
    goals['null-safety']=z.And(z.Not(z.And(*present)),depends(null,again))
    require(not any(a.type not in ('if_statement','expression_statement') for a in body[:-5]),'unsupported comparator step')
    engine=CToken(step,pos,[t.length for t in ts],prefix,goals,domain)
    require(ops[-1].type=='return_statement','loop exit')
    after=engine.run([ops[-1]],{})
    finish=engine.run(tail,{'__break':after},again)
    # Each iteration redefines all live locals, leaving no implicit state.
    result=engine.run(body[:-5],env,finish)
    return null,result,delims

def depends(term,v):
    # The continuation can only occur as a terminal leaf. Distinguish it
    # from any integer result, including one coinciding with either probe.
    return z.substitute(term,(v,z.IntVal(-1)))!=z.substitute(term,(v,z.IntVal(1)))

def prove(ctx,cf,rf,goals):
    ts=[token(i) for i in (0,1)]
    prefix=z.Int('prefix_order');again=z.Int('suffix_answer')
    live=z.Bools('present0 present1')
    a,b=ts
    pre=z.And(*[z.And(t.length>=0,t.length<=t.remain,t.remain<=2147483647,
                      t.more==(t.length<t.remain),t.value>=-2**31,t.value<2**31) for t in ts],
              prefix>=-2**31,prefix<2**31,z.Or(again==-1,again==0,again==1))
    lex=ite(prefix!=0,prefix,a.length-b.length)
    tag=z.Int('universal_continuation')
    cn,ct,sep=c_step(ctx,*cf,ts,prefix,goals,live,tag,pre)
    rn,rt,rsep=rust_step(ctx,*rf,ts,lex,goals,live,tag)
    require(sep==rsep and all(chr(x) in '.,:;|/_' for x in sep) and sep[0]==sep[1],'incompatible or numeric delimiter')
    entry=depends(cn,tag);cont=depends(ct,tag)
    goals['option-entry']=z.Or(cn!=rn,entry!=z.And(*live),z.And(z.Not(entry),z.Or(cn< -1,cn>1)))
    goals['token-step']=z.And(pre,z.Or(ct!=rt,cont!=depends(rt,tag),z.And(z.Not(cont),z.Or(ct< -1,ct>1))))
    goals['domain-continue']=z.And(pre,cont)
    goals['domain-end']=z.And(pre,z.Not(cont))
    bad=[]
    for t in ts:
        rest=t.remain-t.length-1
        bad.extend([z.And(cont,z.Or(rest<0,rest>=t.remain)),t.length>t.remain,t.remain+1>=2**63,
                    (t.remain+1)*16>2**63-1])
    goals['suffix-rank']=z.And(pre,z.Or(*bad))
    goals['suffix-simulation']=z.And(pre,z.substitute(ct,(tag,again))!=z.substitute(rt,(tag,again)))
    return dict(delimiter=chr(sep[0]),rank='sum of remaining byte counts, strictly decreasing on continuation',
        library='C locale strtol with LP64 saturation, int narrowing modulo 2^32, unsigned byte prefix order. Valid UTF-8 with no interior NUL and byte length representable in signed int. Rust split preserves empty segments.')

