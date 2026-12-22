"""Small, total decision-tree fragment for two source languages.
No fallback value for unsupported nodes. Values are mathematical signed
integers only where the grammar permits comparisons, Boolean predicates
and literals. Arithmetic is handled by explicitly checked intrinsics.
"""
import re,operator,ast
import z3 as z
from .family_proof import one,at,norm,children,txt,require

def boolean(x):
    if z.is_bool(x):return x
    if isinstance(x,bool):return z.BoolVal(x)
    return x!=0

def integer(x):
    if z.is_bool(x):return z.If(x,1,0)
    if type(x)==bool:return z.IntVal(int(x))
    return x
def val(n):
    if re.fullmatch(r'-?\d+',n):
        require(abs(int(n))<2**31,'literal outside i32')
        return z.IntVal(int(n))
    if n in ('false','true'):return z.BoolVal(n=='true')
    if re.fullmatch(r"b?'[^'\\]'",n):return z.IntVal(ord(n[-2]))
    raise ValueError('unsupported literal '+n)
def ite(a,b,c):
    if z.is_bool(b) and z.is_bool(c):return z.If(boolean(a),b,c)
    return z.If(boolean(a),integer(b),integer(c))
def un(n):
    while n.type in ('parenthesized_expression','else_clause','expression_statement'):
        n=one(n)
    return n

class Decision:
    def __init__(self):
        self.steps=0
    def intrinsic(self,n,e):raise ValueError('unmodeled operation '+norm(n)[:72])
    def call(self,n,args,e):return self.intrinsic(n,e)
    def expr(self,n,e):
        self.steps+=1;require(self.steps<9000,'decision size limit')
        n=un(n);k=n.type;s=norm(n)
        if k in ('number_literal','integer_literal','char_literal','true','false','boolean_literal'):
            require(not re.fullmatch(r'-?0[0-9]+',s),'noncanonical number')
            return val(s)
        if k=='identifier':
            require(s in e and e[s] is not None,'uninitialized variable '+s)
            return e[s]
        if k=='unary_expression':
            if s.startswith('!'):return z.Not(boolean(self.expr(one(n),e)))
            if s.startswith('-'):return val(s)
        if k=='binary_expression':
            op=txt(at(n,'operator'))
            if op in ('&&','||'):
                require(not re.search(r'(?<![=<>!])=(?!=)',s),'effects in short circuit')
                return (z.And if op=='&&' else z.Or)(*[boolean(self.expr(x,e)) for x in children(n)])
            if op in ('==','!=','<','>','<=','>='):
                x,y=[integer(self.expr(a,e)) for a in children(n)]
                require(z.is_arith(x) and z.is_arith(y),'noninteger comparison')
                return {'==':operator.eq,'!=':operator.ne,'<':operator.lt,'>':operator.gt,'<=':operator.le,'>=':operator.ge}[op](x,y)
        if k=='conditional_expression':
            return ite(*(self.expr(a,e.copy()) for a in children(n)))
        if k=='assignment_expression':
            lhs=at(n,'left');require(lhs.type=='identifier' and norm(lhs) in e and txt(at(n,'operator'))=='=','write outside local frame')
            q=self.expr(at(n,'right'),e);e[norm(lhs)]=q
            return q
        if k=='call_expression' and at(n,'function').type in ('identifier','scoped_identifier'):
            return self.call(norm(at(n,'function')),[self.expr(a,e) for a in children(at(n,'arguments'))],e)
        if k=='field_expression':
            rec=self.expr(children(n)[0],e)
            require(type(rec)==dict and '->' not in s,'unknown pointer projection')
            return rec[txt(at(n,'field'))]
        if k in ('if_expression','block','match_expression'):return self.run([n],e.copy())
        return self.intrinsic(n,e)
    def arms(self,n,e):
        raise ValueError('unmodeled pattern')
    def run(self,body,e,default=None):
        def step(i,env):
            if i>=len(body):
                require(default is not None,'missing return')
                return default
            orig=body[i];a=un(orig);k=a.type
            if k in ('block','compound_statement'):
                return self.run(children(a)+body[i+1:],env,default)
            if k in ('if_statement','if_expression'):
                cond=self.expr(at(a,'condition'),env)
                def branch(x):
                    return self.run(([x] if x else [])+body[i+1:],env.copy(),default)
                return ite(cond,branch(at(a,'consequence')),branch(at(a,'alternative')))
            if k in ('return_statement','return_expression'):return self.expr(one(a),env)
            if k=='break_statement':
                require(default is not None and '__break' in env,'invalid break')
                return env['__break']
            if k=='let_declaration':
                pat=at(a,'pattern')
                require(pat.type=='identifier' and at(a,'type') is None,'unmodeled binding')
                # Linear Rust shadowing is sequential substitution. A nested
                # lexical scope would need restoring its outer environment.
                require(a.parent.parent.type=='function_item','nested binding')
                env[txt(pat)]=self.expr(at(a,'value'),env)
                return step(i+1,env)
            if k=='declaration':
                require(txt(at(a,'type'))=='int' and all(b.type=='identifier' for b in children(a)[1:]),'unsupported local type')
                for x in children(a)[1:]:
                    require(txt(x) not in env,'shadowing');env[txt(x)]=None
                return step(i+1,env)
            if k in ('assignment_expression','compound_assignment_expr'):
                self.expr(a,env)
                return step(i+1,env)
            if k=='match_expression':
                require(i==len(body)-1,'nonterminal match')
                return self.arms(a,env)
            require(i==len(body)-1 and not txt(orig).endswith(';'),'unexpected decision '+norm(orig)[:60])
            return self.expr(a,env)
        return step(0,e.copy())

def match_arms(n):
    require(n.type=='match_expression','expected match')
    result=[]
    for arm in children(at(n,'body')):
        require(arm.type=='match_arm' and len(children(arm))==2 and not at(at(arm,'pattern'),'condition'),'guarded match')
        result.append((norm(at(arm,'pattern')),at(arm,'value')))
    return result

