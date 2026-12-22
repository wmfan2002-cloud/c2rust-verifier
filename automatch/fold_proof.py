"""Extract fail-fast effect streams of recursive multiway folds.
Induction on the disjoint child heap and on the number of unvisited slots.
An event carries the exact item or subtree index. No assumption of equal
callback results for different items or differently ordered invocations.
"""
import re
import z3 as z
from .family_proof import children,norm,txt,at,one,require
from .decision_ir import un
from .token_fold import params,types,capture

class Fold:
    def __init__(self,src,lang):
        self.src=src;self.lang=lang;self.r=lang=='rust'
        fn,ast=src.target(lang);self.name=fn['name']
        if self.r:
            self.node,self.invoke=params(fn)
            self.nt,=capture(r'&(\w+)<T>',types(fn)[0])
            require(types(fn)[1]=='&mut F' and fn['return_type']=='bool','visitor signature')
            require(re.search(r'<F:FnMut\(&T\)->bool>',norm(ast.parent)),'callback type')
        else:
            self.tree,self.node,self.invoke,self.context=params(fn)
            a,b,c,d=types(fn)
            require(a.startswith('const struct ') and b.startswith('struct ') and c=='bool (*)(const void *, void *)'
                    and d=='void *' and fn['return_type']=='bool','C callback type')
            self.nt=b[:-2];self.tt=a[6:-2]
        first,*rest=children(ast)
        cond=un(first)
        require(cond.type in ('if_statement','if_expression') and at(cond,'alternative') is None,'leaf distinction')
        self.leaf,=capture(self.node+(r'\.' if self.r else '->')+r'(\w+)',norm(un(at(cond,'condition'))))
        self.view={'leaf':self.leaf}
        self.parts=[self.path(children(at(cond,'consequence'))),self.path(rest)]
        if self.r:
            from .extract import _mask_trivia
            fields=[m for p in (src.roots['rust']/'src').rglob('*.rs') for m in re.findall(
                r'\bstruct\s+'+self.nt+r'<T>\s*\{([^{}]*)\}',_mask_trivia(p.read_text()))]
            require(len(fields)==1,'ambiguous Rust node')
            for role,ty in [('leaf','bool'),('values','Vec<T>'),('children','Vec<'+self.nt+'<T>>')]:
                require(re.search(r'\b'+self.view[role]+r'\s*:\s*'+ty+r'\s*[,}]',fields[0]+'}'),'Rust field type')
        else:
            decl,=re.findall(r'\b'+self.nt+r'\s*\{([^{}]*)\}',src.unit)
            for pat in [r'_Bool\s+'+self.leaf+r'\s*;',r'char\s*\*'+self.view['values']+r'\s*;',
                        self.nt+r'\s*\*'+self.view['children']+r'\[\]\s*;']:
                require(re.search(r'\b'+pat,decl),'C node shape')
            self.bits=int(capture(r'.*size_t'+self.view['count']+r':(\d+);.*',re.sub(r'\s','',decl))[0])
            require(1<=self.bits<=32,'counter representation')
            require(re.search(r'\bsize_t\s+'+self.view['stride']+r';',src.unit),'size type')
    def field(self,k,v):
        require(self.view.setdefault(k,v)==v,'inconsistent field')
    def event(self,a,idx,item,tail=False):
        a=un(a)
        if tail:
            if a.type in ('return_expression','return_statement'):a=one(a)
            if norm(a)==('true' if self.r else '1'):return []
            call=a
        else:
            require(a.type in ('if_statement','if_expression') and not at(a,'alternative'),'unexpected loop effect')
            cond=un(at(a,'condition'));failure=at(a,'consequence')
            if failure.type in ('block','compound_statement'):failure=one(failure)
            require(cond.type=='unary_expression' and norm(cond).startswith('!') and
                norm(un(failure))==('returnfalse' if self.r else 'return0;'),'callback rejection not propagated')
            call=one(cond)
        require(call.type=='call_expression','invalid effect')
        f=norm(at(call,'function'));args=[norm(x) for x in children(at(call,'arguments'))]
        if f==self.invoke:
            if self.r:
                val,=args
                if item:require(val==item,'visitor variable')
                else:self.field('values',capture('&'+self.node+r'\.(\w+)\['+idx+r'\]',val)[0])
            else:
                value,data=args
                require(data==self.context,'visitor context')
                callee,=capture(r'(\w+)\(\(void\*\)'+self.tree+','+self.node+','+idx+r'\)',value)
                fn,ast=self.src.get('c',callee)
                require(types(fn)==[self.tt+' *',self.nt+' *','size_t'] and fn['return_type']=='void *','slot accessor ABI')
                t,n,i=params(fn)
                expr=one(one(ast))
                field,stride=capture(n+r'->(\w+)\+'+t+r'->(\w+)\*'+i,norm(expr))
                self.field('values',field);self.field('stride',stride)
            require(idx is not None,'missing item index')
            return [('item','i')]
        require(f==('Self::' if self.r else '')+self.name,'nonrecursive event')
        if self.r:
            edge,cb=args;require(cb==self.invoke,'visitor replaced')
            name,index=capture('&'+self.node+r'\.(\w+)\[(.+)\]',edge)
            extent=self.node+'.'+self.view['values']+'.len()'
        else:
            t,edge,cb,context=args
            require((t,cb,context)==(self.tree,self.invoke,self.context),'recursive arguments')
            name,index=capture(self.node+r'->(\w+)\[(.+)\]',edge)
            extent=self.node+'->'+self.view['count']
        self.field('children',name)
        if index==extent:return [('child','n')]
        require(idx and not item and index in (idx,idx+'+1'),'invalid child projection')
        return [('child','i' if index==idx else 'i+1')]
    def path(self,seq):
        seq=list(seq)
        before=[]
        while seq and un(seq[0]).type in ('if_statement','if_expression'):
            before+=self.event(seq.pop(0),None,None)
        op=un(seq.pop(0));item=None
        if self.r:
            require(op.type=='for_expression','Rust iteration')
            idx=txt(at(op,'pattern'))
            target=norm(at(op,'value'));reverse=target.endswith('.rev()')
            if reverse:target=target[:-6]
            if target.startswith('(') and target.endswith(')'):target=target[1:-1]
            if target.startswith('0..'):v,=capture(r'0\.\.'+self.node+r'\.(\w+)\.len\(\)',target)
            else:
                item=idx
                if target.startswith('&'):v,=capture('&'+self.node+r'\.(\w+)',target)
                else:v,=capture(self.node+r'\.(\w+)\.iter\(\)',target)
            self.field('values',v)
            ops=children(at(op,'body'))
        elif op.type=='for_statement':
            idx,=capture(r'size_t(\w+)=0;',norm(at(op,'initializer')))
            count,=capture(idx+'<'+self.node+r'->(\w+)',norm(at(op,'condition')))
            self.field('count',count)
            require(norm(at(op,'update')) in (idx+'++','++'+idx),'cursor step')
            reverse=False;ops=children(at(op,'body'))
        else:
            idx,count=capture(r'size_t(\w+)='+self.node+r'->(\w+)-1;',norm(op))
            self.field('count',count)
            loop=seq.pop(0);require(loop.type=='while_statement' and norm(at(loop,'condition'))=='(1)','reverse guard')
            *ops,test,advance=children(at(loop,'body'))
            require(norm(test)=='if('+idx+'==0)break;' and norm(advance)==idx+'--;','reverse progress')
            reverse=True
        require(idx.isidentifier() and idx not in (self.node,self.invoke),'loop variable')
        events=[effect for operation in ops for effect in self.event(operation,idx,item)]
        last,=seq
        return dict(reverse=reverse,before=before,body=events,after=self.event(last,None,None,True))

def derive(src,m):
    left,right=Fold(src,'c'),Fold(src,'rust')
    k,n,sub,other,width=z.Ints('completed slots child_size sibling_size stride')
    size=1+sub+other
    pre=z.And(k>=0,k<n,n<2**left.bits,sub>0,other>=0,width>0,n*width<2**63)
    mismatch=[];safety=[];progress=[]
    for leaf,(a,b) in enumerate(zip(left.parts,right.parts)):
        for phase in ('before','body','after'):
            seq=a[phase];seq2=b[phase]
            require(len(seq)==len(seq2),'different effect counts')
            for (typ,slot),(typ2,slot2) in zip(seq,seq2):
                require(typ==typ2 and (typ!='child' or leaf==1),'unpaired effect')
                def index(side,name):
                    i=n-1-k if side['reverse'] else k
                    require(phase=='body' or name=='n','cursor used outside loop')
                    return {'n':n,'i':i,'i+1':i+1}[name]
                x=index(a,slot);y=index(b,slot2)
                mismatch.append(x!=y)
                for j in (x,y):
                    safety.extend([j<0,j>n if typ=='child' else j>=n])
                    if typ=='item':safety.append((j+1)*width>n*width)
                    else:progress.append(sub>=size)
        progress.extend([n-(k+1)>=n-k,k+1>n,k+1>=2**64])
    # Each primitive returns false immediately on failure, otherwise the
    # continuation runs on the same visitor state (structural induction).
    goals={'domain':pre,'domain-last':z.And(pre,k==n-1),'domain-internal':z.And(pre,n>1,k+1<n),
           'memory-safety':z.And(pre,z.Or(*safety)),'query':z.And(pre,z.Or(*mismatch)),
           'descent':z.And(pre,z.Or(*progress))}
    return dict(inputs='Paired finite disjoint nonempty multiway nodes. Each node has 1..'+str(2**left.bits-1)+
        ' initialized aligned contiguous items and either no child or exactly one more child than items. Valid stride, nonoverflowing storage, no mutation or reentry into tree. Corresponding total callbacks preserve the borrowed tree and have identical effects on paired inputs and context.',
        observations='Same ordered item path and index trace including first callback failure, callback state, Boolean result and immutable heap frame. Sufficient stack. Parametric source traversal with u8 compilation probe.',
        rank='strict descendant node count, then remaining items',c=left.parts,rust=right.parts,c_fields=left.view,rust_fields=right.view),goals

