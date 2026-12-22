"""Paired depth-first search over arbitrary finite, exclusively owned binary trees.
Defunctionalize a returned borrow to a path: zero, root, child, or the
unique result path from a recursive call. Induct on the sum of node counts.
"""
import json,re
from .borrowed_heap import require,constant,function,V
from .extract import _mask_trivia
from .external_crate import NAME

def proposals(c,r):
    cp=[p['type'] for p in c.get('params',[])]
    if (len(cp)!=3 or cp[0]!=c.get('return_type') or cp[1:]!=['int','int']
        or not re.fullmatch(r'\w+ \*',cp[0]) or r.get('return_type') not in ('Option<&mut Self>', 'Option<&mut '+r.get('qualified_name','').partition('::')[0]+'>')
        or (r.get('receiver') or {}).get('type')!='&mut self'
        or [p['type'] for p in r.get('params',[])]!=['i32','i32']
        or not re.fullmatch(r'\w+::\w+',r.get('qualified_name',''))):return []
    if not all(f['name'] in f.get('callees',[]) for f in [c,r]):return []
    return [dict(kind='region_view',form='recursive_search',c_type=cp[0][:-2],owner=r['qualified_name'].split('::')[0])]

def adapters(c,r,m,cp,rp):
    ct=m['c_type'];rt=m['owner']
    def fields(path,key):
        values=re.findall(r'\bstruct\s+'+key+r'\s*\{([^{}]+)\}',_mask_trivia(path.read_text()))
        require(len(values)==1,'struct declaration')
        return re.sub(r'\s+','',values[0])
    x=re.fullmatch(r'int(\w+),(\w+),(\w+),(\w+);bool(\w+);'+ct+r'\*(\w+);'+ct+r'\*(\w+);',fields(cp,ct))
    y=re.fullmatch(r'(\w+):i32,(\w+):i32,(\w+):i32,(\w+):i32,(\w+):bool,(\w+):Option<Box<'+rt+r'>>,(\w+):Option<Box<'+rt+r'>>,?',fields(rp,rt))
    require(x and y,'not paired recursive owners')
    require(all(a==b or (i<4 and len(a)==1 and b.startswith(a)) for i,(a,b) in enumerate(zip(x.groups(),y.groups()))),'ambiguous data correspondence')
    cs='#include <stddef.h>\n#include '+json.dumps(str(cp))+'\n'
    cs+=f'_Static_assert(sizeof(void*)==8 && sizeof(int)==4 && sizeof({ct})==40 && _Alignof({ct})==8,"tree ABI");\n'
    # Resolve the public re-export of the owner from the actual module parent.
    mod=rp.parent.name
    require(re.fullmatch(r'\w+',mod),'invalid module')
    safe=f'pub fn {NAME}(t:&mut {rt},p:i32,q:i32)->Option<&mut {rt}>{{t.{r["name"]}(p,q)}}\n'
    rs=f'use subject::{mod}::{rt};\n#[no_mangle] pub fn automatch_entry(t:&mut {rt},w:i32,h:i32)->Option<&mut {rt}>{{subject::{NAME}(t,w,h)}}\n'
    rs+=f'const _:()=assert!(core::mem::align_of::<{rt}>()==8 && core::mem::size_of::<{rt}>()==40);\n'
    for i,(a,b) in enumerate(zip(x.groups(),y.groups())):
        cs+=f'size_t am_slot{i}(void){{return offsetof({ct},{a});}}\n'
        # A safe layout projection inside the owner module, exported via
        # the type itself. No external field visibility assumption.
        safe+=f'impl {rt} {{ #[doc(hidden)] pub const fn am_slot{i}()->usize{{core::mem::offset_of!(Self,{b})}} }}\n'
        rs+=f'#[no_mangle] pub fn am_slot{i}()->usize{{{rt}::am_slot{i}()}}\n'
    return cs,dict(safe_bridge=safe,outer_bridge=rs),dict(c=x.groups(),rust=y.groups(),method=r['name'])

def _body(ir,name,rust):
    if rust:
        ret,args,ls=function(ir,'automatch_entry')
        require(ret=='ptr' and len(ls)==3 and ls[0]=='start:','root bridge')
        params=[s.split()[-1] for s in re.split(r', i32 ',args)]
        call=re.fullmatch('('+V+r') = tail call fastcc noundef align 8 ptr @(\w+)\(ptr noalias nofree noundef nonnull align 8 dereferenceable\(40\) '+re.escape(params[0])+', i32 noundef '+re.escape(params[1])+', i32 noundef '+re.escape(params[2])+r'\)',ls[1])
        require(call and ls[2]=='ret ptr '+call[1],'incorrect recursive thunk')
        name=call[2]
        require(re.search(r'^define noundef align 8 ptr @automatch_entry\(ptr noalias nofree noundef readonly align 8 captures\(ret: address, provenance\) dereferenceable\(40\) %t, i32 noundef %w, i32 noundef %h\)',ir,re.M),'thunk ABI')
    ret,args,ls=function(ir,name)
    hdr='internal fastcc noundef align 8 ptr' if rust else 'ptr'
    attrs='noalias nofree noundef nonnull readonly align 8 captures(ret: address, provenance) dereferenceable(40)' if rust else 'noundef readonly captures(ret: address, provenance)'
    require(ret=='ptr' and args=='ptr '+attrs+' %0, i32 noundef %1, i32 noundef %2' and
            re.search('^define '+re.escape(hdr+' @'+name+'('),ir,re.M),'unjustified recursive signature')
    blocks={'3':[]};lab='3'
    for line in ls:
        for kind,num in re.findall(r'!(range|align) !(\d+)',line):
            expected='i64 8' if kind=='align' else 'i8 0, i8 2'
            require('!'+num+' = !{'+expected+'}' in ir.splitlines(),'unjustified load metadata')
        if line.endswith(':'):
            lab=line[:-1];require(lab not in blocks,'duplicate label');blocks[lab]=[]
        else:blocks[lab].append(re.sub(r'(?:, !(?:tbaa|range|align|noundef|prof) !\d+)+$','',line))
    return name,blocks

def check_search(cir,rir,cname,fields):
    import z3 as z
    args=z.BitVecs('arg0 arg1',32)
    internal=z.Bools('branch child_a_used child_b_used')
    hits=z.Bools('child_a_some child_b_some')
    dims=[z.BitVecs('a%d b%d'%(i,i),32) for i in range(3)]
    num=lambda i:z.BitVecVal(i,4)
    # For internal children the induction hypothesis supplies the same exact
    # returned path on each side. Leaf results are calculated directly.
    def result(i):
        w,h=dims[i]
        leaf=z.If(z.And(args[0]<=w,args[1]<=h),num(i+1),num(0))
        if i==0:return leaf
        return z.If(internal[i],z.If(hits[i-1],num(3+i),num(0)),leaf)
    spec=z.If(internal[0],z.If(result(1)!=0,result(1),result(2)),result(0))
    failures=[];mismatches=[];events=[]
    for rust,ir in enumerate((cir,rir)):
        label,blocks=_body(ir,cname,rust)
        offsets=[constant(ir,'am_slot'+str(i)) for i in range(7)]
        require(len(set(offsets))==7 and all(0<=k<40 for k in offsets),'overlapping tree fields')
        # A loop continuation is a recursive call only if it can restart
        # with exactly one new node and the original pair of scalar arguments.
        loops=[b for b,ls in blocks.items() if ls and re.fullmatch(V+r' = phi ptr .*',ls[0]) and '%0, %3 ]' in ls[0]]
        loops=[b for b in loops if (blocks['3'][-1]=='br label %'+b or ', label %'+b+', ' in blocks['3'][-1])]
        require(len(loops)==1,'missing structural loop')
        header=loops[0]
        phi=blocks[header][0]
        require(re.fullmatch(V+r' = phi ptr \[ '+V+r', %[-\w.]+ \], \[ '+V+r', %[-\w.]+ \]',phi),'loop signature')
        answers=[];steps=0
        def visit(b,pred,env,pc,seen):
            nonlocal steps
            steps+=1
            require(steps<150 and (b==header or b not in seen),'nonstructural cycle')
            def get(k):
                if k=='null':return num(0)
                if k=='false':return z.BoolVal(False)
                return env[k]
            def node(v):
                require(z.is_bv_value(v) and 1<=v.as_long()<=3,'nonlocal dereference')
                i=v.as_long()-1
                if i:failures.append(z.And(pc,z.Not(internal[0])))
                return i
            for j,line in enumerate(blocks[b]):
                k,sep,op=line.partition(' = ')
                if not sep:op=line
                def match(s):return re.fullmatch(s,op)
                if m:=match(r'phi ptr (.*)'):
                    incoming=[a for a,l in re.findall(r'\[ (\S+), %([-\w.]+) \]',m[1]) if l==pred]
                    require(len(incoming)==1,'invalid phi')
                    v=get(incoming[0])
                    if b==header:
                        require(j==0,'additional loop state')
                        if b in seen:
                            i=node(v);require(i>0,'recursion on parent')
                            if not rust:failures.append(z.And(pc,z.Not(internal[i])))
                            answers.append((pc,result(i)));events.append([rust,'tail',i]);return
                        require(v.eq(num(1)),'entry is not root')
                        # Enforce live-in closure. No later op can refer to the
                        # stale parent or to any preceding iteration's registers.
                        env={'%1':args[0],'%2':args[1]}
                    env[k]=v
                elif m:=match(r'getelementptr inbounds nuw i8, ptr ('+V+r'), i64 (\d+)'):
                    env[k]=(node(get(m[1])),int(m[2]))
                elif m:=match(r'load (i32|ptr|i8), ptr ('+V+r'), align (4|8)'):
                    a=get(m[2]);i,off=a if isinstance(a,tuple) else (node(a),0)
                    require(off%int(m[3])==0,'alignment')
                    f=offsets.index(off)
                    if f in (2,3) and m[1]=='i32':v=dims[i][f-2]
                    elif f==4 and m[1]=='i8':v=internal[i]
                    elif f>=5 and m[1]=='ptr' and i==0:
                        failures.append(z.And(pc,z.Not(internal[0])));v=num(f-3)
                    else:raise ValueError('unsupported field observation')
                    env[k]=v
                elif m:=match(r'trunc nuw i8 ('+V+r') to i1'):env[k]=get(m[1])
                elif m:=match(r'icmp (sle|sgt) i32 ('+V+'), ('+V+')'):
                    x,y=get(m[2]),get(m[3]);env[k]=x<=y if m[1]=='sle' else x>y
                elif m:=match('icmp eq ptr ('+V+'), null'):env[k]=get(m[1])==num(0)
                elif m:=match('select i1 ('+V+r'), (ptr|i1) (\S+), \2 (\S+)'):
                    env[k]=z.If(get(m[1]),get(m[3]),get(m[4]))
                elif m:=match(r'tail call '+(r'fastcc noundef align 8 ' if rust else '')+'ptr @'+re.escape(label)+
                    r'\(ptr '+(r'noalias nofree noundef nonnull align 8 dereferenceable\(40\)' if rust else 'noundef')+
                    ' ('+V+r'), i32 noundef %1, i32 noundef %2\)'):
                    i=node(get(m[1]));require(i>0,'invalid recursive call')
                    env[k]=result(i);events.append([rust,'call',i])
                elif m:=match(r'br i1 ('+V+r'), label %([-\w.]+), label %([-\w.]+)'):
                    for dest,cond in [(m[2],get(m[1])),(m[3],z.Not(get(m[1])))]:
                        visit(dest,b,env.copy(),z.And(pc,cond),seen|{b})
                    return
                elif m:=match(r'br label %([-\w.]+)'):return visit(m[1],b,env,pc,seen|{b})
                elif m:=match(r'ret ptr (\S+)'):answers.append((pc,get(m[1])));return
                else:raise ValueError('unmodeled search instruction '+line)
            raise ValueError('no terminator')
        visit('3',None,{'%0':num(1),'%1':args[0],'%2':args[1]},z.BoolVal(True),set())
        failures.append(z.Not(z.Or(*[pc for pc,_ in answers])))
        mismatches.extend(z.And(pc,v!=spec) for pc,v in answers)
        # Check the entry condition of a loop restart separately.
        if rust:require(blocks['3']==['br label %'+header],'nontrivial entry')
        else:
            dispatch=blocks['3']
            require(len(dispatch)==4 and re.fullmatch(V+' = getelementptr inbounds nuw i8, ptr %0, i64 '+str(offsets[4]),dispatch[0])
                    and re.fullmatch(V+' = load i8, ptr '+re.escape(dispatch[0].split()[0])+', align [48]',dispatch[1])
                    and re.fullmatch(V+' = trunc nuw i8 '+re.escape(dispatch[1].split()[0])+' to i1',dispatch[2])
                    and dispatch[3].startswith('br i1 '+dispatch[2].split()[0]+', label %'+header+', label %'),'cutpoint predicate')
    # Under separating conjunction the parent owns its root and both
    # disjoint subtrees. In mathematical integers the node count is additive.
    left,right=z.Ints('left_nodes right_nodes')
    rank=z.And(left>0,right>0)
    parent=1+left+right
    return dict(inputs='Non-null paired finite disjoint binary trees, matching signed 32-bit dimensions and Boolean branch flags. Each branch owns two live children. Descendants of inactive nodes framed. Arbitrary signed query pair. Sufficient call stack.',
          observations='Identical first matching path or absence and unchanged heap, including all framed fields. Rust Option of a mutable borrow versus nullable C pointer. No proof of caller invariants.',
          induction='Structural on strict child subtrees. A returned path token denotes the same logical descendant, never just equal data.',
          fields=fields,steps=events,repository_equivalence='UNKNOWN'),{
              'domain-ownership':rank,
              'strict-subtree':z.And(rank,z.Or(left>=parent,right>=parent)),
              'domain-leaf':z.Not(internal[0]),'domain-branch':internal[0],
              'domain-second':z.And(internal[0],result(1)==0,result(2)!=0),
              'memory-safety':z.Or(*failures),'query':z.Or(*mismatches)}

