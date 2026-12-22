"""Pure, single-carried-pointer LLVM loops over ordered, finite trees.

Cut at the loop-header phi. Check initialization from both optional roots,
and a universal iteration with arbitrary occupancies of parent and child.
The only allowed successor is a *direct* child, hence a strict decrease in
subtree height. Abstract result (path, slot) also preserves borrow identity.
No fallback for an unknown instruction or an unrecognized heap access.
"""
from dataclasses import dataclass
from pathlib import Path
import re,json
from .borrowed_heap import require, function, constant, replay, V
from .vendor.layout_ir import Layout

def _scan(pattern,line):
    m=re.fullmatch(pattern,line)
    require(m,'unrecognized LLVM: '+line[:140])
    return m.groups()

def _probe(ir,name):
    ty,args,ls=function(ir,'am_'+name)
    if ls[0].endswith(':'):ls=ls[1:]
    p=args.split()[-1]
    off=0
    if 'getelementptr' in ls[0]:
        p,k=_scan('('+V+r') = getelementptr inbounds(?: nuw)? i8, ptr '+re.escape(p)+r', i64 (\d+)',ls.pop(0))
        off=int(k)
    v,elt,a=_scan('('+V+r') = load (i16|i64|ptr), ptr '+re.escape(p)+r', align (\d+)(?:, ![\w.]+ !\d+)*',ls.pop(0))
    if elt=='i16':
        require(ty=='i64' and name=='count' and len(ls)==2,'not an unsigned occupancy probe')
        v,=_scan('('+V+') = zext i16 '+re.escape(v)+' to i64',ls.pop(0))
    elif name in ('unwrap','absent'):
        require(elt=='i64','unsupported Option niche')
        test,=_scan('('+V+') = icmp eq i64 '+re.escape(v)+', -1',ls.pop(0))
        v=test
        if name=='unwrap':
            v,=_scan('('+V+') = select i1 '+re.escape(v)+', ptr null, ptr '+re.escape(args.split()[-1]),ls.pop(0))
    elif elt=='i64' and len(ls)==3:
        var,=_scan('('+V+r') = icmp (?:ult|sgt) i64 '+re.escape(v)+', -?\\d+',ls.pop(0))
        require(ls.pop(0)==f'tail call void @llvm.assume(i1 {var})','unexpected length assumption')
    require(ls==['ret '+ty+' '+v],'unresolved layout probe '+name)
    return off,elt

def layout(ir,side):
    d={s:constant(ir,'am_'+s) for s in ('size','align','root_align','node','leaf','root')}
    require(d['root_align']>=8 and d['align']>=8 and d['node']%8==0,'bad record alignment')
    if side=='c':
        d.update({s:constant(ir,'am_'+s) for s in ('unit','items','edges')})
        d['count'],ty=_probe(ir,'count')
        require(ty=='i16' and d['edges']==d['node'],'unsupported flexible array layout')
        require(abs(d['root']-d['unit'])>=8 and d['unit']+8<=d['size'],'invalid tree fields')
        slots=[('leaf',1),('items',8),('count',2)]
    else:
        require(d['root']==0 and d['node']<=d['size'],'root must be inline at offset zero')
        d['niche'],ty=_probe(ir,'absent')
        require(_probe(ir,'unwrap')==(d['niche'],'i64'),'invalid Option payload')
        for name,t in [('items','ptr'),('edges','ptr'),('count','i64'),('arity','i64')]:
            d[name],ty=_probe(ir,name)
            require(t==ty,'unexpected vector slot')
        slots=[(s,8) for s in ('edges','items','count','arity','niche')]+[('leaf',1)]
    require(d['root']+8<=d['size'],'root offset')
    seen=set()
    for name,w in slots:
        span=set(range(d[name],d[name]+w))
        require(not seen.intersection(span) and d[name]+w<=d['node'],'overlapping or invalid fields')
        seen.update(span)
    return d

@dataclass(frozen=True)
class Ptr:
    kind:str
    off:int=0
    idx:str='0'
    at:str='n'

def _and(*items):
    a=[x for x in items if x!='true']
    if not a:return 'true'
    if 'false' in a:return 'false'
    return a[0] if len(a)==1 else '(and '+' '.join(a)+')'

def _or(items):
    a=[x for x in items if x!='false']
    if not a:return 'false'
    return a[0] if len(a)==1 else '(or '+' '.join(a)+')'

def neg(x):
    return {'true':'false','false':'true'}.get(x,'(not '+x+')')

def plus(a,b):
    if a=='0':return b
    if b=='0':return a
    return f'(+ {a} {b})'

def cmp(op,a,b):
    require(isinstance(a,str) and isinstance(b,str),'integer comparison expected')
    if a==b or (a.lstrip('-').isdigit() and b.lstrip('-').isdigit()):
        i,j=(0,0) if a==b else (int(a),int(b))
        return str({'=':i==j,'distinct':i!=j,'<':i<j,'>':i>j}[op]).lower()
    return f'({op} {a} {b})'

def block_map(ir,name):
    ty,args,body=function(ir,name)
    require(ty=='ptr' and args.startswith('ptr ') and ',' not in args and 'readonly' in args,'not a readonly root')
    p=args.split()[-1]
    require(re.fullmatch(V,p),'missing SSA parameter')
    entry=body[0][:-1] if body[0].endswith(':') else str(int(p[1:])+1)
    blocks={}
    label=entry
    for line in body:
        if line.endswith(':'):
            label=line[:-1];require(label not in blocks,'duplicate label')
        else:blocks.setdefault(label,[]).append(line)
    edges={}
    for lab,lines in blocks.items():
        term=lines[-1]
        require(term.startswith(('br ','ret ')) or term=='unreachable','unknown terminator')
        edges[lab]=re.findall(r'label %([-\w.$]+)',term)
        require(all(e in blocks for e in edges[lab]),'unresolved edge')
    def reaches(start,goal):
        frontier=list(edges[start]);seen=set()
        while frontier:
            x=frontier.pop()
            if x==goal:return True
            if x not in seen:frontier.extend(edges[x]);seen.add(x)
        return False
    loops=[lab for lab in blocks if reaches(lab,lab) and ' = phi ptr ' in blocks[lab][0]]
    require(len(loops)==1,'need one cutpoint with a single pointer phi')
    h=loops[0]
    require(all(' = phi ' not in line for line in blocks[h][1:]),'extra loop-carried values')
    return entry,p,blocks,h

def phi(line,pred,env):
    lhs,opts=_scan('('+V+r') = phi ptr (.+)',line)
    choices=re.findall(r'\[ (null|%[-\w.$]+), %([-\w.$]+) \]',opts)
    require(', '.join('[ '+v+', %'+lab+' ]' for v,lab in choices)==opts,'invalid phi operands')
    vals=[v for v,lab in choices if lab==pred]
    require(len(vals)==1,'ambiguous incoming pointer')
    return lhs,env[vals[0]]

def walk(ir,name,side,d,phase):
    entry,param,blocks,head=block_map(ir,name)
    step=phase.startswith('step')
    empty=phase=='empty'
    is_c=side=='c'
    llvm=Layout(ir)
    frame={'null':Ptr('none'),param:Ptr('handle')}
    if step:
        init=blocks[head][0].split(' = ')[0]
        frame[init]=Ptr('node')
    results=[];unsafe=[];reasons=[]
    def check(path,cond,reason):
        if cond!='true':
            unsafe.append(_and(path,neg(cond)))
            reasons.append(reason)
    def idx_check(path,val,limit,reason):
        check(path,f'(and (<= 0 {val}) (<= {val} {limit}))',reason)
    def load(ptr,ty,align):
        require(isinstance(ptr,Ptr) and align in (1,2,4,8),'invalid load')
        k,off,at=ptr.kind,ptr.off,ptr.at
        require(off%align==0 and (k!='handle' or align<=d['root_align']),'misaligned load')
        if k=='handle':
            if is_c:
                if off==d['unit'] and ty=='i64':return '1'
                require(not step and off==d['root'] and ty=='ptr','read outside root footprint')
                return Ptr('none') if empty else Ptr('node')
            require(not step,'loop depends on old Rust root')
            if off==d['niche'] and ty=='i64':return '-1' if empty else 'cap'
            require(not empty,'read absent Rust payload')
            k='node'
        if k=='edges' and is_c:
            require(ty=='ptr' and off==0,'invalid child projection')
            return Ptr('node',idx=ptr.idx,at='m')
        require(k=='node','unexpected load target')
        leaf=phase.endswith('leaf') if at=='m' or not step else False
        if off==d['leaf'] and ty=='i8':return '1' if leaf else '0'
        if off==d['count'] and ty==('i16' if is_c else 'i64'):return at
        if off==d['items'] and ty=='ptr':
            return Ptr('items',at=at)
        if off==d['edges'] and ty=='ptr':
            require(step and at=='n' and not leaf,'descent outside an internal parent')
            return Ptr('node',at='m') if is_c else Ptr('edges')
        if not is_c and off==d['arity'] and ty=='i64':
            return '0' if leaf else f'(+ {at} 1)'
        raise ValueError('unframed access '+str((side,ptr,ty)))

    def deref_first(p):
        # The address of a nonempty contiguous vector equals &children[0].
        return Ptr('node',at='m') if not is_c and p==Ptr('edges') else p
    def visit(lab,pred,env,path,seen,initial=False,child=None):
        if path=='false':return
        lines=blocks[lab]
        if lab==head and not initial:
            _,p=phi(lines[0],pred,env)
            p=deref_first(p)
            if not is_c and not step and p==Ptr('handle'):p=Ptr('node')
            require(p.kind=='node' and p.at==('m' if step else 'n') and p.off==0,'lost induction pointer')
            if step:require(child==p.idx,'wrong successor pointer')
            results.append((path,'continue',p.idx,'0'));return
        require(lab not in seen and len(seen)<64,'unmodeled cycle')
        seen=seen|{lab}
        env=dict(env)
        def val(token):
            if re.fullmatch(r'-?\d+',token):return token
            return env[token]
        for line in lines[1 if initial else 0:]:
            if line.startswith('br label %'):
                return visit(line[10:],lab,env,path,seen,child=child)
            if line.startswith('br i1 '):
                t,u,w=_scan(r'br i1 ('+V+r'), label %([-\w.$]+), label %([-\w.$]+)',line)
                visit(u,lab,env,_and(path,env[t]),seen,child=child)
                visit(w,lab,env,_and(path,neg(env[t])),seen,child=child);return
            if line.startswith('ret ptr '):
                p=val(line[8:])
                if p.kind=='none':results.append((path,'absent','0','0'));return
                require(p.kind=='items' and p.at==('m' if step else 'n'),'not a borrow of the selected item')
                idx_check(path,p.idx,'(- '+p.at+' 1)','returned element')
                require(not step or child is not None,'missing child')
                results.append((path,'return',child or '0',p.idx));return
            if re.fullmatch(r'tail call void @llvm.experimental.noalias.scope.decl\(metadata !\d+\)',line):continue
            if line.startswith('tail call void @llvm.assume('):
                t,=_scan(r'tail call void @llvm.assume\(i1 ('+V+r')\)',line)
                check(path,env[t],'LLVM assumption');continue
            if line.startswith('tail call void @') and 'panic_bounds_check' in line and lines[-1]=='unreachable':
                check(path,'false','bounds panic');return
            if line=='unreachable':check(path,'false','unreachable');return
            dst,op=_scan('('+V+r') = (.+)',line)
            if op.startswith('phi ptr '):
                dst,value=phi(line,pred,env)
                value=deref_first(value)
            elif op.startswith('getelementptr '):
                flags,ty,b,indices=_scan(r'getelementptr ((?:(?:inbounds|nuw) )*)(.+?), ptr ('+V+r'), (.+)',op)
                p=env[b];require(isinstance(p,Ptr),'GEP base')
                if ty=='i8':p=deref_first(p)
                if ty=='[0 x ptr]':
                    index,=_scan(r'i64 0, i64 ('+V+r'|\d+)',indices)
                    require(is_c and p==Ptr('edges'),'unrecognized flexible member')
                    index=val(index);idx_check(path,index,'n','child slot')
                    value=Ptr('edges',idx=index)
                else:
                    a,=_scan(r'i64 ('+V+r'|-?\d+)',indices);z=val(a)
                    if ty=='i8' and p.kind=='items':
                        require(z in ('n','m','(- n 1)','(- m 1)','-1','0','1'),'unknown element offset')
                        require('nuw' not in flags or z!='-1','negative unsigned offset')
                        new=plus(p.idx,'(- 1)' if z=='-1' else z)
                        idx_check(path,new,p.at,'item address')
                        value=Ptr('items',idx=new,at=p.at)
                    elif ty=='i8':
                        require(a.isdigit() and p.kind in ('handle','node'),'unmodeled offset')
                        off=p.off+int(a)
                        require(off<=(d['size'] if p.kind=='handle' else d['node']),'outside record')
                        if is_c and p.kind=='node' and off==d['edges']:
                            require(step and p.at=='n','children of a leaf')
                            value=Ptr('edges')
                        else:value=Ptr(p.kind,off,p.idx,p.at)
                    else:
                        require(not is_c and p==Ptr('edges') and ty.startswith('%"') and llvm.describe(ty)['size']==d['node'],'unknown child stride')
                        idx_check(path,z,'n','child slot')
                        value=Ptr('node',idx=z,at='m')
            elif op.startswith('load '):
                ty,addr,al,md=_scan(r'load (i8|i16|i64|ptr), ptr ('+V+r'), align (\d+)((?:, ![\w.]+ !\d+)*)',op)
                value=load(env[addr],ty,int(al))
                for attr,num in re.findall(r', !([\w.]+) !(\d+)',md):
                    require(attr in ('range','alias.scope','noalias','tbaa','nonnull','noundef'),'unknown load assumption')
                    if attr=='nonnull':require(isinstance(value,Ptr) and value.kind!='none','null violation')
                    if attr=='range':
                        vals=re.findall(r'^!'+num+r' = !\{([^}]+)\}',ir,re.M)
                        require((ty=='i8' and vals==['i8 0, i8 2'] and value in ('0','1')) or
                                (ty=='i64' and vals==['i64 -1, i64 -9223372036854775808'] and value in ('cap','-1')),
                                'unverified range')
            elif op.startswith('icmp '):
                predop,ty,x,y=_scan(r'icmp (eq|ne|sgt|ult) (i64|ptr) ('+V+r'), (null|-?\d+|'+V+')',op)
                x,y=val(x),val(y)
                if ty=='ptr':
                    require(y==Ptr('none') and isinstance(x,Ptr) and predop in ('eq','ne'),'unsupported identity')
                    value=str((x.kind=='none')==(predop=='eq')).lower()
                else:
                    require(x in ('-1','0','1','cap','n','m','(+ n 1)','(+ m 1)') and y in ('-1','0','1','cap','n','m','(+ n 1)','(+ m 1)'),'unsupported comparison operand')
                    if predop=='ult':
                        check(path,f'(and (<= 0 {x}) (<= 0 {y}))','unsigned operand')
                    value=cmp({'eq':'=','ne':'distinct','sgt':'>','ult':'<'}[predop],x,y)
            elif op.startswith('trunc nuw i8 '):
                x,=_scan('trunc nuw i8 ('+V+') to i1',op)
                require(env[x] in ('0','1'),'not a boolean')
                value='true' if env[x]=='1' else 'false'
            elif op.startswith('zext i16 '):
                x,=_scan('zext i16 ('+V+') to i64',op)
                require(env[x] in ('n','m'),'unrecognized occupancy');value=env[x]
            elif op.startswith('add nsw i64 '):
                x,=_scan('add nsw i64 ('+V+'), -1',op)
                require(env[x] in ('n','m'),'unrecognized subtraction')
                value='(- '+env[x]+' 1)'
            elif op.startswith('mul i64 '):
                x,y=_scan('mul i64 ('+V+'), ('+V+')',op)
                require(env[x]=='1' and env[y] in ('(- n 1)','(- m 1)'),'unrecognized item stride')
                value=env[y]
            else:raise ValueError('unhandled LLVM instruction '+op[:100])
            if isinstance(value,Ptr) and value.kind=='node' and value.at=='m':
                require(child is None or child==value.idx,'multiple child reads')
                child=value.idx
            env[dst]=value
        raise ValueError('no terminator')
    visit(head if step else entry,None,frame,'true',set(),initial=step)
    require(results,'no reachable result')
    return dict(results=results,unsafe=unsafe,checks=reasons,cutpoint=head)

def discharge(cir,rir,cname,rel,fields,out,deadline):
    from .inductive_heap import check_entry_abi
    cl,rl=layout(cir,'c'),layout(rir,'rust')
    check_entry_abi(cir,cname,'ordered_descent',True,cl)
    check_entry_abi(rir,'automatch_entry','ordered_descent',False,rl)
    common='''(set-logic QF_LIA)
(declare-const n Int)
(declare-const m Int)
(declare-const cap Int)
(assert (and (<= 1 n) (<= n 65535) (<= 1 m) (<= m 65535)
             (<= 0 cap) (<= cap 9223372036854775807)))
'''
    log={};traces={};safety=[];diff=[]
    for phase,expected in [('empty','absent'),('root_leaf','return'),('root_internal','continue'),
                           ('step_leaf','return'),('step_internal','continue')]:
        ca=walk(cir,cname,'c',cl,phase)
        ra=walk(rir,'automatch_entry','rust',rl,phase)
        traces[phase]=[ca,ra]
        for a in (ca,ra):
            safety.extend(a['unsafe'])
            safety.append(neg(_or([p for p,*_ in a['results']])))
            safety.extend(p for p,event,*_ in a['results'] if event!=expected)
        for p,e,x,y in ca['results']:
            for q,f,u,v in ra['results']:
                diff.append(_and(p,q,'true' if e!=f else f'(or (distinct {x} {u}) (distinct {y} {v}))'))
    (out/'induction.json').write_text(json.dumps(dict(c=cl,rust=rl,traces=traces),indent=2))
    phases={f'domain-{phase}':_and(*[_or([p for p,e,*_ in a['results']]) for a in pair])
            for phase,pair in traces.items()}
    phases.update({'memory-safety':_or(safety),'query':_or(diff)})
    for name,formula in phases.items():
        q=out/(name+'.smt2')
        formula=re.sub(r'(?<![\w(])-(\d+)\b',r'(- \1)',formula)
        q.write_text(common+'(assert '+formula+')\n(check-sat)\n')
        log[name]=replay(q,deadline)
        require(log[name]==('sat' if name.startswith('domain') else 'unsat'),name+' returned '+log[name])
        require(replay(q,deadline)==log[name],'query replay failed')
    return dict(schema_version=1,kind='inductive_heap',relation=rel,layout_fields=fields,
        inputs='Finite, acyclic, immutable ordered trees. Root absent on both sides or paired nodes with identical leaf flags and 1..65535 corresponding u8 items. Internal nodes have exactly count+1 paired children, leaves have none. Live, properly aligned, initialized storage, valid Rust vectors and references. C item stride 1. Disjoint live node, child and item storage except for declared inline subobjects. No concurrent mutation.',
        observations=['absence or identical logical item path and slot','all reachable memory preserved'],
        termination='Each continued traversal follows a direct child. Subtree height strictly decreases.',
        repository_equivalence='UNKNOWN'),log
