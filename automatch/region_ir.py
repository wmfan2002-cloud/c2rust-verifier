"""Check the product of two acyclic SSA transitions over a separated frame.

A location is a provenance class, a logical index and an intra-object offset.
Each side opens exactly the cells it needs. Stores must have the matching
permission. A read outside the opened cells, a panic, a poison flag, an
unknown instruction or a cycle emits a failure obligation on the entire path.
The residual heap is universally framed by the absence of any other writes.
"""
from dataclasses import dataclass
from pathlib import Path
import json,re,time
from .borrowed_heap import constant,function,require,replay,V
from .scan_ir import _slot
from .relational_chc import _product_lock

@dataclass(frozen=True)
class Loc:
    base:str
    off:int=0
    index:object=None

def _layout(ir,side,m):
    read=m['form']=='read_step'
    tags=['size','align']+(['avail','count','tag'] if read else ['stride','node_align'])
    if not read and m['form']!='reserve':tags+=['field'+str(i) for i in range(4)]
    if side=='rust' or not read:tags+=['pos']
    if side=='c':
        tags+=['data']
        if not read:tags+=['length']
    d={k:constant(ir,'am_'+k) for k in tags}
    if side=='rust':
        d['data']=_slot(ir,'data','ptr')
        if read:d['length']=_slot(ir,'length','i64')
        else:
            # Rust may emit a Vec length assumption. Prove that upper bound
            # from addressability before using this projection.
            ty,args,b=function(ir,'am_length')
            require(ty=='i64' and b[0]=='start:' and len(b) in (4,6),'length projection')
            p=re.fullmatch('('+V+r') = getelementptr inbounds nuw i8, ptr '+re.escape(args.split()[-1])+r', i64 (\d+)',b[1])
            require(p,'length address')
            d['length']=int(p[2])
            v=re.fullmatch('('+V+r') = load i64, ptr '+re.escape(p[1])+r', align 8(?:, !noundef !\d+)?',b[2])
            require(v and b[-1]=='ret i64 '+v[1],'length result')
            if len(b)==6:
                a=re.fullmatch('('+V+r') = icmp ult i64 '+re.escape(v[1])+r', (\d+)',b[3])
                require(a and int(a[2])>(2**63-1)//d['stride'] and
                        b[4]=='tail call void @llvm.assume(i1 '+a[1]+')','unjustified extent')
    require(d['align']==8 and d['size']%8==0,'layout alignment')
    if not read:
        require(d['node_align']==8 and d['stride']==(32 if side=='c' else 48),'unsupported slot ABI')
        if m['form']!='reserve':
            require([d['field'+str(i)] for i in range(4)]==([0,8,16,24] if side=='c' else [0,16,32,40]),'unexpected field layout')
    return d

def _options(ir):
    """Compiler probe for both None discriminants. No Rust enum ABI assumed."""
    ty,args,b=function(ir,'am_none')
    require(ty=='i1' and len(b)==9 and b[0]=='start:','option probe')
    vals=[args.split()[-1]]
    for i,pattern in enumerate([r'load i64, ptr $0, align 8',r'icmp eq i64 $1, 0',
        r'getelementptr inbounds nuw i8, ptr $0, i64 16',r'load i64, ptr $3, align 8',
        r'trunc nuw i64 $4 to i1',r'xor i1 $5, true',r'select i1 $2, i1 $6, i1 false']):
        for j,v in enumerate(vals):pattern=pattern.replace('$'+str(j),re.escape(v))
        a=re.fullmatch('('+V+') = '+pattern+r'(?:, !(?:range|noundef) !\d+)*',b[i+1])
        require(a,'unrecognized option discriminant')
        vals.append(a[1])
    require(b[-1]=='ret i1 '+vals[-1],'option predicate')

def _run(ir,side,d,m,common):
    import z3 as z
    length,pos,avail,tag,count,out0,payload,byte0,byte1=common
    rust=side=='rust';read=m['form']=='read_step'
    ret,args,body=function(ir,'automatch_entry')
    writer=m['form']=='consume_vector'
    require(ret==('i32' if read else 'void' if writer and rust else 'i64' if rust else 'ptr'),'entry return type')
    header=re.search(r'^define (.*) @automatch_entry\(',ir,re.M)[1]
    hdr=re.fullmatch(r'(?:noundef )?(?:range\(i(\d+) 0, (\d+)\) )?'+ret,header)
    require(hdr,'unjustified return attributes')
    if hdr[1]:require(int(hdr[2])>=(2 if read else (2**63-1)//d['stride']),'return range')
    params=re.split(r', (?=ptr |i64 |double )',args)
    argtypes=[] if writer else ['ptr']+({'read_step':['ptr'],'index':['i64'],'value':['double'],'reserve':[]}[m['form']])
    require(writer or len(params)==len(argtypes),'entry arity')
    env={};mem={};access=set();writable=set();bad=[];paths=[]
    for j,(arg,t) in enumerate(zip(params,argtypes)):
        value=arg.split()[-1]
        attrs=arg[len(t):-len(value)].strip()
        require(arg.startswith(t+' ') and re.fullmatch(V,value),'entry parameter')
        if t=='ptr':
            size,align=(4,4) if j else (d['size'],d['align'])
            clean=re.sub(r'\b(?:noalias|nofree|noundef|nonnull|writeonly)\b|captures\(none\)|align '+str(align)+r'\b|dereferenceable\('+str(size)+r'\)','',attrs)
            require(not clean.strip() and ('writeonly' not in attrs or j==1),'entry pointer requirements')
            env[value]=Loc('out' if j else 'root')
        else:
            require(attrs in ('','noundef'),'payload restrictions')
            env[value]=payload
    def cell(key,ty,v,mutable=False):
        a=('root',d[key])
        require(a not in mem and d[key]+(4 if ty=='i32' else 8)<=d['size'],'field layout')
        mem[a]=(ty,v)
        if mutable:writable.add(a)
    B=z.BitVecVal
    if writer:
        if rust:
            require(args=='ptr dead_on_unwind noalias nofree noundef writable writeonly sret([24 x i8]) align 8 captures(none) dereferenceable(24) %_0, ptr dead_on_return noalias nofree noundef align 8 captures(none) dereferenceable(40) %t','Vec return ABI')
            env.update({'%t':Loc('root'),'%_0':Loc('result')})
            cell('cap','i64',avail)
            cell('data','ptr',Loc('bytes',0,B(0,64)))
            cell('length','i64',length,True);cell('pos','i64',pos,True)
        else:
            require(args=='ptr noundef captures(none) %0','output ABI')
            env['%0']=Loc('root')
            cell('length','ptr',Loc('bytes',0,length),True)
            cell('pos','ptr',Loc('bytes',0,pos),True)
        cell('tag','i32',tag,not rust);cell('count','i32',count,not rust)
        mem.update(byte=byte0,touched=z.BoolVal(False))
    else:cell('data' ,'ptr',Loc('bytes' if read else 'arena',0,(B(0,64) if rust else pos) if read else None),read and not rust)
    if not writer and (rust or not read):cell('length','i64',length)
    if not writer and (rust or not read):cell('pos','i64',pos)
    if read:
        for key,ty,v in [('avail','i64',avail),('tag','i32',tag),('count','i32',count)]:cell(key,ty,v,True)
        writable.add(('out',0));mem['out',0]=('i32',out0)
    if rust or not read:writable.add(('root',d['pos']))
    if not writer and not read and m['form']!='reserve':
        if rust:writable.update(('slot',d['field'+str(i)]) for i in range(4))
        elif m['form']=='index':writable.update([('slot',0),('slot',8),('slot',24)])
        else:writable.add(('slot',16))
    blocks={};label='entry'
    if body[0].endswith(':'):label=body.pop(0)[:-1]
    entry=label;blocks[label]=[]
    for line in body:
        if line.endswith(':'):
            label=line[:-1]
            require(label not in blocks,'duplicate block')
            blocks[label]=[]
        else:blocks[label].append(line)
    def visit(label,pred,e,heap,path,seen):
        require(len(paths)+len(bad)<512,'region state limit')
        if label in seen:bad.append(path);return
        def val(k,w=64):
            if re.fullmatch(r'-?\d+',k):return B(int(k),w)
            if k=='0.000000e+00':return B(0,64)
            return e[k]
        def check(cond):bad.append(z.And(path,z.Not(cond)))
        def loc(a,ty,align,store=False):
            require(isinstance(a,Loc),'lost pointer provenance')
            if a.base=='slot':check(a.index==pos)
            key=a.base,a.off
            access.add((a.base,a.off,ty,'write' if store else 'read'))
            require(align in (1,2,4,8) and a.off%align==0 and (a.base!='out' or align<=4),'misaligned access')
            if store:require(key in writable,'store outside permission')
            elif a.base=='out':raise ValueError('read from output')
            return key
        for line in blocks[label]:
            line=re.sub(r'(?:, !(?:noalias|alias.scope|tbaa|prof|noundef|nonnull) !\d+)+$','',line)
            k,sep,op=line.partition(' = ')
            if not sep:op=line;k=None
            def match(p):return re.fullmatch(p,op)
            if writer:
                if op=='ret void' and rust:
                    paths.append((path,None,heap));return
                if heap.get('moved'):bad.append(path);return
                if rust and op=='tail call void @llvm.memcpy.p0.p0.i64(ptr noundef nonnull align 8 dereferenceable(24) %_0, ptr noundef nonnull align 8 dereferenceable(40) %t, i64 24, i1 false)':
                    heap['moved']=True;continue
                if a:=match(r'trunc i32 ('+V+r') to i8'):
                    e[k]=z.Extract(7,0,val(a[1]));continue
                if a:=match(r'store i8 (\S+), ptr ('+V+r'), align 1'):
                    addr=val(a[2]);require(addr.base=='bytes','non-output store')
                    check(z.ULT(addr.index,avail))
                    hit=addr.index==out0
                    heap['touched']=z.Or(heap['touched'],hit)
                    heap['byte']=z.If(hit,val(a[1],8),heap['byte'])
                    access.add(('bytes',0,'i8','write'))
                    continue
                if a:=match(r'icmp sgt i64 ('+V+r'), -1'):
                    e[k]=val(a[1])>=0;continue
                if a:=match(r'sub nsw i64 ('+V+'), ('+V+')'):
                    l,h=val(a[1]),val(a[2]);e[k]=l-h
                    check(z.SignExt(1,l-h)==z.SignExt(1,l)-z.SignExt(1,h));continue
                if a:=match(r'phi ptr (.*)'):
                    hits=[x for x,l in re.findall(r'\[ (\S+), %([-\w.]+) \]',a[1]) if l==pred]
                    require(len(hits)==1,'phi pointer')
                    if not hits[0].startswith('%'):bad.append(path);return
                    e[k]=val(hits[0]);continue
            if match(r'tail call void @llvm.experimental.noalias.scope.decl\(metadata !\d+\)'):continue
            if a:=match(r'tail call void @llvm.assume\(i1 ('+V+r')\)'):
                check(val(a[1]));continue
            if a:=match(r'br i1 ('+V+r'), label %([-\w.]+), label %([-\w.]+)'):
                g=val(a[1])
                for target,cond in [(a[2],g),(a[3],z.Not(g))]:
                    if not read and not writer and cond.eq(z.Not(z.ULT(pos,length))):
                        bad.append(z.And(path,cond))
                    else:visit(target,label,e.copy(),heap.copy(),z.And(path,cond),seen|{label})
                return
            if a:=match(r'br label %([-\w.]+)'):
                return visit(a[1],label,e,heap,path,seen|{label})
            if a:=match('ret '+ret+r' (\S+)'):
                paths.append((path,val(a[1],32 if read else 64),heap));return
            if a:=match(r'phi i(32|64) (.*)'):
                hits=[x for x,l in re.findall(r'\[ (\S+), %([-\w.]+) \]',a[2]) if l==pred]
                require(len(hits)==1,'phi predecessor')
                e[k]=val(hits[0],int(a[1]));continue
            if a:=match(r'getelementptr(?: inbounds(?: nuw)?)? (.+), ptr ('+V+r'), i64 (\S+)'):
                ty,ptr,ix=a.groups();base=val(ptr)
                if ty=='i8':
                    if base.base=='bytes':
                        off=base.index+val(ix)
                        check(z.And(z.UGE(off,base.index),z.ULE(off,avail if writer else length)))
                        e[k]=Loc('bytes',0,off)
                    else:
                        require(ix.isdigit() and base.base in ('slot','root'),'symbolic header access')
                        off=base.off+int(ix)
                        require(off<=d['size' if base.base=='root' else 'stride'],'out-of-range GEP')
                        e[k]=Loc(base.base,off,base.index)
                else:
                    expected='{ { i64, [1 x i64] }, { i64, [1 x i64] }, double, i64 }' if rust else '%struct.'+m['c_node']
                    require(ty==expected and base==Loc('arena'),'arena element type')
                    if not rust:require(re.search('^'+re.escape(ty)+r' = type \{ ptr, ptr, double, i64 \}$',ir,re.M),'C element layout')
                    check(z.ULT(val(ix),length));e[k]=Loc('slot',0,val(ix))
                continue
            if a:=match(r'load (ptr|i64|i32|i8), ptr ('+V+r'), align (\d+)'):
                ty,p,al=a.groups();address=val(p)
                if address.base=='bytes':
                    require(not writer and ty=='i8' and al=='1','invalid stream load')
                    access.add(('bytes',0,'i8','read'))
                    check(z.And(z.ULT(address.index,length),z.Or(address.index==pos,address.index==pos+1)))
                    e[k]=z.If(address.index==pos,byte0,byte1)
                else:
                    t,v=heap[loc(address,ty,int(al))]
                    require(t==ty,'typed read');e[k]=v
                continue
            if a:=match(r'store (ptr|i64|double|i32) (\S+), ptr ('+V+r'), align (\d+)'):
                ty,x,p,al=a.groups();key=loc(val(p),ty,int(al),True)
                require(key not in heap or heap[key][0]==ty,'typed store')
                if key[0]=='slot':require(ty==('double' if key[1]==d['field2'] else 'i64'),'wrong slot write')
                heap[key]=(ty,val(x,32 if ty=='i32' else 64));continue
            if a:=match(r'tail call void @llvm.memset.p0.i64\(ptr noundef nonnull align 8 dereferenceable\(16\) ('+V+r'), i8 0, i64 16, i1 false\)'):
                addr=val(a[1]);require(addr.base=='slot' and addr.off==0 and not rust,'unsupported memset')
                for i in [0,8]:
                    heap[loc(Loc('slot',i,addr.index),'ptr',8,True)]=('null',B(0,64))
                continue
            if a:=match(r'icmp (eq|ult) i(32|64) (\S+), (\S+)'):
                x,y=(val(t,int(a[2])) for t in a.groups()[2:])
                e[k]=x==y if a[1]=='eq' else z.ULT(x,y);continue
            if a:=match(r'zext i8 (\S+) to i32'):
                e[k]=z.ZeroExt(24,val(a[1],8));continue
            if a:=match(r'(add|and|or|lshr|shl)((?: nuw| nsw| disjoint)*) i(32|64) (\S+), (\S+)'):
                op,flags,w,x,y=a.groups();w=int(w);x,y=val(x,w),val(y,w)
                if op=='add':
                    if 'nuw' in flags:check(z.UGE(x+y,x))
                    if 'nsw' in flags:check(z.SignExt(1,x+y)==z.SignExt(1,x)+z.SignExt(1,y))
                    e[k]=x+y
                elif op=='or':
                    if 'disjoint' in flags:check((x&y)==0)
                    e[k]=x|y
                elif op=='and':e[k]=x&y
                else:
                    check(z.ULT(y,w))
                    if 'nuw' in flags:check(z.LShR(x<<y,y)==x)
                    if 'nsw' in flags:check(((x<<y)>>y)==x)
                    e[k]=x<<y if op=='shl' else z.LShR(x,y)
                continue
            # Never follow a speculative call or ignore an unknown opcode.
            # Its complete reachability condition goes into the safety query.
            bad.append(path);return
        raise ValueError('unterminated region block')
    visit(entry,None,env,mem,z.BoolVal(True),set())
    bad.append(z.Not(z.Or(*[p for p,_,_ in paths])))
    return paths,bad,sorted(access)


def discharge(cir,rir,cname,m,fields,out,deadline):
    import z3 as z
    require(_product_lock.acquire(timeout=max(0,deadline-time.monotonic())),'region solver queue')
    try:
        try:
            if m['form']=='consume_vector':
                from .vector_finish import discharge as consume
                return consume(cir,rir,m,fields,out,deadline)
            if m['form']=='recursive_search':
                from .recursive_view import check_search
                contract,checks=check_search(cir,rir,cname,fields)
                return contract,_discharge_vcs(checks,out,deadline)
            return _product(cir,rir,m,fields,out,deadline)
        except z.Z3Exception as ex:raise ValueError('invalid region formula') from ex
    finally:_product_lock.release()

def _product(cir,rir,m,fields,out,deadline):
    import z3 as z
    require(all(re.search(r'^target datalayout = "e-',ir,re.M) for ir in (cir,rir)),'little endian target required')
    length,pos,avail,payload=z.BitVecs('length pos available value',64)
    tag,count,out0=z.BitVecs('tag bits initial_out',32)
    a,b=z.BitVecs('first second',8)
    common=length,pos,avail,tag,count,out0,payload,a,b
    read=m['form']=='read_step'
    ds=[_layout(ir,side,m) for ir,side in [(cir,'c'),(rir,'rust')]]
    if not read and m['form']!='reserve':_options(rir)
    (cs,cb,ca),(rs,rb,ra)=[_run(ir,side,d,m,common) for ir,side,d in zip([cir,rir],['c','rust'],ds)]
    # Standalone SAT checks for the domain and each alternative in the contract.
    phases={};diff=[]
    if read:
        pre=z.And(z.ULE(length,2**63-1),z.ULE(pos,length),z.ULE(avail,length-pos),count!=2**31)
        phases.update({'domain-short':z.And(count==0,z.ULT(avail,2)),
                       'domain-load':z.And(count==0,z.UGE(avail,2)),
                       'domain-buffered':count!=0})
        domain=('Exclusive reader and disjoint initialized u32 output, borrowed immutable byte slice of any addressable length. '
                '0 <= offset <= length, 0 <= available <= length - offset. Arbitrary tag and all C-defined signed '
                'decrement inputs (INT_MIN overflows). Valid C-only destination fields are framed.')
        observations='Exact status, output including failure frame, cursor offset, remaining length, bit count, accumulator and immutable backing store.'
    else:
        pre=z.And(z.ULT(pos,length),z.ULE(length,(2**63-1)//max(d['stride'] for d in ds)))
        phases.update({'domain-last':pos+1==length,'domain-interior':z.ULT(pos+1,length)})
        domain=('Exclusive live contiguous node pool paired with an initialized Vec of the same length, disjoint from '
                'its header. Arbitrary addressable size with one or more free slots as required by the C assertion. '
                'Allocated prefix paired by index. Free C slots may be uninitialized. No aliases into the reserved slot. '
                'All payload bits including NaNs. No growth or reallocation required under these premises.')
        observations=('Exact returned location and incremented cursor. All other slots, headers and disjoint allocations framed. '
            'Partial initialization only. The index operation initializes both links and index, leaving the C split untouched. '
            'The value operation initializes only the C split, leaving its links and index untouched. Rust defaults are checked '
            'for all other written fields. A caller must initialize the remaining C fields before observing them.'
            if m['form']!='reserve' else 'Returned slot by pointer identity versus index, cursor increment, all slot contents and header frame.')
    for pc,vc,hc in cs:
        for pr,vr,hr in rs:
            mismatch=[]
            if read:
                pointer=hc['root',ds[0]['data']][1]
                require(isinstance(pointer,Loc) and pointer.base=='bytes','reader provenance')
                mismatch.extend([vc!=vr,hc['out',0][1]!=hr['out',0][1],pointer.index!=hr['root',ds[1]['pos']][1]])
                for k in ['tag','count','avail']:
                    mismatch.append(hc['root',ds[0][k]][1]!=hr['root',ds[1][k]][1])
            else:
                require(isinstance(vc,Loc) and vc.base=='slot' and vc.off==0,'slot identity')
                mismatch.extend([vc.index!=pos,vr!=pos])
                for h,d in zip([hc,hr],ds):mismatch.append(h['root',d['pos']][1]!=pos+1)
                if m['form']!='reserve':
                    idx=m['form']=='index'
                    if idx:require(all(hc['slot',k][0]=='null' for k in [0,8]),'links not null')
                    mismatch.append(hc['slot',24 if idx else 16][1]!=payload)
                    for k,expected in [(0,0),(16,0),(32,0 if idx else payload),(40,payload if idx else 0)]:
                        mismatch.append(hr['slot',k][1]!=expected)
            diff.append(z.And(pc,pr,z.Or(*mismatch)))
    checks={**phases,'memory-safety':z.Or(*cb,*rb),'query':z.Or(*diff)}
    log=_discharge_vcs({k:z.And(pre,v) for k,v in checks.items()},out,deadline)
    return dict(inputs=domain,observations=observations,layout=ds,form=m['form'],fields=fields,
                permissions=dict(c=ca,rust=ra),repository_equivalence='UNKNOWN',scope='one compiled transition under the stated representation invariant'),log


def _discharge_vcs(checks,out,deadline):
    import z3 as z
    log={}
    for label,goal in checks.items():
        solver=z.Solver();solver.add(goal)
        path=out/(label+'.smt2')
        logic='QF_LIA' if label in ('domain-ownership','strict-subtree') else 'QF_BV'
        path.write_text('(set-logic '+logic+')\n'+solver.to_smt2())
        ms=int(1000*(deadline-time.monotonic()))
        require(ms>0,'region deadline')
        solver.set(timeout=ms)
        expected='sat' if label.startswith('domain') else 'unsat'
        answer=str(solver.check())
        if answer=='sat' and expected!='sat':(out/'witness.txt').write_text(str(solver.model()))
        require(answer==expected and replay(path,deadline)==expected,'unresolved obligation '+label+' '+answer)
        log[label]=expected
    return log
