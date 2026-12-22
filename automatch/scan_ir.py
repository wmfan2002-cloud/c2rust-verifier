"""Inductive read-only scans on paired contiguous arrays of logical records.

The invariant at the backedge carries all SSA live-ins. A proposed generalization
is checked both after the initial iteration and under the inductive hypothesis.
"""
import re,json
from dataclasses import dataclass
from .borrowed_heap import require, constant, function, replay, V
from .extract import _mask_trivia
from .descent_ir import _and, _or, neg, _scan
from .vendor.layout_ir import Layout

def proposals(c,r):
    if (r.get('receiver') or {}).get('type')!='&self' or r.get('scope_kinds')!=['impl']:return []
    if len(c['params'])!=2 or len(r['params'])!=1:return []
    root=re.fullmatch(r'(?:const )?(\w+) \*',c['params'][0]['type'])
    rt=re.fullmatch(r'(\w+)::\w+',r['qualified_name'])
    if not root or not rt:return []
    rc=re.fullmatch(r'(\w+) \*',c['return_type'])
    rr=re.fullmatch(r'Option<&(\w+)>',r['return_type'])
    if not rc or not rr:return []
    arg=c['params'][1];ty=r['params'][0]['type']
    if arg['type']=='const char *' and ty=='&str' and 'strcmp' in c['callees'] and rr[1]!='str':
        mode='first_equal'
    elif arg.get('desugared_type')=='unsigned int' and rc[1]=='char' and rr[1]=='str' and re.fullmatch(r'\w+',ty):
        mode='last_prefix'
    else:return []
    src=_mask_trivia(c['body'])
    count=re.findall(r'<\s*\w+->(\w+)\s*;',src)
    arr=set(re.findall(r'\w+->(\w+)\s*\[',src))
    if len(count)!=1 or len(arr)!=1:return []
    array=arr.pop()
    rb=_mask_trivia(r['body'])
    if not all('self.'+f in rb for f in (array,count[0])):return []
    return [dict(kind='inductive_heap',form=mode,c_type=root[1],rust_type=rt[1],
                 vector=array,count=count[0],rust_key=ty)]

def adapters(c,r,m,cp,rp):
    ct,rt,seq,num=m['c_type'],m['rust_type'],m['vector'],m['count']
    cb,rb=(_mask_trivia(f['body']) for f in (c,r))
    def one(p,s):
        vals=set(re.findall(p,s))
        require(len(vals)==1,'cannot resolve unique field '+p)
        return vals.pop()
    rs=_mask_trivia(rp.read_text())
    elem,extent=one(r'\b'+seq+r'\s*:\s*Box\s*<\s*\[\s*(\w+)\s*;\s*(\w+)\s*\]\s*>',rs)
    record=f'((({ct}*)0)->{seq}[0])'
    prefix=m['form']=='last_prefix'
    if prefix:
        key=one(r'\b\w+\s*<\s*\w+->(\w+)\s*\)',cb)
        payload=one(r'=\s*\w+->(\w+)\s*;',cb)
        require('.'+key+'()' in rb and '.'+payload+'()' in rb,'incompatible key or payload')
        sig='t:'+m['rust_key'];arg='t';ret='str'
    else:
        payload=one(r'\]\.(\w+)\s*,',cb);key=None
        require('.'+payload+'()' in rb and r['return_type']=='Option<&'+elem+'>','unrecognized string projection')
        sig="k:&str";arg='k';ret=elem
    cs=f'''#include <stddef.h>
#include <stdint.h>
#include {json.dumps(str(cp))}
typedef __typeof__({record}) am_record;
_Static_assert(sizeof(size_t)==8 && sizeof(void*)==8,"unsupported host");
_Static_assert(__builtin_types_compatible_p(__typeof__((({ct}*)0)->{num}),size_t),"count");
_Static_assert(!__builtin_types_compatible_p(__typeof__((({ct}*)0)->{seq}),am_record*),"inline record array");
_Static_assert(__builtin_types_compatible_p(__typeof__({record}.{payload}),char[]),"string field");
size_t am_stride(void){{return sizeof(am_record);}}
size_t am_size(void){{return sizeof({ct});}}
size_t am_align(void){{return _Alignof({ct});}}
size_t am_array(void){{return offsetof({ct},{seq});}}
size_t am_count(void){{return offsetof({ct},{num});}}
size_t am_extent(void){{return sizeof((({ct}*)0)->{seq})/sizeof(am_record);}}
size_t am_payload(void){{return offsetof(am_record,{payload});}}
size_t am_bound(void){{return sizeof({record}.{payload});}}
'''
    rs=f'''#[unsafe(no_mangle)] pub fn automatch_entry<'a>(x:&'a {rt},{sig})->Option<&'a {ret}>{{x.{r['name']}({arg})}}
#[unsafe(no_mangle)] pub fn am_size()->usize{{core::mem::size_of::<{rt}>()}}
#[unsafe(no_mangle)] pub fn am_align()->usize{{core::mem::align_of::<{rt}>()}}
#[unsafe(no_mangle)] pub fn am_stride()->usize{{core::mem::size_of::<{elem}>()}}
#[unsafe(no_mangle)] pub fn am_record_align()->usize{{core::mem::align_of::<{elem}>()}}
#[unsafe(no_mangle)] pub fn am_count()->usize{{core::mem::offset_of!({rt},{num})}}
#[unsafe(no_mangle)] pub fn am_array()->usize{{core::mem::offset_of!({rt},{seq})}}
#[unsafe(no_mangle)] pub fn am_extent()->usize{{{extent}}}
#[unsafe(no_mangle)] pub fn am_payload(a:&{elem})->*const u8{{a.{payload}().as_ptr()}}
#[unsafe(no_mangle)] pub fn am_length(a:&{elem})->usize{{a.{payload}().len()}}
fn am_types(a:&{rt},e:&{elem}){{let _v:&Box<[{elem};{extent}]>=&a.{seq};let _:usize=a.{num};let _s:&str=e.{payload}();}}
'''
    if prefix:
        cs+=f'''_Static_assert(__builtin_types_compatible_p(__typeof__({record}.{key}),uint32_t),"key");
size_t am_key(void){{return offsetof(am_record,{key});}}
'''
        rs+=f'''#[unsafe(no_mangle)] pub fn am_key(a:&{elem})->{m['rust_key']}{{a.{key}()}}
#[unsafe(no_mangle)] pub fn am_input(x:u32)->{m['rust_key']}{{{m['rust_key']}::new(x)}}
'''
    return cs,rs,dict(element=elem,field=payload,key=key)




def _slot(ir,name,ty):
    actual,args,ls=function(ir,'am_'+name)
    require(actual==ty and ls.pop(0)=='start:','layout result')
    base=args.split()[-1];off='0'
    if ls[0].find('getelementptr')>=0:
        base,off=_scan('('+V+r') = getelementptr inbounds nuw i8, ptr '+re.escape(base)+r', i64 (\d+)',ls.pop(0))
    var,=_scan('('+V+') = load '+ty+', ptr '+re.escape(base)+r', align 8(?:, !(?:nonnull|noundef) !\d+)*',ls.pop(0))
    require(ls==['ret '+ty+' '+var],'inexact record projection')
    return int(off)

def _layout(cir,rir,prefix):
    common=('count','array','stride','size','align','extent')
    c={k:constant(cir,'am_'+k) for k in (*common,'payload','bound')}
    r={k:constant(rir,'am_'+k) for k in (*common,'record_align')}
    r['payload']=_slot(rir,'payload','ptr')
    r['length']=_slot(rir,'length','i64')
    if prefix:
        c['key']=constant(cir,'am_key')
        r['key']=_slot(rir,'key','i32')
        ty,args,ls=function(rir,'am_input')
        require(ty=='i32' and args.startswith('i32 ') and ls==['start:','ret i32 '+args.split()[-1]],'non-identity input conversion')
    require(0<c['extent']==r['extent']<2**31 and c['bound']>=1,'mismatched record bound')
    for d in (c,r):
        width=d['extent']*d['stride'] if d is c else 8
        require(d['count']+8<=d['size'] and d['array']+width<=d['size']<2**63 and d['align']>=8 and
                (d['count']+8<=d['array'] or d['array']+width<=d['count']),'overlapping record fields')
        slots=[('payload',d['bound'])] if d is c else [('payload',8),('length',8)]
        if prefix:slots.append(('key',4))
        seen=set()
        for k,w in slots:
            require(w<=65536 and d[k]+w<=d['stride'] and d['stride']*d['extent']<2**63,'invalid row slot')
            cells=set(range(d[k],d[k]+w))
            require(not cells & seen,'overlapping record slots');seen.update(cells)
    return c,r

@dataclass(frozen=True)
class Address:
    area:str
    byte:str

def _add(x,y):
    if x=='0':return y
    if y=='0':return x
    return f'(+ {x} {y})'

def _times(x,k):
    if x=='0':return '0'
    return f'(* {k} {x})'

def _eq(x,y):
    if isinstance(x,Address) and isinstance(y,Address):
        return _eq(x.byte,y.byte) if x.area==y.area else 'false'
    require(type(x)==type(y)==str and 'undef' not in (x,y),'ill-typed equality')
    return 'true' if x==y else f'(= {x} {y})'

def _phi(line):
    lhs,ty,rhs=_scan('('+V+r') = phi (ptr|i64) (.*)',line)
    entries=re.findall(r'\[ ([^ ,]+), %([-\w.$]+) \]',rhs)
    require(', '.join(f'[ {v}, %{b} ]' for v,b in entries)==rhs,'unsupported phi')
    require(not any(v.startswith('-') for v,_ in entries),'negative scan phi outside index domain')
    return lhs,ty,{b:v for v,b in entries}

def _partition(ir,name,is_c,prefix):
    _,args,ls=function(ir,name)
    args=re.sub(r'captures\([^)]*\)','',args)
    params=[a.split()[-1] for a in args.split(',')]
    require(len(params)==(2 if is_c or prefix else 3) and 'readonly' in args,'unexpected scan ABI')
    entry=str(len(params)) if is_c else 'start'
    blocks={};lab=entry
    for line in ls:
        if line.endswith(':'):lab=line[:-1];require(lab not in blocks,'duplicate label')
        else:blocks.setdefault(lab,[]).append(line)
    succ={b:re.findall(r'label %([-\w.$]+)',lines[-1]) for b,lines in blocks.items()}
    def reach(b):
        visited=set();todo=list(succ[b])
        while todo:
            x=todo.pop()
            if x not in visited:
                visited.add(x);todo.extend(succ[x])
        return visited
    cycle={b for b in blocks if b in reach(b)}
    if is_c:
        heads=[b for b in cycle if any(re.search(r'getelementptr .*\[\d+ x .*\].*i64 0, i64 %',l) for l in blocks[b])]
    else:heads=[b for b in cycle if ' = phi ' in blocks[b][0]]
    require(len(heads)==1 and all(cycle<=reach(b) for b in cycle),'expected one simple scan cycle')
    h=heads[0]
    # Fixed-point backwards liveness. Phi uses belong to the incoming edge.
    live={b:set() for b in blocks}
    phis={b:[_phi(l) for l in ls if ' = phi ' in l] for b,ls in blocks.items()}
    body={b:ls[len(phis[b]):] for b,ls in blocks.items()}
    inside={s.split()[0] for b in cycle for s in blocks[b] if ' = ' in s}
    again=True
    while again:
        again=False
        for b in blocks:
            need=set()
            for t in succ[b]:
                need.update(live[t]-{k for k,_,_ in phis[t]})
                need.update(args[b] for _,_,args in phis[t] if args[b].startswith('%'))
            for line in reversed(body[b]):
                lhs,sep,rhs=line.partition(' = ')
                if sep:need.discard(lhs)
                uses=re.findall(V,re.sub(r'label %[-\w.$]+|%".*?"|%struct\.[-\w.$]+','',rhs if sep else line))
                need.update(uses)
            if need!=live[b]:live[b]=need;again=True
    return params,entry,body,phis,cycle,h,live[h],inside

def _scan_paths(ir,name,d,is_c,prefix,step,inv=None):
    params,entry,body,phis,cycle,h,live,inside=_partition(ir,name,is_c,prefix)
    if not prefix:
        sym='strcmp' if is_c else 'memcmp'
        require(re.search(r'^declare i32 @'+sym+r'\(',ir,re.M) and
                not re.search(r'^(?:define [^\n]*@'+sym+r'\(|@'+sym+r'\s*=)',ir,re.M),
                'uncontracted local string comparison')
    flow=[];bad=[];trace=[];endpoints=[]
    layout=Layout(ir);stride=d['stride']
    ix='i' if step else '0'
    area='root' if is_c else 'data';origin=str(d['array']) if is_c else '0'
    row=lambda i:_add(origin,_times(i,stride))
    prev='(- i 1)' if step else '(- 1)'
    null=Address('null','0')
    init={params[0]:Address('root','0'),params[1]:'q' if prefix else Address('key','0')}
    if len(params)==3:init[params[2]]='qlen'
    if step:init=inv
    def obligation(path,condition,why):
        if condition!='true':
            bad.append(_and(path,neg(condition)));trace.append(why)
    def inbounds(path,a,width=0):
        upper=d['size'] if a.area=='root' else d['extent']*stride
        require(a.area in ('root','data'),'unrecognized allocation')
        obligation(path,f'(and (<= 0 {a.byte}) (<= {a.byte} {upper-width}))','allocation bound')
    def slot(path,a,ty,align):
        width={'ptr':8,'i32':4,'i64':8}[ty]
        inbounds(path,a,width)
        require(align in (1,2,4,8) and align<=(d['align'] if a.area=='root' else d['record_align']),'load alignment')
        obligation(path,f'(= (mod {a.byte} {align}) 0)','alignment')
        if a==Address('root',str(d['count'])) and ty=='i64':return 'n'
        if not is_c and a==Address('root',str(d['array'])) and ty=='ptr':return Address('data','0')
        require(a.area==area,'unmapped load')
        obligation(path,f'(< {ix} n)','active record')
        if ty=='i32' and prefix:field='key';val='v'
        elif ty=='i64' and not is_c:field='length';val='length'
        elif ty=='ptr' and not is_c:field='payload';val=Address('text',ix)
        else:raise ValueError('unmodeled load')
        obligation(path,_eq(a.byte,_add(row(ix),str(d[field]))),'record field '+field)
        return val
    def observe(path,p,length=None):
        if p==null:flow.append((path,'none','0'));return
        if prefix:
            if is_c:
                require(p.area=='root','payload is not in source array')
                # Return addresses are projected to byte offsets, with equality
                # against the required record proved under each exit guard.
                flow.append((path,'text_offset',p.byte))
            else:
                require(p.area=='text' and p.byte in (ix,prev),'unexpected string result')
                require(length==('length' if p.byte==ix else 'previous'),'mismatched fat-pointer length')
                flow.append((path,'text',p.byte))
        else:
            require(p.area==area,'returned record not borrowed from the table')
            flow.append((path,'item',p.byte))
    def visit(lab,pred,st,path,seen,fresh=False):
        if path=='false':return
        env=dict(st)
        def value(k):
            if k=='null':return null
            if k=='undef':return 'undef'
            if re.fullmatch(r'\d+',k):return k
            if re.fullmatch(r'-\d+',k):return '(- '+k[1:]+')'
            return env[k]
        if not fresh:
            bindings={lhs:value(choices[pred]) for lhs,ty,choices in phis[lab]}
            env.update(bindings)
            if lab==h and pred in cycle:
                flow.append((path,'next',_add(ix,'1')))
                endpoints.append((path,{k:env[k] for k in live}))
                return
        require(lab not in seen and len(seen)<64,'uncut loop')
        seen=seen|{lab}
        for raw in body[lab]:
            line=re.sub(r'(?:, !(?:alias\.scope|noalias|noundef|nonnull|tbaa|llvm\.loop|prof|range) !\d+)+$','',raw)
            require('!range ' not in raw,'unsupported metadata constraint')
            if '!nonnull ' in raw:
                require(' = load ptr, ' in line,'unsupported non-null attribute')
            if line.startswith('br label %'):
                return visit(line[10:],lab,env,path,seen)
            if line.startswith('br i1 '):
                x,u,w=_scan('br i1 ('+V+r'), label %([-\w.$]+), label %([-\w.$]+)',line)
                visit(u,lab,env,_and(path,env[x]),seen)
                visit(w,lab,env,_and(path,neg(env[x])),seen);return
            if line.startswith('ret ptr '):return observe(path,value(line[8:]))
            if line.startswith('ret { ptr, i64 } '):
                return observe(path,*value(line.split()[-1]))
            if line.startswith('tail call void @llvm.assume('):
                x,=_scan(r'tail call void @llvm.assume\(i1 ('+V+r')\)',line)
                obligation(path,env[x],'assume');continue
            if line=='unreachable' or (line.startswith('tail call fastcc void ') and body[lab][-1]=='unreachable'):
                obligation(path,'false','panic or unreachable');return
            lhs,op=_scan('('+V+r') = (.+)',line)
            if op.startswith('getelementptr '):
                ty,x,idx=_scan(r'getelementptr (?:inbounds nuw )?(.+?), ptr ('+V+r'), (.+)',op)
                p=env[x]
                if ty=='i8':
                    z,=_scan(r'i64 ([-\w.%]+)',idx);delta=value(z)
                else:
                    if is_c:
                        require(ty.startswith('['+str(d['extent'])+' x %struct.') and idx.startswith('i64 0, i64 ')
                                and layout.describe(ty)['element']['size']==stride,'unsupported C table access')
                    else:
                        require(ty.startswith('%"') and layout.describe(ty)['size']==stride,'wrong iterator stride')
                    z,=_scan(r'(?:i64 0, )?i64 ('+V+r')',idx)
                    obligation(path,_eq(value(z),ix),'record index')
                    delta=_times(value(z),stride)
                if 'nuw' in op:obligation(path,f'(<= 0 {delta})','nonnegative displacement')
                obligation(path,f'(and (<= (- 9223372036854775808) {delta}) (<= {delta} 9223372036854775807))','signed pointer displacement')
                v=Address(p.area,_add(p.byte,delta));inbounds(path,v)
            elif op.startswith('load '):
                t,x,a=_scan(r'load (ptr|i64|i32), ptr ('+V+r'), align (\d+)',op)
                v=slot(path,env[x],t,int(a))
                if '!nonnull ' in raw:require(isinstance(v,Address) and v!=null,'nullable load')
            elif op.startswith(('add ','mul ')):
                kind,x,y=_scan(r'(add|mul) (?:nuw )?(?:nsw )?i64 ('+V+r'), (\d+)',op)
                v=_times(value(x),int(y)) if kind=='mul' else _add(value(x),y)
                obligation(path,f'(and (<= 0 {v}) (<= {v} 9223372036854775807))','exact machine arithmetic')
            elif op.startswith('icmp '):
                kind,t,a,b=_scan(r'icmp (eq|ne|ult|ugt|ule|uge) (ptr|i64|i32) ('+V+r'), ([-\w.%]+)',op)
                x,y=value(a),value(b)
                # LLVM integer literals denote bit patterns. The scan model
                # represents all keys and counts as unsigned SMT integers.
                # Preserve signed displacement semantics for GEP separately.
                if t in ('i32','i64') and re.fullmatch(r'-?\d+',b):
                    y = str(int(b) % (1 << int(t[1:])))
                if kind in ('eq','ne'):
                    if x=='comparison':
                        require(y=='0','only string equality supported')
                        v='same' if not is_c else '(and (= length qlen) same)'
                    else:
                        if t=='ptr':
                            require(isinstance(x,Address) and isinstance(y,Address) and
                                    (null in (x,y) or (x.area==y.area and x.area in ('root','data'))),
                                    'pointer equality outside one allocation')
                        v=_eq(x,y)
                    if kind=='ne':v=neg(v)
                else:
                    require(t!='ptr' and x!='comparison' and y!='comparison','unsupported unsigned test')
                    require(t in ('i32','i64') and 'undef' not in (x,y),'invalid unsigned operand')
                    hi=(1 << int(t[1:]))-1
                    obligation(path,f'(and (<= 0 {x}) (<= {x} {hi}) (<= 0 {y}) (<= {y} {hi}))','unsigned comparison range')
                    v='('+{'ult':'<','ugt':'>','ule':'<=','uge':'>='}[kind]+' '+x+' '+y+')'
            elif op.startswith('tail call i32 @'):
                require(not prefix,'unknown call in integer scan')
                kind,args=_scan(r'tail call i32 @(strcmp|memcmp)\((.*)\)(?: #\d+)?',op)
                args=args.split(', ')
                require(len(args)==(2 if is_c else 3) and kind==('strcmp' if is_c else 'memcmp'),'unknown comparison')
                # Ignore advisory capture metadata only. A C string has a
                # terminator even when empty, whereas Rust slices can be empty
                # and dangling. Neither operand promises extra alignment.
                attrs = r'nonnull|noundef|readonly|nocapture|captures\(none\)'
                if is_c:attrs += r'|dereferenceable\(1\)'
                require(all(re.fullmatch(r'ptr (?:(?:'+attrs+r') )*'+V, arg) for arg in args[:2]),
                        'unjustified comparator argument assumption')
                if not is_c:
                    require(re.fullmatch(r'i64 (?:noundef )?(?:'+V+r'|\d+)',args[2]),
                            'unsupported memcmp length assumption')
                x,y=[env[a.split()[-1]] for a in args[:2]]
                require(y==Address('key','0'),'not compared with input key')
                expect=Address('root',_add(row(ix),str(d['payload']))) if is_c else Address('text',ix)
                obligation(path,_eq(x,expect),'text address')
                obligation(path,f'(< {ix} n)','active row')
                if not is_c:
                    k=value(args[2].split()[-1])
                    obligation(path,f'(and (= {k} qlen) (= {k} length))','equal complete lengths')
                v='comparison'
            elif op.startswith('insertvalue '):
                agg,t,x,j=_scan(r'insertvalue \{ ptr, i64 \} (poison|%[-\w.$]+), (ptr|i64) ('+V+r'), ([01])',op)
                if j=='0':
                    require(agg=='poison' and t=='ptr','invalid Option payload');v=(env[x],)
                else:
                    require(t=='i64' and len(env[agg])==1,'invalid Option length');v=env[agg]+(env[x],)
            else:raise ValueError('unmodeled scan operation '+op[:100])
            env[lhs]=v
        raise ValueError('scan block fell through')
    visit(h if step else entry,None,init,'true',set(),step)
    require(endpoints,'no structural continuation')
    if not step:
        inv={}
        for k,v in endpoints[0][1].items():
            if k not in inside:
                # A value carried from the preheader must remain a function
                # of stable inputs only, never of the first row's payload.
                require(not re.search(r'\b(?:length|previous|v|i|same|comparison|text|undef)\b',str(v)),'preheader depends on first element')
                inv[k]=v
            elif isinstance(v,Address):
                if prefix:
                    inv[k]=Address('root',row('(- i 1)')) if is_c else Address('text','(- i 1)')
                else:inv[k]=Address(area,row('i'))
            elif v=='length':inv[k]='previous'
            else:inv[k]='i'
    for path,env in endpoints:
        for k,orig in inv.items():
            def shift(expr):
                return re.sub(r'\bi\b',_add(ix,'1'),expr).replace('previous','length')
            exp=Address(orig.area,shift(orig.byte)) if isinstance(orig,Address) else shift(orig)
            obligation(path,_eq(env[k],exp),'cutpoint invariant '+k)
    return inv,dict(paths=flow,bad=bad,checks=trace,live=sorted(live),cut=h)

def discharge(cir,rir,cname,rel,fields,out,deadline):
    prefix=rel['form']=='last_prefix'
    from .inductive_heap import check_entry_abi
    c,r=_layout(cir,rir,prefix)
    check_entry_abi(cir,cname,rel['form'],True,c)
    check_entry_abi(rir,'automatch_entry',rel['form'],False,r)
    common=f'''(set-logic QF_LIA)
(declare-const n Int)
(declare-const i Int)
(declare-const q Int)
(declare-const v Int)
(declare-const length Int)
(declare-const previous Int)
(declare-const qlen Int)
(declare-const same Bool)
(assert (and (<= 0 n) (<= n {c['extent']}) (<= 0 q) (<= q 4294967295)
             (<= 0 v) (<= v 4294967295) (<= 0 qlen) (<= qlen 9223372036854775806)
             (<= 0 length) (< length {c['bound']}) (<= 0 previous) (< previous {c['bound']})))
'''
    checks=[];mismatch=[];detail={};domains={}
    for ir,name,d,side in [(cir,cname,c,True),(rir,'automatch_entry',r,False)]:
        inv=None
        for step in (False,True):
            inv,info=_scan_paths(ir,name,d,side,prefix,step,inv)
            label=('c-' if side else 'rust-')+('step' if step else 'entry')
            detail[label]=dict(**info,hypothesis={k:str(x) for k,x in inv.items()})
            paths=info['paths']
            valid='(and (<= 1 i) (< i n))' if step else '(= i 0)'
            checks.append(_and(valid,_or(info['bad']+[neg(_or([p for p,*_ in paths]))])))
            hit='(<= v q)' if prefix else '(and (= length qlen) same)'
            last='(= (+ i 1) n)'
            for guard,event,offset in paths:
                if event=='none':
                    correct='(or (= n 0) (and (= i 0) (> v q)))' if prefix else _or(['(= n 0)',_and(last,neg(hit))])
                elif event=='next':
                    correct=_and('(< (+ i 1) n)',hit if prefix else neg(hit),_eq(offset,'(+ i 1)'))
                elif prefix:
                    require(event in ('text','text_offset'),'expected string result')
                    def is_slot(slot):
                        x=slot if event=='text' else _add(str(c['array']+c['payload']),_times(slot,c['stride']))
                        return _eq(offset,x)
                    correct=_or([_and(hit,last,is_slot('i')),_and(neg(hit),'(> i 0)',is_slot('(- i 1)'))])
                else:
                    require(event=='item','expected item borrow')
                    at=_add(str(d['array']) if side else '0',_times('i',d['stride']))
                    correct=_and('(< i n)',hit,_eq(offset,at))
                mismatch.append(_and(valid,guard,neg(correct)))
            for ev in ('next','exit'):
                domains['domain-'+label+'-'+ev]=_and(valid,_or([p for p,e,_ in paths if (e=='next')==(ev=='next')]))
    (out/'induction.json').write_text(json.dumps(dict(c=c,rust=r,traces=detail),indent=2))
    outcomes={}
    for label,expr in {**domains,'memory-safety':_or(checks),'query':_or(mismatch)}.items():
        file=out/(label+'.smt2')
        file.write_text(common+'(assert '+expr+')\n(check-sat)\n')
        a=replay(file,deadline)
        require(a==('sat' if label.startswith('domain') else 'unsat'),label+' returned '+a)
        require(replay(file,deadline)==a,'replay disagreement')
        outcomes[label]=a
    return dict(schema_version=1,kind='inductive_heap',relation=rel,layout_fields=fields,
        inputs=f'Valid, aligned, immutable roots and disjoint owned storage with equal occupied prefixes of 0..{c["extent"]} ordered records in initialized live inline C arrays and Rust boxed arrays. Corresponding text fields have identical UTF-8 bytes without interior NUL, NUL-terminated on the C side, shorter than {c["bound"]} bytes. '+(
        'Equal unsigned 32-bit keys, any query, duplicates and unsorted inputs included.' if prefix else 'Same UTF-8 query bytes, NUL-terminated on C side, no interior NUL, at most isize::MAX-1 bytes. Standard strcmp/memcmp equality.'),
        observations=['equal presence and borrowed logical slot','complete read-only frame']+(['text length and bytes'] if prefix else []),
        termination='Each continuation increases the index by one within the occupied prefix. No concurrent mutation.',
        repository_equivalence='UNKNOWN'),outcomes

