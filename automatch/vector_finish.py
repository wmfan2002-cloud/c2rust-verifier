"""Two interior cursors mapped to a consumed Vec-backed writer.

The arbitrary byte observer represents extensional equality. Quantification is
over every addressable index including unused capacity, not selected examples.
"""
from .borrowed_heap import require,constant
from .extract import _mask_trivia
from .scan_ir import _slot
import re,json

def proposals(c,r):
    cp=[a['type'] for a in c.get('params',[])]
    if (len(cp)!=1 or not re.fullmatch(r'struct \w+ \*',cp[0]) or c.get('return_type')!='unsigned char *'
           or r.get('return_type')!='Vec<u8>' or r.get('params') or
           (r.get('receiver') or {}).get('type') not in ('self','mut self')
           or not re.fullmatch(r'\w+::\w+',r.get('qualified_name',''))):return []
    if '<<' not in c['body'] or 'shl' not in r['body']:return []
    return [dict(kind='region_view',form='consume_vector',c_type=cp[0][:-2],owner=r['qualified_name'].split('::')[0])]

def adapters(c,r,m,cp,rp):
    ct,rt=m['c_type'],m['owner']
    def fields(path,key):
        values=re.findall(r'\bstruct\s+'+key+r'\s*\{([^{}]+)\}',_mask_trivia(path.read_text()))
        require(len(values)==1,'writer declaration')
        return re.sub(r'\s+','',values[0])
    x=re.fullmatch(r'unsignedchar\*(\w+);unsignedchar\*(\w+);unsignedint(\w+);int(\w+);',fields(cp,ct.split()[1]))
    y=re.fullmatch(r'(\w+):Vec<u8>,(\w+):usize,(\w+):u32,(\w+):i32,?',fields(rp,rt))
    require(x and y and x.groups()[1:]==y.groups()[1:] and x[1].endswith(y[1]),'cursor correspondence')
    cs='#include <stddef.h>\n#include '+json.dumps(str(cp))+'\n'
    cs+=f'unsigned char *automatch_entry({ct} *s){{return {c["name"]}(s);}}\n'
    cs+=f'_Static_assert(sizeof({ct})==24 && _Alignof({ct})==8 && sizeof(int)==4, "ABI");\n'
    rs=f'#[unsafe(no_mangle)] pub fn automatch_entry(t:{rt})->Vec<u8>{{t.{r["name"]}()}}\n'
    for i,tag in enumerate(['length','pos','tag','count'],1):
        cs+=f'size_t am_{tag}(void){{return offsetof({ct},{x[i]});}}\n'
        if i>1:rs+=f'#[unsafe(no_mangle)] pub fn am_{tag}()->usize{{core::mem::offset_of!({rt},{y[i]})}}\n'
    rs+=f'const _:()=assert!(core::mem::offset_of!({rt},{y[1]})==0 && core::mem::size_of::<{rt}>()==40 && core::mem::size_of::<Vec<u8>>()==24 && core::mem::align_of::<{rt}>()==8);\n'
    for k,typ,expr in [('data','*const u8','as_ptr'),('length','usize','len'),('cap','usize','capacity')]:
        rs+=f'#[unsafe(no_mangle)] pub fn am_{k}(v:&Vec<u8>)->{typ}{{v.{expr}()}}\n'
    return cs,rs,dict(c_fields=x.groups(),rust_fields=y.groups())

def normalize(ir):
    # Vec capacity fits in isize. Reject any tighter range or other load.
    for line in ir.splitlines():
        if 'load i64, ptr ' not in line or '!range' not in line:continue
        m=re.search(r'!range !(\d+)',line)
        if m and ('!'+m[1]+' = !{i64 0, i64 -9223372036854775808}') in ir.splitlines():
            if re.search(r'load i64, ptr %(t|v), align 8, !range',line):
                ir=ir.replace(line,line.replace(', !range !'+m[1],''))
    return ir

def layout(ir,rust):
    d={k:constant(ir,'am_'+k) for k in ('pos','count','tag')}
    if not rust:
        d.update(size=24,length=constant(ir,'am_length'))
        require([d[k] for k in ('length','pos','tag','count')]==[0,8,16,20],'C writer ABI')
    else:
        d.update(size=40)
        # Only elide a proved, redundant isize bound in the pure length probe.
        ir=re.sub(r'(define [^\n]*@am_length\([^\n]*\nstart:\n[^\n]+\n  ('+r'%[-\w.]+'+r') = load i64,[^\n]+\n)  (%[-\w.]+) = icmp sgt i64 \2, -1\n  tail call void @llvm.assume\(i1 \3\)\n',r'\1',ir)
        for name in ['data','length','cap']:
            d[name]=_slot(ir,name,'ptr' if name=='data' else 'i64')
        require([d[k] for k in ('cap','data','length','pos','tag','count')]==[0,8,16,24,32,36],'Rust Vec ABI')
    return d

def discharge(cir,rir,m,fields,out,deadline):
    from .region_ir import _run,_discharge_vcs,Loc
    import z3 as z
    n,p,cap,j=z.BitVecs('length pending capacity arbitrary_offset',64)
    count,tag=z.BitVecs('count tag',32)
    old=z.BitVec('old_byte',8)
    common=n,p,cap,tag,count,j,None,old,None
    rir=normalize(rir)
    ds=[layout(ir,i) for i,ir in enumerate([cir,rir])]
    (cs,cb,ca),(rs,rb,ra)=[_run(ir,side,d,m,common) for ir,side,d in zip([cir,rir],['c','rust'],ds)]
    full=count==0
    pre=z.And(z.ULE(n,cap),z.ULE(cap,2**63-1),z.UGE(n,2),z.ULE(p,n-2),
              z.ULE(count,32),z.Implies(full,z.UGE(cap-n,2)))
    final=z.If(full,n+2,n)
    pending=z.If(full,n,p)
    left=z.If(full,z.BitVecVal(15,32),count-1)
    word=((tag<<1)|1)<<left
    diff=[]
    for pc,vc,hc in cs:
        for pr,vr,hr in rs:
            require(isinstance(vc,Loc) and vc.base=='bytes' and hr.get('moved') and hr['root',8][1].base=='bytes','ownership transfer')
            bad=[vc.index!=final,hc['root',0][1].index!=final,hc['root',8][1].index!=pending,
                 hc['root',20][1]!=left,hc['root',16][1]!=word,hr['root',16][1]!=final,
                 hr['root',0][1]!=cap,hr['root',8][1].index!=0,
                 z.And(z.ULT(j,final),hc['byte']!=hr['byte']),
                 z.And(z.UGE(j,final),z.Or(hc['touched'],hr['touched']))]
            # Prove every freshly exposed byte initialized. Private spare
            # storage is not read, even when its old contents are symbolic.
            for h in (hc,hr):bad.append(z.And(z.UGE(j,n),z.ULT(j,final),z.Not(h['touched'])))
            diff.append(z.And(pc,pr,z.Or(*bad)))
    log=_discharge_vcs({'domain-flush':z.And(pre,full),'domain-reuse':z.And(pre,z.Not(full)),
        'memory-safety':z.And(pre,z.Or(*cb,*rb)),'query':z.And(pre,z.Or(*diff))},out,deadline)
    return dict(inputs='Exclusive output region and Vec with identical length and capacity, arbitrary addressable sizes. Two-byte pending tag inside the live prefix. All u32 accumulators. C-defined shifts (counter 0 to 32), room for two more bytes if full. No growth required.',
        observations='Consuming finalization. Exact C end pointer, pending marker, count and accumulator. Ownership of the original Rust Vec transferred to result. Identical logical lengths and every live byte, including new initialized bytes. No spare-region writes.',
        form=m['form'],fields=fields,layout=ds,permissions=dict(c=ca,rust=ra),repository_equivalence='UNKNOWN'),log

