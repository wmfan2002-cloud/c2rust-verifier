"""Product of a prefix decoder with a moving-window copy.

The full call closure must be discharged first. A successful transfer
consumes destination space, including when a match refers to its own prefix.
Only reachable static-table rows are included in arithmetic bounds.
"""
import re
import z3 as z
from .stream_proof import (Resolver,record,struct,types,same,status,norm,children,
        require,local_function,capture,result,params,condensed)
from .ordered_proof import Binder
from .extract import _mask_trivia

def distinct(b,roles):
    rs=roles.split()
    require(len({b[k] for k in rs})==len(rs),'non-injective roles '+roles)

def digits(seq):
    values=seq.rstrip(',').split(',')
    require(all(re.fullmatch('0|[1-9][0-9]*',v) for v in values),'nonliteral table')
    return [int(v) for v in values]

def table_arrays(src,r,defs,p,q):
    tables={}
    body=condensed(src.path('rust',r).read_text())
    for name in ('lbits','lbase','dbits','dbase'):
        ct,rt,cap=('unsignedchar','u8',256) if name.endswith('bits') else ('unsignedshort','u16',65536)
        found,=[n for n in defs if norm(n).startswith('staticconst'+ct+p[name]+'[')]
        n,x=capture('staticconst'+ct+p[name]+r'\[(\d+)\]=\{([0-9,]+)\};',norm(found))
        y,=re.findall('const'+q[name]+r':\['+rt+';'+n+r'\]=\[([0-9,]+)\];',body)
        vals=digits(x);same(vals,digits(y));same(str(len(vals)),n)
        require(max(vals)<cap,'table range')
        tables[name]=vals
    return tables

def decode(plan,cf,cb,rf,rb):
    src=plan.src
    same((cf['return_type'],rf['return_type']),('int','i32'))
    *defs,loop=children(cb)
    same(len(defs),4)
    p=Binder(cf,'s lt dt');q=Binder(rf,'s lt dt')
    p(loop,'for ( ; ; ) { int @sym = @decode ( @s , @lt ) ; if ( @s -> @overflow ) { return @error ; } '
       'if ( @sym < 256 ) { if ( @s -> @dst == @s -> @end ) { return @full ; } * @s -> @dst ++ = @sym ; } '
       'else { int @len , @dist , @back ; int @i ; if ( @sym == 256 ) { return @ok ; } '
       'if ( @sym > @lt -> @max || @sym - 257 > 28 || @dt -> @max == - 1 ) { return @error ; } '
       '@sym -= 257 ; @len = @bits ( @s , @lbits [ @sym ] , @lbase [ @sym ] ) ; @dist = @decode ( @s , @dt ) ; '
       'if ( @dist > @dt -> @max || @dist > 29 ) { return @error ; } @back = @bits ( @s , @dbits [ @dist ] , @dbase [ @dist ] ) ; '
       'if ( @back > @s -> @dst - @s -> @start ) { return @error ; } if ( @s -> @end - @s -> @dst < @len ) { return @full ; } '
       'for ( @i = 0 ; @i < @len ; ++ @i ) { @s -> @dst [ @i ] = @s -> @dst [ @i - @back ] ; } @s -> @dst += @len ; } }')
    q(rb,'{ loop { let @sym = @decode ( @s , @lt ) ; if @s . @overflow { return @error ; } '
       'if @sym < 256 { if @s . @pos == @s . @dst . len ( ) { return @full ; } @s . @dst [ @s . @pos ] = @sym as u8 ; @s . @pos += 1 ; } '
       'else { if @sym == 256 { return @ok ; } if @sym > @lt . @max || @sym - 257 > 28 || @dt . @max == - 1 { return @error ; } '
       'let @index = ( @sym - 257 ) as usize ; let @len = @s . @bits ( @lbits [ @index ] as i32 , @lbase [ @index ] as i32 ) as usize ; '
       'let @dist = @decode ( @s , @dt ) ; if @dist > @dt . @max || @dist > 29 { return @error ; } let @du = @dist as usize ; '
       'let @back = @s . @bits ( @dbits [ @du ] as i32 , @dbase [ @du ] as i32 ) as usize ; '
       'if @back > @s . @pos { return @error ; } if @s . @dst . len ( ) - @s . @pos < @len { return @full ; } '
       'for @i in 0 .. @len { @s . @dst [ @s . @pos + @i ] = @s . @dst [ @s . @pos + @i - @back ] ; } @s . @pos += @len ; } } }')
    distinct(p,'start dst end');distinct(p,'s lt dt sym len dist back i')
    distinct(q,'s lt dt sym len dist back i du index')
    for key in ('error','ok','full'):
        same(p[key],q[key]);status(src,rf,p[key])
    tables=table_arrays(src,rf,defs,p,q)
    lookup=plan.call('prefix_lookup',p['decode'],q['decode'])
    reader=next(v for k,v in plan.checked.items() if k[0]=='bit_request')
    for a,lang in [(p,'c'),(q,'rust')]:same(reader[lang]['overflow'],a['overflow'])
    c,b=src.get('c',p['bits'])
    owner,=capture(r'&mut (\w+)',types(rf)[0])
    method,=[v for v in src.entries['rust'][q['bits']] if v['qualified_name'].split('<')[0]==owner]
    r,body=src.get('rust',q['bits'],method['qualified_name'])
    same((types(c),c['return_type']),([types(cf)[0],'int','int'],'unsigned int'))
    same((types(r),r['return_type'],r['receiver']['type']),(['i32','i32'],'i32','&mut self'))
    a=Binder(c,'s n base');d=Binder(r,'n base')
    a(b,'{ return @base + ( @n ? @read ( @s , @n ) : 0 ) ; }')
    d(body,'{ if @n == 0 { @base } else { @base + self . @read ( @n ) as i32 } }')
    same(a['read'],lookup['c']['read']);same(d['read'],lookup['rust']['read'])
    ct=struct(src,types(cf)[0][:-2]);rt=record(src,rf,owner)
    for k in ('start','dst','end'):require('unsignedchar*'+p[k]+';' in ct,'destination pointers')
    require(q['dst']+":&'amut[u8]," in rt and q['pos']+':usize,' in rt and q['pos']!=reader['rust']['pos'],'output cursor')
    require('int'+p['max']+';' in struct(src,types(cf)[1][:-2]) and q['max']+':i32,' in record(src,rf,types(rf)[1][1:]),'maximum symbol')
    ends={}
    for role,rows in [('l',29),('d',30)]:
        widths=tables[role+'bits'];bases=tables[role+'base']
        require(min(len(widths),len(bases))>=rows,'missing code range')
        pairs=list(zip(widths[:rows],bases[:rows]))
        require(all(0<=w<=24 and 1<=v<=2**31-2**w for w,v in pairs),'non-progressing or overflowing copy length')
        ends[role]=max(v+2**w-1 for w,v in pairs)
    pos,cap,n,back,i=z.Ints('produced capacity length distance copied')
    sym,dist=z.Ints('literal_code distance_code')
    bound=z.And(0<=pos,pos<=cap,cap<2**63)
    live=z.And(bound,1<=n,n<=ends['l'],1<=back,back<=ends['d'],back<=pos,n<=cap-pos)
    step=z.And(live,0<=i,i<n)
    v,k=z.Ints('probe old_value')
    M=z.Array('same_memory',z.IntSort(),z.IntSort())
    ca=pos+(i-back);ra=pos+i-back
    held,w,count=z.Ints('entry_bits width fetch_count')
    ready=held+8*count
    # Bit requests cannot overflow because widths are bounded by the checked tables.
    refill=z.And(0<=held,held<=32,0<=w,w<=24,count>=0,ready>=w,z.Or(count==0,ready-8<w))
    bit=z.BitVec('word',32)
    goals={'domain':bound,'domain-match':step,'domain-feedback':z.And(step,i>=back),
       'domain-short':z.And(bound,pos==cap),'domain-refill':refill,
       'refill':z.And(refill,z.Or(ready>32,count>4,ready-w<0,ready-w>32)),
       'memory-safety':z.And(step,z.Or(ca<0,ca>=pos+i,i-back<-(2**31),pos+i>=cap,pos+i>=2**63)),
       'termination':z.And(live,z.Or(cap-(pos+n)>=cap-pos,pos+n>cap)),
       'literal':z.And(bound,pos!=cap,sym>=0,sym<256,z.Or(pos+1>cap,cap-pos-1>=cap-pos,sym%256!=sym)),
       'table':z.And(sym>256,sym-257<=28,dist>=0,dist<=29,z.Or(sym-257<0,sym-257>=29,dist>=30)),
       'query':z.And(step,z.Select(z.Store(M,pos+i,z.Select(M,ca)),v)!=z.Select(z.Store(M,pos+i,z.Select(M,ra)),v))}
    for width in sorted(set(tables['lbits'][:29]+tables['dbits'][:30])):
        goals['base-range-'+str(width)]=z.UGE(bit & z.BitVecVal((1<<width)-1,32),z.BitVecVal(1<<width,32))
    return result('Valid immutable source and exclusive reader with arbitrary u32 tag, Boolean overflow, valid source cursor and 0..32 bits held. The literal table and any enabled distance table are paired initialized complete binary prefix tables as specified by the lookup subproof. A distance table with maximum -1 is disabled. A separate destination has 0 <= produced <= capacity <= PTRDIFF_MAX. Source and tables are disjoint from the destination. One-bit lookup and all extra-bit request preconditions are discharged internally.',
        'Matching return, reader state, every destination byte including overlapping copies and all initialized table fields, even on failure.',
        'remaining destination capacity, inner copy count, then prefix and reader ranks',arrays=tables,c=p.b,rust=q.b,dimensions=lookup['dimensions']),goals

def derive(ctx,m):
    plan=Resolver(ctx)
    rule={'prefix_copy':decode,'initialized_copy':initialize}[m['form']]
    contract,goals=rule(plan,*ctx.target('c'),*ctx.target('rust'))
    for key,formula in goals.items():
        require(key not in plan.goals,'duplicate transfer')
        plan.goals[key]=formula
    contract['closure']=[dict(key=list(k),contract=v) for k,v in plan.checked.items()]
    contract['calls']=plan.edges
    return contract,plan.goals


def initial_state(fn,body,lang,fields,dims):
    """Evaluate the exact constant array language over unknown previous contents."""
    from .ordered_proof import tokens
    state=[dict(counts=[None]*dims[0],table=[None]*dims[1],max=None) for _ in range(2)]
    names=params(fn)
    stmts=children(body); c=lang=='c'
    if c:
        var,=capture(r'int (\w+) ;',' '.join(tokens(stmts.pop(0))))
    def expr(raw,loop,index):
        parts=raw.split(' + ')
        require(0<len(parts)<20,'invalid affine expression')
        total=0
        for atom in parts:
            if loop and atom==loop:v=index
            else:
                require(re.fullmatch(r'0|[1-9]\d*',atom),'nonconstant address')
                v=int(atom)
            total+=v
        require(0<=total<2**31,'affine overflow')
        return total
    for stmt in stmts:
        text=' '.join(tokens(stmt))
        loop=None;limit=1
        if text.startswith('for '):
            if c:
                pat=r'for \( (\w+) = 0 ; \1 < ([1-9]\d*) ; \+\+ \1 \) \{ (.*) \}'
            else:pat=r'for (\w+) in 0 \.\. ([1-9]\d*) \{ (.*) \}'
            loop,number,text=capture(pat,text)
            if c:same(loop,var)
            require(loop not in names and int(number)<=65535,'induction variable')
            limit=int(number)
        owner,op,key,addr,rhs=capture(r'(\w+) (->|\.) (\w+)(?: \[ (.+?) \])? = (.+?) ;',text)
        same(op,'->' if c else '.')
        a=state[names.index(owner)]
        label,=[k for k in ('counts','table','max') if key==fields[k]]
        if not c and rhs.endswith(' as u16'):
            rhs=rhs[:-7]
            if rhs.startswith('( ') and rhs.endswith(' )'):rhs=rhs[2:-2]
        for j in range(limit):
            value=expr(rhs,loop,j)
            require(value<=65535,'narrowing')
            if label=='max':
                same(addr,None);a[label]=value
            else:
                at=expr(addr,loop,j)
                require(at<len(a[label]),'initializer out of bounds')
                a[label][at]=value
    for a in state:
        remain=1
        same(a['counts'][0],0)
        for n in a['counts'][1:]:
            require(n is not None and 0<=n<=2*remain,'inconsistent prefix histogram')
            remain=2*remain-n
        same(remain,0)
        count=sum(a['counts'])
        require(a['max'] is not None and count<=dims[1] and None not in a['table'][:count],'table not initialized')
    return state

def initialize(plan,c,b,r,rb):
    src=plan.src
    same((c['return_type'],r['return_type']),('int','i32'))
    p=Binder(c,'s');q=Binder(r,'s lt dt')
    p(b,'{ @build ( & @s -> @lt , & @s -> @dt ) ; return @copy ( @s , & @s -> @lt , & @s -> @dt ) ; }')
    q(rb,'{ @build ( @lt , @dt ) ; @copy ( @s , @lt , @dt ) }')
    distinct(p,'lt dt')
    cf,cb=src.get('c',p['copy']); rf,rr=local_function(src,q['copy'])
    same(types(cf)[0],types(c)[0]);same(types(rf)[0],types(r)[0])
    same(types(rf)[1:],[v.replace('&mut ','&') for v in types(r)[1:]])
    require(types(cf)[1]==types(cf)[2] and types(r)[1]==types(r)[2],'paired layout')
    ct=struct(src,types(c)[0][:-2])
    for name in ('lt','dt'):require(types(cf)[1][:-2].replace(' ','')+p[name]+';' in ct,'embedded tree field')
    parent,goals=decode(plan,cf,cb,rf,rr)
    lookup=next(v for k,v in plan.checked.items() if k[0]=='prefix_lookup')
    states=[]
    for lang,call,fun,names in [('c',src.get('c',p['build']),types(cf)[1:],p),('rust',local_function(src,q['build']),types(r)[1:],q)]:
        f,block=call
        same(types(f),fun);same(f['return_type'],'void' if lang=='c' else '()')
        fields=dict(lookup[lang],max=parent[lang]['max'])
        states.append(initial_state(f,block,lang,fields,parent['dimensions']))
    same(states[0],states[1])
    i=z.Int('observed_cell')
    for idx,st in enumerate(states[0]):
        goal=[]
        for hist in (st['counts'],st['table']):
            # Common previous value for each unwritten entry, all indices arbitrary.
            values=hist
            occupied=sum(t is not None for t in values)
            require(all(v is not None for v in hist[:occupied]),'non-contiguous initializer')
            goal.append(z.And(i>=occupied,i<len(hist),i<sum(st['counts']) if hist is st['table'] else i<len(hist)))
        goals['live-init-'+str(idx)]=z.Or(*goal)
    return result('Valid immutable source, exclusive reader with arbitrary u32 tag, Boolean overflow, valid source cursor and 0..32 occupied bits. Separate destination with produced offset between zero and capacity <= PTRDIFF_MAX. Two exclusive paired table regions with arbitrary initialized contents. No prefix assumptions at entry.',
       'Identical status, reader and destination, both freshly built tables including unmodified suffixes and all partial-output error states.',
       'constant initializer loops then '+parent['rank'],transfer=parent,initializers=states[0]),goals
