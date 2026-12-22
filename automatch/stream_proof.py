"""Parametric stream refinements and compositional source certificates.

A rule supplies a typed view, symbolic transfer and side conditions. Callee
transfer is only exposed after checking its live definition. The root
certificate includes all local proof obligations with distinct labels.
"""
import re,hashlib
import z3 as z
from .family_proof import require,at,txt,norm,children,one
from .decision_ir import un
from .token_fold import capture,params,types
from .ordered_proof import Binder,struct
from .extract import _mask_trivia

def same(a,b):
    require(a==b,'unmodelled stream transition '+str(a)[:84])
def condensed(s):return re.sub(r'\s','',_mask_trivia(s))
def assertion(n,condition):
    same(capture(r'\(__builtin_expect\(!\((.*)\),0\)\?__assert_rtn\(__func__,"[^"]+",[0-9]+,"[^"]+"\):\(void\)0\);',norm(n))[0],condition)
def record(ctx,r,ty):
    b,=re.findall(r'\bstruct\s+'+ty+r"(?:<'\w+>)?\s*\{([^{}]*)\}",_mask_trivia(ctx.path('rust',r).read_text()))
    return re.sub(r'\s','',b)
def status(ctx,r,key):
    v,=re.findall(r'\b'+key+r'\s*=\s*(-?\d+)\s*[,}]',ctx.unit)
    files={ctx.path('rust',r),ctx.roots['rust']/'src/lib.rs'}
    val,={x for f in files for x in re.findall(r'\bconst\s+'+key+r'\s*:\s*i32\s*=\s*(-?\d+);',_mask_trivia(f.read_text()))}
    same(v,val)
    return int(v)
def result(inputs,observations,rank,**facts):
    return dict(inputs=inputs,observations=observations,rank=rank,**facts)

class Resolver:
    def __init__(self,src):
        self.src=src;self.visiting=[];self.checked={};self.goals={};self.edges=[]
    def prove(self,rule,c,r,top=False):
        key=(rule,c[0]['qualified_name'],r[0]['file'],r[0]['qualified_name'])
        if self.visiting:self.edges.append((self.visiting[-1],key))
        require(key not in self.visiting,'unproved cyclic summary')
        if key in self.checked:return self.checked[key]
        self.visiting.append(key)
        contract,goals=RULES[rule](self,*c,*r)
        require({'query','domain','memory-safety'}<=goals.keys(),'missing proof case')
        self.visiting.pop()
        for name,f in goals.items():
            label=name if top else ('domain-' if name.startswith('domain') else '')+str(len(self.checked))+'-'+rule+'-'+name
            require(label not in self.goals,'shadowed obligation')
            self.goals[label]=f
        self.checked[key]=contract
        return contract
    def call(self,rule,cn,rn,owner=None):
        c=self.src.get('c',cn)
        # Disambiguate free functions in the caller's own module. Imported
        # and re-exported calls require an explicit resolution rule.
        if not owner:
            r=local_function(self.src,rn)
        else:r=self.src.get('rust',rn,owner+'::'+rn)
        return self.prove(rule,c,r)
def local_function(src,rn):
    items=src.entries['rust'].get(rn,[])
    local=[x for x in items if x['file']==src.r['file'] and not x['receiver'] and not x['scope_kinds']]
    require(len(local)==1,'module-local function missing')
    return src.get('rust',rn,local[0]['qualified_name'],file=src.r['file'])

def load_terms(expr,base,lang,bits):
    """Infer a permutation of zero-extended input bytes from OR/shift trees."""
    n=un(expr)
    if n.type=='binary_expression' and txt(at(n,'operator'))=='|':
        return sum([load_terms(x,base,lang,bits) for x in children(n)],[])
    shift=0
    if n.type=='binary_expression':
        same(txt(at(n,'operator')),'<<')
        right=norm(at(n,'right'))
        require(re.fullmatch(r'0|[1-9]\d*',right),'constant shift')
        shift=int(right);n=un(at(n,'left'))
    text=norm(n)
    if lang=='c':
        same(n.type,'cast_expression')
        same(norm(at(n,'type')),'unsignedint')
        sub=norm(at(n,'value'))
    else:
        same(n.type,'type_cast_expression')
        same(norm(at(n,'type')),'u'+str(bits))
        sub=norm(at(n,'value'))
    if isinstance(base,tuple):
        stem,offset=base
        ix,=capture(re.escape(stem+'['+offset)+r'(?:\+([1-9]\d*))?\]',sub)
        index=ix or '0'
    else:index,=capture(re.escape(base)+r'\[(0|[1-9]\d*)\]',sub)
    require(shift%8==0 and shift<bits,'byte-aligned shift')
    return [(int(index),shift)]
def unpack(plan,data,bits):
    acc=z.BitVecVal(0,bits)
    for i,shift in plan:acc=acc|(z.ZeroExt(bits-8,data[i])<<shift)
    return acc

def word(res,c,b,r,rb):
    same(types(c),['const unsigned char *']);same(types(r),['&[u8]'])
    same(c['return_type'],'unsigned int')
    require(r['return_type'] in ('u16','u32'),'unsigned word result')
    bits=int(r['return_type'][1:])
    ret=one(b);same(ret.type,'return_statement')
    cp=load_terms(one(ret),params(c)[0],'c',32)
    rp=load_terms(one(rb),params(r)[0],'rust',bits)
    w=len(cp)
    require(1<=w<=4 and len(rp)==w,'unsupported width')
    for plan in [cp,rp]:
        same(sorted(j for j,_ in plan),list(range(w)))
        same(sorted(j for _,j in plan),list(range(0,w*8,8)))
    data=[z.BitVec('load_byte'+str(i),8) for i in range(w)]
    n,i=z.Ints('load_length load_offset')
    pre=z.And(n>=0,n<2**63,i>=0,i<=n,n-i>=w)
    return result('Any initialized immutable byte extent with at least '+str(w)+' bytes remaining, including nonzero offsets.',
        'Numerically equal unsigned word and immutable frame. No alignment beyond byte alignment.','straight-line',width=w,c=cp,rust=rp,bits=bits),{
        'domain':pre,'domain-last':z.And(pre,n==i+w,i>0),
        'memory-safety':z.And(pre,z.Or(*[i+h>=n for h,_ in cp+rp])),
        'query':unpack(cp,data,32)!=z.ZeroExt(32-bits,unpack(rp,data,bits))}

def framed(res,c,b,r,rb):
    p=Binder(c,'s');q=Binder(r,'s')
    decl,short,first,second,inv,inc,trunc,small,loop,reset1,reset2,ret=children(b)
    p(decl,'unsigned int @len , @inv ;')
    p(short,'if ( @s -> @end - @s -> @in < 4 ) { return @bad ; }')
    p(first,'@len = @read ( @s -> @in ) ;')
    p(second,'@inv = @read ( @s -> @in + 2 ) ;')
    mask,=capture(r'if\('+p['len']+r'!=\(~'+p['inv']+r'&(0x[0-9a-fA-F]+)\)\)\{return'+p['bad']+r';\}',norm(inv))
    p(inc,'@s -> @in += 4 ;')
    p(trunc,'if ( @s -> @end - @s -> @in < @len ) { return @bad ; }')
    p(small,'if ( @s -> @out_end - @s -> @out < @len ) { return @small ; }')
    p(loop,'while ( @len -- ) { * @s -> @out ++ = * @s -> @in ++ ; }')
    p(reset1,'@s -> @tag = 0 ;');p(reset2,'@s -> @nbits = 0 ;');p(ret,'return @ok ;')
    a,first,second,inv,inc,trunc,small,loop,move1,move2,tag,bits,ret=children(rb)
    q(a,'if @s . @in . len ( ) - @s . @i < 4 { return @bad ; }')
    q(first,'let @len = @read ( & @s . @in [ @s . @i .. ] ) as usize ;')
    q(second,'let @inv = @read ( & @s . @in [ @s . @i + 2 .. ] ) as usize ;')
    rmask,=capture('if'+q['len']+r'!=\(\(!'+q['inv']+r'\)&(0x[0-9a-fA-F]+)\)\{return'+q['bad']+r';\}',norm(inv))
    q(inc,'@s . @i += 4 ;')
    q(trunc,'if @s . @in . len ( ) - @s . @i < @len { return @bad ; }')
    q(small,'if @s . @out . len ( ) - @s . @j < @len { return @small ; }')
    q(loop,'for @k in 0 .. @len { @s . @out [ @s . @j + @k ] = @s . @in [ @s . @i + @k ] ; }')
    q(move1,'@s . @i += @len ;');q(move2,'@s . @j += @len ;')
    q(tag,'@s . @tag = 0 ;');q(bits,'@s . @nbits = 0 ;');q(ret,'@ok')
    same(int(mask,16),65535);same(int(rmask,16),65535)
    codes={}
    for k in ('ok','small','bad'):
        same(p[k],q[k]);codes[k]=status(res.src,r,p[k])
    require(len({q[k] for k in ('i','j','tag','nbits')})==4,'aliased cursors')
    ct=struct(res.src,types(c)[0][:-2]);rt=record(res.src,r,types(r)[0].removeprefix('&mut '))
    for name in ('in','end','out','out_end'):
        require('unsignedchar*'+p[name]+';' in ct,'C pointer type')
    for name in ('i','j'):require(q[name]+':usize,' in rt,'Rust position type')
    for name in ('tag','nbits'):
        same(p[name],q[name])
        require('int'+p[name]+';' in ct and p[name]+':'+('u32' if name=='tag' else 'i32')+',' in rt,'accumulator shape')
    summary=res.call('word_load',p['read'],q['read']);same(summary['width'],2)
    I,O,i,j,n,inv,t,k=z.Ints('input_length output_length start_in start_out copy_size complement observer copied')
    pre=z.And(0<=i,i<=I,I<2**63,0<=j,j<=O,O<2**63,n>=0,n<65536,inv>=0,inv<65536)
    header=z.And(I-i>=4,n==65535-inv)
    have=z.And(header,I-i-4>=n)
    copy=z.And(have,O-j>=n)
    transfer=z.And(pre,copy,k>=0,k<n)
    fresh,old=z.Ints('source_byte old_dest')
    cbyte=z.If(z.And(copy,t>=j,t<j+n),fresh,old)
    rbyte=z.If(z.And(copy,t-j>=0,t-j<n),fresh,old)
    cc=z.If(z.Not(have),codes['bad'],z.If(O-j<n,codes['small'],codes['ok']))
    rr=z.If(z.Or(i+4>I,n+inv!=65535,i+4+n>I),codes['bad'],z.If(j+n>O,codes['small'],codes['ok']))
    return result('Any disjoint initialized source and mutable destination with valid cursor offsets, including EOF. Nonnull C base pointers into live objects. Extents below PTRDIFF_MAX.',
        'Exact status, both cursors, tag and bit count, every written or untouched byte. Invalid header leaves state unchanged. Valid header consumes four bytes also on subsequent errors. Unrelated reader fields framed.',
        'bytes remaining in payload',c=p.b,rust=q.b,load=summary,codes=codes),{
        'domain':pre,'domain-short':z.And(pre,I-i<4),'domain-corrupt':z.And(pre,I-i>=4,z.Not(header)),
        'domain-truncated':z.And(pre,header,z.Not(have)),'domain-small':z.And(pre,have,z.Not(copy)),
        'domain-empty':z.And(pre,copy,n==0),'domain-copy':z.And(transfer,n==65535),
        'header-transfer':z.And(pre,I-i>=4,z.Or(i+2>I,I-(i+2)<2)),
        'memory-safety':z.And(transfer,z.Or(i+4+k>=I,j+k>=O,n-(k+1)>=n-k)),
        'query':z.And(pre,z.Or(cc!=rr,cbyte!=rbyte,header!=z.And(i+4<=I,n+inv==65535),
            copy!=z.And(i+4+n<=I,n+inv==65535,j+n<=O)))}


RULES={'word_load':word,'framed_copy':framed}
def derive(ctx,m):
    resolver=Resolver(ctx)
    contract=resolver.prove(m['form'],ctx.target('c'),ctx.target('rust'),True)
    contract['closure']=[dict(key=list(k),contract=v) for k,v in resolver.checked.items() if v is not contract]
    contract['calls']=resolver.edges
    return contract,resolver.goals


def reader(res,c,r):
    same(types(c)[1:],['int']);same(types(r),['i32'])
    same(r['receiver']['type'],'&mut self')
    own=r['qualified_name'].split('::')[0]
    ct=struct(res.src,types(c)[0][:-2]);rt=record(res.src,r,own.split('<')[0])
    return own,ct,rt

def refill(res,c,b,r,rb):
    own,ct,rt=reader(res,c,r);p=Binder(c,'s n');q=Binder(r,'n')
    same(c['return_type'],'void');same(r['return_type'],'()')
    check,loop,final=children(b)
    assertion(check,p['n']+'>=0&&'+p['n']+'<=32')
    p(loop,'while ( @s -> @bits < @n ) { if ( @s -> @data != @s -> @end ) { @s -> @tag |= ( unsigned int ) * @s -> @data ++ << @s -> @bits ; } else { @s -> @overflow = 1 ; } @s -> @bits += 8 ; }')
    assertion(final,p['s']+'->'+p['bits']+'<=32')
    q(rb,'{ while self . @bits < @n { if self . @pos < self . @data . len ( ) { self . @tag |= ( self . @data [ self . @pos ] as u32 ) << self . @bits ; self . @pos += 1 ; } else { self . @overflow = true ; } self . @bits += 8 ; } }')
    for role,tc,tr in [('bits','int','i32'),('tag','unsignedint','u32'),('overflow','int','bool')]:
        same(p[role],q[role])
        require(tc+p[role]+';' in ct and q[role]+':'+tr+',' in rt,'tag types')
    require(p['data']!=p['end'] and 'unsignedchar*'+p['data']+';' in ct and 'unsignedchar*'+p['end']+';' in ct
        and q['pos']+':usize,' in rt and q['data']+":&'a[u8]," in rt and p['bits']!=p['overflow'],'reader shape')
    n,bits,at_,size,count=z.Ints('requested occupied cursor extent fetches')
    pre=z.And(0<=bits,bits<=32,n>=0,n<=32,at_>=0,at_<=size,size<2**63,
         0<=count,count<=4,bits+8*count<=32,bits+8*count>=n,z.Or(count==0,bits+8*(count-1)<n))
    step=z.And(pre,bits<n)
    live=at_!=size
    tag=z.BitVec('old_tag',32);byte=z.BitVec('input_byte',8)
    sh=z.Int2BV(bits,32)
    new=tag|(z.ZeroExt(24,byte)<<sh)
    ctag=z.If(live,new,tag);rtag=z.If(at_<size,new,tag)
    updated=z.If(live,at_+1,at_)
    return result('Any addressable immutable source and exclusive reader with valid offset, arbitrary u32 tag, Boolean overflow and 0..32 occupied bits. Request 0..32 with final bit count at most 32 as asserted in C. Valid source and one-past pointers.',
        'Matching cursor, tag, bit count, sticky EOF and unchanged destination, source and other fields.','remaining byte fetches',c=p.b,rust=q.b),{
        'domain':pre,'domain-eof':z.And(step,at_==size),'domain-four':z.And(step,count==4,size>4),
        'memory-safety':z.And(step,z.Or(bits>=32,updated>size,bits+8>32,count<=0)),
        'progress':z.And(step,z.Or(count-1>=count,bits+8+8*(count-1)<n,z.And(count>1,bits+8>=n))),
        'query':z.And(pre,z.Or((bits<n)!=(count>0),live!=(at_<size),ctag!=rtag))}

def take(res,c,b,r,rb):
    own,ct,rt=reader(res,c,r);p=Binder(c,'s n');q=Binder(r,'n')
    same(c['return_type'],'unsigned int');same(r['return_type'],'u32')
    decl,test,bits,tag,minus,ret=children(b)
    p(decl,'unsigned int @tmp ;')
    p(bits,'@tmp = @s -> @tag & ( ( 1UL << @n ) - 1 ) ;')
    p(tag,'@s -> @tag >>= @n ;')
    p(minus,'@s -> @bits -= @n ;');p(ret,'return @tmp ;')
    assertion(test,p['n']+'>=0&&'+p['n']+'<='+p['s']+'->'+p['bits'])
    q(rb,'{ let @mask = if @n >= 32 { u32 :: MAX } else { ( 1u32 << @n ) - 1 } ; let @res = self . @tag & @mask ; self . @tag = if @n >= 32 { 0 } else { self . @tag >> @n } ; self . @bits -= @n ; @res }')
    for role,tc,tr in [('bits','int','i32'),('tag','unsignedint','u32')]:
        same(p[role],q[role])
        require(tc+p[role]+';' in ct and q[role]+':'+tr+',' in rt,'field type')
    n,x=z.BitVecs('take_n tag_word',32);avail=z.BitVec('held',32)
    pre=z.And(z.ULE(n,avail),z.ULE(avail,32),z.ULT(n,32))
    left=z.Extract(31,0,z.ZeroExt(32,x)&((z.BitVecVal(1,64)<<z.ZeroExt(32,n))-1))
    right=x&((z.BitVecVal(1,32)<<n)-1)
    return result('Any u32 tag and available bit count from 0 to 32. Request between 0 and available, strictly below 32 because the C right shift by its width is undefined.',
        'Equal extracted word, shifted tag and decremented live count. No other effects.','straight-line',c=p.b,rust=q.b),{
        'domain':pre,'domain-last':z.And(pre,n==31),'domain-zero':z.And(pre,n==0),
        'memory-safety':z.And(pre,z.Or(z.UGE(n,32),z.UGT(avail-n,32))),
        'query':z.And(pre,z.Or(left!=right,z.And(n==1,z.UGT(left,1))))}

def request(res,c,b,r,rb):
    own,ct,rt=reader(res,c,r);p=Binder(c,'s n');q=Binder(r,'n')
    same(c['return_type'],'unsigned int');same(r['return_type'],'u32')
    p(b,'{ @refill ( @s , @n ) ; return @take ( @s , @n ) ; }')
    q(rb,'{ self . @refill ( @n ) ; self . @take ( @n ) }')
    a=res.call('bit_refill',p['refill'],q['refill'],own)
    d=res.call('bit_take',p['take'],q['take'],own)
    for k in ('bits','tag'):same(a['c'][k],d['c'][k]);same(a['rust'][k],d['rust'][k])
    n,held,count=z.Ints('request initial held_bytes')
    final=held+8*count
    pre=z.And(0<=n,n<32,held>=0,held<=32,count>=0,count<=4,final<=32,final>=n,z.Or(count==0,final-8<n))
    frontier=z.Int('rust_fetch_count')
    rust=z.And(frontier>=0,frontier<=4,held+8*frontier>=n,z.Or(frontier==0,held+8*(frontier-1)<n))
    return result(a['inputs']+' '+d['inputs']+' The availability test applies after refill.',
        'Refill followed by extraction, with the same result and complete reader frame.','callee measures',c=a['c'],rust=a['rust']),{
        'domain':pre,'domain-max':z.And(pre,n==31),'domain-empty':z.And(pre,n==0),
        'transfer':z.And(pre,z.Or(final<n,final>32,n>=32)),
        'memory-safety':z.And(pre,z.Or(final-n<0,final-n>32)),
        'query':z.And(pre,rust,z.Or(frontier!=count,held+8*frontier-n!=final-n))}
RULES.update(bit_refill=refill,bit_take=take,bit_request=request)


def layout(res,c,r,p,q):
    ct=struct(res.src,types(c)[-1].removeprefix('const ')[:-2] if len(types(c))==2 else types(c)[0][:-2])
    rt=record(res.src,r,types(r)[-1][1:] if len(types(r))==2 else types(r)[0].removeprefix('&mut '))
    dims=[]
    for field in ('counts','table'):
        n,=re.findall(r'unsignedshort'+p[field]+r'\[(\d+)\];',ct)
        require(q[field]+':[u16;'+n+'],' in rt,'array extent')
        dims.append(int(n))
    if 'max' in p.b:
        require('int'+p['max']+';' in ct and q['max']+':i32,' in rt,'max field')
    require(p['counts']!=p['table'] and q['counts']!=q['table'] and 2<=dims[0]<=29 and 2<=dims[1]<=65535,'table shape')
    return dims

def lookup(res,c,b,r,rb):
    p=Binder(c,'s t');q=Binder(r,'s t')
    base,length,loop,assertion2,ret=children(b)
    p(base,'int @base = 0 , @off = 0 ;');p(length,'int @len ;')
    p(ret,'return @t -> @table [ @base + @off ] ;')
    require(loop.type=='for_statement' and not at(loop,'condition'),'indefinite prefix loop')
    p(at(loop,'initializer'),'@len = 1');p(at(loop,'update'),'++ @len')
    update,check,branch,inc,sub=children(at(loop,'body'))
    p(update,'@off = 2 * @off + @read ( @s , 1 ) ;')
    p(branch,'if ( @off < @t -> @counts [ @len ] ) { break ; }')
    p(inc,'@base += @t -> @counts [ @len ] ;');p(sub,'@off -= @t -> @counts [ @len ] ;')
    base,off,length,lp,idx,guard,ret=children(rb)
    q(base,'let mut @base : i32 = 0 ;');q(off,'let mut @off : i32 = 0 ;');q(length,'let mut @len : usize = 1 ;')
    require(un(lp).type=='loop_expression','prefix loop')
    guard1,update,read,branch,inc,sub,advance=children(at(un(lp),'body'))
    q(update,'@off = 2 * @off + @s . @read ( 1 ) as i32 ;')
    q(read,'let @n = @t . @counts [ @len ] as i32 ;')
    q(branch,'if @off < @n { break ; }')
    q(inc,'@base += @n ;');q(sub,'@off -= @n ;');q(advance,'@len += 1 ;')
    q(idx,'let @idx = ( @base + @off ) as usize ;')
    q(ret,'@t . @table [ @idx ] as i32')
    levels,capacity=layout(res,c,r,p,q)
    maxlen=levels-1
    assertion(check,p['len']+'<='+str(maxlen))
    total=p['base']+'+'+p['off']
    assertion(assertion2,total+'>=0&&'+total+'<'+str(capacity))
    require(re.fullmatch('if'+q['len']+'>'+str(maxlen)+r'\{return\d+;\}',norm(guard1)) and re.fullmatch('if'+q['idx']+'>='+str(capacity)+r'\{return\d+;\}',norm(guard)),'fallback guards')
    owner,=capture(r'&mut (\w+)',types(r)[0])
    method,=[v for v in res.src.entries['rust'][q['read']] if v['qualified_name'].split('<')[0]==owner]
    dep=res.call('bit_request',p['read'],q['read'],method['qualified_name'].split('::')[0])
    # Canonical prefix levels: unassigned slots double between levels.
    # An arbitrary paired reader bit is enough. Prove total decoding for
    # every complete table, including code sets of mixed lengths.
    slots,offset,base,count,bit=z.Ints('active_slots rank first_index codes next_bit')
    held=z.Int('entry_bits')
    wide=2**maxlen
    avail=2*slots;raw=2*offset+bit
    pre=z.And(0<slots,slots<=wide//2,offset>=0,offset<slots,base>=0,count>=0,count<=avail,base+count<=capacity,bit>=0,bit<=1)
    hit=raw<count
    rbase=z.If(hit,base,base+count);roff=z.If(hit,raw,raw-count)
    goals={'domain':pre,'domain-hit':z.And(pre,hit),'domain-more':z.And(pre,z.Not(hit)),
       'memory-safety':z.And(pre,z.Or(raw>=2**31,raw<0,rbase<0,rbase>=2**31,z.And(hit,rbase+roff>=capacity))),
       'transfer':z.And(held>=0,held<=32,z.Or(z.If(held==0,8,held)-1<0,z.If(held==0,8,held)-1>32)),
       'rank':z.And(pre,z.Not(hit),z.Or(roff<0,roff>=avail-count,avail-count<=0)),
       'last':z.And(pre,avail==count,z.Not(hit)),
       'query':z.And(pre,z.Or(rbase+roff!=base+raw,hit!=(raw-count<0)))}
    # Independent recurrence for each possible level proves its slot
    # ceiling without assuming the remaining number of symbols.
    for depth in range(1,levels):
        goals['level-'+str(depth)]=z.And(pre,slots<=2**(depth-1),avail-count>2**depth)
    return result(dep['inputs']+' One-bit requests only. Paired initialized count and symbol tables forming a complete binary prefix code. Start with one slot, double and subtract the count at each depth. Slots stay nonnegative, end at zero, and cumulative counts fit the symbol array.',
        'Exact symbol and reader effects including EOF, with the table and destination unchanged. Incomplete tables and calls violating a C assertion are outside this theorem.',
        'remaining code levels',dimensions=[levels,capacity],c=p.b,rust=q.b),goals

def scatter(res,c,b,r,rb):
    # Counting, exclusive prefix scan, stable scatter. Reject additional
    # effects, unchecked aliases between read and write streams or a
    # variable width not justified by the representation.
    p=Binder(c,'t a n');q=Binder(r,'t a n')
    decl,vars_,check,clear,empty,collect,scan,test,emit,finish,ret=children(b)
    length,=capture(r'unsignedshort\w+\[([1-9]\d*)\];',norm(decl))
    p(decl,'unsigned short @offs [ '+length+' ] ;')
    p(vars_,'unsigned int @i , @next , @available ;')
    p(clear,'for ( @i = 0 ; @i < '+length+' ; ++ @i ) { @t -> @counts [ @i ] = 0 ; }')
    p(empty,'@t -> @max = - 1 ;')
    same(collect.type,'for_statement')
    p(at(collect,'initializer'),'@i = 0');p(at(collect,'condition'),'@i < @n');p(at(collect,'update'),'++ @i')
    checked,action=children(at(collect,'body'))
    p(action,'if ( @a [ @i ] ) { @t -> @max = @i ; @t -> @counts [ @a [ @i ] ] ++ ; }')
    p(scan,'for ( @available = 1 , @next = 0 , @i = 0 ; @i < '+length+' ; ++ @i ) { unsigned int @used = @t -> @counts [ @i ] ; if ( @used > @available ) { return @err ; } @available = 2 * ( @available - @used ) ; @offs [ @i ] = @next ; @next += @used ; }')
    p(test,'if ( ( @next > 1 && @available > 0 ) || ( @next == 1 && @t -> @counts [ 1 ] != 1 ) ) { return @err ; }')
    p(emit,'for ( @i = 0 ; @i < @n ; ++ @i ) { if ( @a [ @i ] ) { @t -> @table [ @offs [ @a [ @i ] ] ++ ] = @i ; } }')
    p(finish,'if ( @next == 1 ) { @t -> @counts [ 1 ] = 2 ; @t -> @table [ 1 ] = @t -> @max + 1 ; }')
    p(ret,'return @ok ;')
    decl,clear,empty,collect,start,init,scan,test,emit,finish,ret=children(rb)
    q(decl,'let mut @offs = [ 0u16 ; '+length+' ] ;')
    q(clear,'for @i in 0 .. '+length+' { @t . @counts [ @i ] = 0 ; }')
    q(empty,'@t . @max = - 1 ;')
    q(collect,'for @i in 0 .. @n { let @k = @a [ @i ] ; if @k != 0 { @t . @max = @i as i32 ; @t . @counts [ @k as usize ] += 1 ; } }')
    q(start,'let mut @available : u32 = 1 ;');q(init,'let mut @next : u32 = 0 ;')
    q(scan,'for @i in 0 .. '+length+' { let @used = @t . @counts [ @i ] as u32 ; if @used > @available { return @err ; } @available = 2 * ( @available - @used ) ; @offs [ @i ] = @next as u16 ; @next += @used ; }')
    q(test,'if ( @next > 1 && @available > 0 ) || ( @next == 1 && @t . @counts [ 1 ] != 1 ) { return @err ; }')
    q(emit,'for @i in 0 .. @n { let @k = @a [ @i ] ; if @k != 0 { let @slot = @offs [ @k as usize ] as usize ; @t . @table [ @slot ] = @i as u16 ; @offs [ @k as usize ] += 1 ; } }')
    q(finish,'if @next == 1 { @t . @counts [ 1 ] = 2 ; @t . @table [ 1 ] = ( @t . @max + 1 ) as u16 ; }')
    q(ret,'@ok')
    levels,cap=layout(res,c,r,p,q);same(levels,int(length))
    assertion(check,p['n']+'<='+str(cap))
    assertion(checked,p['a']+'['+p['i']+']<='+str(levels-1))
    for k in ('ok','err'):same(p[k],q[k]);status(res.src,r,p[k])
    # Arbitrary histogram is an overapproximation. During counting its
    # total mass is <= consumed inputs. During the scan each prefix sum is
    # <= that mass. At scatter the current nonzero symbol witnesses one
    # remaining occurrence in its bucket.
    n,i,key,used,avail,seen,offset,mass,prior,last=z.Ints('N i key used available emitted offset mass prefix last')
    dom=z.And(n>=0,n<=cap)
    loop=z.And(dom,i>=0,i<n,key>=0,key<levels)
    count=z.And(loop,mass>=0,mass<=i,used>=0,used<=mass)
    prefix=z.And(dom,prior>=0,used>=0,prior+used<=n,avail>=used,avail<=2**(levels-1))
    use=z.And(loop,key>0,prior>=0,used>=1,prior+used<=n,seen>=0,seen<used,offset==prior+seen)
    pos,old=z.Ints('observer untouched')
    goals={'domain':dom,'domain-zero':z.And(dom,n==0),'domain-full':z.And(use,n==cap,i==n-1),
        'domain-single':z.And(use,n==1),'domain-invalid':z.And(dom,used>avail,avail>0,used<=n),
        'counting':z.And(count,z.Or(mass+1>i+1,used+1>=2**16)),
        'prefix':z.And(prefix,z.Or(prior+used>=2**16,2*(avail-used)>=2**32,avail-used<0)),
        'memory-safety':z.And(use,z.Or(offset<0,offset>=cap,offset+1>=2**16,i>=2**16)),
        'last-code':z.And(dom,last>=0,last<n,last+1>=2**16),
        'query':z.And(use,z.Or(z.If(pos==offset,i,old)!=z.If(pos==prior+seen,i%65536,old),
            (offset+1)%65536!=prior+(seen+1)))}
    for depth in range(levels):
        goals['room-'+str(depth)]=z.And(used>=0,avail>=used,avail<=2**depth,2*(avail-used)>2**(depth+1))
    return result('Separate initialized destination table and immutable length slice. Any count 0..'+str(cap)+' within the slice and every input value allowed by the C assertion, including oversubscribed or incomplete inputs.',
        'Matching success/error and all count fields, maximum symbol, and every destination entry including untouched suffixes and partially updated state on errors.',
        'remaining indices in each pass',dimensions=[levels,cap],c=p.b,rust=q.b),goals
RULES.update(prefix_lookup=lookup,histogram_scatter=scatter)


def single(res,c,b,r,rb):
    p=Binder(c,'s result');q=Binder(r,'')
    same(types(c)[1:],['unsigned int *']);same(c['return_type'],'int')
    same(r['return_type'],'Option<u32>');same(types(r),[]);same(r['receiver']['type'],'&mut self')
    local,guard,project,advance,emit,ret=children(b)
    p(local,'unsigned int @bit ;')
    require(guard.type=='if_statement' and not at(guard,'alternative'),'unexpected refill')
    p(at(guard,'condition'),'( ! @s -> @bits -- )')
    test,decr,load,move,reset=children(at(guard,'consequence'))
    p(test,'if ( @s -> @avail < 2 ) { return 0 ; }')
    p(decr,'@s -> @avail -= 2 ;');p(move,'@s -> @src += 2 ;');p(reset,'@s -> @bits = 15 ;')
    p(project,'@bit = ( @s -> @tag & 0x8000 ) ? 1 : 0 ;')
    p(advance,'@s -> @tag <<= 1 ;');p(emit,'* @result = @bit ;');p(ret,'return 1 ;')
    first,out,shift,return_=children(rb);branch=un(first)
    same(branch.type,'if_expression')
    q(at(branch,'condition'),'self . @bits == 0')
    before,test2,decr2,load2,move2,reset2=children(at(branch,'consequence'))
    q(before,'self . @bits -= 1 ;')
    q(test2,'if self . @avail < 2 { return None ; }')
    q(decr2,'self . @avail -= 2 ;');q(move2,'self . @pos += 2 ;');q(reset2,'self . @bits = 15 ;')
    q(at(branch,'alternative'),'else { self . @bits -= 1 ; }')
    q(out,'let @bit = if ( self . @tag & 0x8000 ) != 0 { 1 } else { 0 } ;')
    q(shift,'self . @tag = self . @tag . wrapping_shl ( 1 ) ;');q(return_,'Some ( @bit )')
    def term(node,lhs):
        op=un(node);same(op.type,'assignment_expression');same(norm(at(op,'left')),lhs)
        return at(op,'right')
    cp=load_terms(term(load,p['s']+'->'+p['tag']),p['s']+'->'+p['src'],'c',32)
    q.b['src'],=set(re.findall(r'self\.(\w+)\[',norm(load2)))
    rp=load_terms(term(load2,'self.'+q['tag']),('self.'+q['src'],'self.'+q['pos']),'rust',32)
    same(sorted(cp),[(0,0),(1,8)]);same(sorted(rp),sorted(cp))
    ct=struct(res.src,types(c)[0][:-2])
    rt=record(res.src,r,r['qualified_name'].split('<')[0])
    for key,tc,tr in [('bits','int','i32'),('tag','unsignedint','u32'),('avail','unsignedlong','usize'),('src','constunsignedchar*',"&'a[u8]")]:
        same(p[key],q[key])
        require(tc+p[key]+';' in ct and q[key]+':'+tr+',' in rt,'tag and count representation')
    require(q['pos']!=q['avail'] and q['pos']+':usize,' in rt,'position')
    n,i,remaining,bits=z.Ints('length index left bit_count')
    pre=z.And(0<=i,i<=n,n<2**63,remaining>=0,remaining<=n-i,0<=bits,bits<=16)
    fresh=z.And(bits==0,remaining>=2)
    data=[z.BitVec('octet'+str(i),8) for i in range(2)]
    x=z.BitVec('bit_tag',32)
    a=z.If(fresh,unpack(cp,data,32),x);d=z.If(fresh,unpack(rp,data,32),x)
    success=z.Or(bits!=0,remaining>=2)
    cb=z.If(fresh,15,bits-1)
    return result('Any available prefix of an immutable byte slice, a valid paired cursor, 0..16 live bits and arbitrary unsigned tag. Exclusive reader and disjoint C output.',
       'One shared bit on success, or C failure with output unchanged and Rust None. Matching decremented bit count even on EOF. All other storage framed.',
       'straight-line',c=p.b,rust=q.b,load=cp),{
       'domain':pre,'domain-eof':z.And(pre,z.Not(success)),'domain-load':z.And(pre,fresh),
       'memory-safety':z.And(pre,z.Or(z.And(fresh,i+2>n),cb< -1,cb>16)),
       'transfer':z.And(pre,success,cb<0),
       'query':z.And(pre,success,z.Or(a<<1!=d<<1,(a&32768!=0)!=(z.Extract(15,15,d)==1)))}

def prefix_fold(res,c,b,r,rb):
    a=Binder(c,'s out');q=Binder(r,'')
    decl,init,fast,loop,write,ret=children(b)
    a(decl,'unsigned int @bit ;');a(init,'unsigned long @v = 1 ;')
    require(fast.type=='if_statement' and not at(fast,'alternative'),'conditional table')
    a(at(fast,'condition'),'( @s -> @bits >= 8 )')
    a(at(fast,'consequence'),'{ unsigned int @top = ( @s -> @tag >> 8 ) & 0x00FF ; int @step ; @v = @lut [ @top ] [ 0 ] ; @step = ( int ) @lut [ @top ] [ 1 ] ; if ( @step ) { @s -> @tag <<= @step ; @s -> @bits -= @step ; * @out = @v ; return 1 ; } @s -> @tag <<= 8 ; @s -> @bits -= 8 ; }')
    read='if ( ! @get ( @s , & @bit ) ) { return 0 ; } '
    a(loop,'do { '+read+'if ( @v & 0x80000000UL ) { return 0 ; } @v = ( @v << 1 ) + @bit ; '+read+'} while ( @bit ) ;')
    a(write,'* @out = @v ;');a(ret,'return 1 ;')
    q(rb,'{ let mut @v : u64 = 1 ; loop { let @bit = self . @get ( ) ? ; if ( @v & 0x8000_0000 ) != 0 { return None ; } @v = ( @v << 1 ) + ( @bit as u64 ) ; let @bit = self . @get ( ) ? ; if @bit == 0 { break ; } } Some ( @v as usize ) }')
    dep=res.call('single',a['get'],q['get'],r['qualified_name'].split('::')[0])
    for k in ('bits','tag'):same(a[k],dep['c'][k])
    body,=re.findall(r'static\s+const\s+unsigned\s+char\s+'+a['lut']+r'\s*\[256\]\[2\]\s*=\s*\{(.*?)\};',res.src.unit,re.S)
    pat=r'\{\s*(0|[1-9]\d*)\s*,\s*(0|[1-9]\d*)\s*\}'
    require(re.fullmatch('(?:'+pat+r'\s*,\s*)*'+pat+r'\s*,?',body.strip()),'literal lookup table')
    table=[tuple(map(int,p)) for p in re.findall(pat,body)]
    same(len(table),256)
    # Exhaust every entry of the actual finite prefix alphabet. Each pair
    # consumes a payload bit and a continuation bit. Shift zero denotes
    # the full block and continuation, not a completed value.
    for prefix,(actual,shift) in enumerate(table):
        value=1;done=0
        for n in range(0,8,2):
            value=2*value+((prefix>>(7-n))&1)
            if not (prefix>>(6-n))&1:
                done=n+2;break
        same((actual,shift),(value,done))
    x=z.BitVec('prefix_tag',32);slow=x
    goals={}
    for i in range(8):
        goals['prefix-'+str(i)]=z.Extract(15,15,slow)!=z.Extract(15-i,15-i,x)
        slow=slow<<1
    v,bit,bits,shift=z.Ints('accumulator bit bits shift')
    pre=z.And(1<=v,v<2**32,0<=bit,bit<=1)
    grow=z.And(pre,v<2**31);step=v*2+bit
    goals.update({'domain':pre,'domain-lut':z.And(bits>=8,bits<=16),'domain-overflow':z.And(pre,v>=2**31),
         'memory-safety':z.Or(z.And(grow,step>=2**32),z.And(bits>=8,bits<=16,shift>=2,shift<=8,bits-shift<0)),
         'progress':z.And(grow,z.Or(step<=v,2**32-step>=2**32-v)),
         'query':z.Or(slow!=x<<8,z.And(grow,step%2**64!=step))})
    return result(dep['inputs']+' Aligned writable unsigned long output. Immutable prefix lookup table as initialized.',
       'Same finite bit consumption, EOF, overflow result, tag and reader positions. Failure leaves the previous C output unchanged. Rust Some corresponds to C success and contains the emitted value.',
       '2^32 minus the positive accumulator, strictly decreasing on continuation',
       table_entries=len(table),prefix_digest=hashlib.sha256(body.encode()).hexdigest(),c=a.b,rust=q.b),goals
RULES.update(single=single,prefix_fold=prefix_fold)

