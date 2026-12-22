"""Relational induction for fixed-radix packed byte streams.

A masked tail read and unrolled stores must refine the same symbolic lane.
The source grammar binds parameters and local roles bijectively and infers
the byte alphabet. Bounds are expressed in byte and output indices separately.
"""
import re
import z3 as z
from .family_proof import children,require,norm,at
from .stream_proof import same,result,local_function
from .ordered_proof import tokens
from .token_fold import params,types

class Roles:
    def __init__(self,f,roles):
        self.map=dict(zip(roles.split(),params(f),strict=True))
    def __call__(self,n,template):
        actual=list(tokens(n))
        expected=template.split()
        require(len(expected)==len(actual),'unsupported lane statement '+norm(n)[:70])
        for a,b in zip(actual,expected):
            if b.startswith('@'):
                require(a.isidentifier(),'lane identifier')
                if b not in self.map:
                    require(a not in self.map.values(),'alias between roles')
                    self.map[b]=a
                b=self.map[b]
            same(a,b)
    def guard(self,n,expression):
        # The return block is unreachable under the bounds goal. Keep the
        # condition exact, and disallow effectful expressions in that guard.
        require(n.type=='expression_statement' and len(children(n))==1,'guard')
        v=children(n)[0]
        require(v.type=='if_expression' and not at(v,'alternative'),'unexpected guard continuation')
        self(at(v,'condition'),expression)
        require(norm(at(v,'consequence')).startswith('{returnErr('),'error arm')

def table(node):
    m=re.fullmatch(r'char(\w+)\[4\]="([A-Za-z0-9]{4})";',norm(node))
    require(m,'not a four symbol alphabet')
    return m[2]

def scalar(src,cn,rn,alphabet):
    c,b=src.get('c',cn);r,rb=local_function(src,rn)
    same((types(c),c['return_type'],types(r),r['return_type']),(['uint8_t','int'],'char',['u8','u8'],'Result<char>'))
    p=Roles(c,'@x @j');q=Roles(r,'@x @j')
    p(b,'{ int @rev = 3 - @j ; uint8_t @mask = 3 << ( 2 * @rev ) ; int @index = ( @mask & @x ) >> ( 2 * @rev ) ; char @tab [ 4 ] = " '+alphabet+' " ; return @tab [ @index ] ; }')
    err,rev,mask,idx,tab,ret=children(rb)
    q.guard(err,'@j > 3')
    q(rev,'let @rev = 3 - @j ;')
    q(mask,'let @mask = 3u8 << ( 2 * @rev ) ;')
    q(idx,'let @index = ( ( @mask & @x ) >> ( 2 * @rev ) ) as usize ;')
    q(tab,'let @tab = [ '+" , ".join(repr(x) for x in alphabet)+' ] ;')
    q(ret,'Ok ( @tab [ @index ] )')
    byte=z.BitVec('lane_byte',8)
    width=z.BitVec('shift',8)
    w=z.ZeroExt(24,width)
    ci=z.LShR((z.BitVecVal(3,32)<<w)&z.ZeroExt(24,byte),w)
    ri=z.LShR((z.BitVecVal(3,8)<<width)&byte,width)
    return z.And(z.Or(*[width==i*2 for i in range(4)]),
                 z.Or(ci!=z.ZeroExt(24,ri),z.UGT(ci,3),ri!=(z.LShR(byte,width)&3)))

def derive(src,m):
    c,b=src.target('c');r,rb=src.target('rust')
    p=Roles(c,'@out @input @n @off');q=Roles(r,'@out @input @n @off')
    setup,lut,first,start,rem,middle,get,suffix=children(b)
    alphabet=table(lut)
    p(setup,'uint32_t @pos = 0 , @left = 0 , @i = 0 ;')
    p(lut,'char @lut [ 4 ] = " '+alphabet+' " ;')
    p(first,'uint8_t @byte = @input [ 0 ] ;')
    p(start,'if ( @off != 0 ) { while ( @off < 4 && @pos < @n ) { @out [ @pos ++ ] = @fn ( @byte , @off ++ ) ; } if ( @pos >= @n ) return ; @byte = @input [ ++ @i ] ; }')
    p(rem,'@left = ( @n - @pos ) % 4 ;')
    p(get,'if ( @left > 0 ) @byte = @input [ @i ] ;')
    p(suffix,'for ( @off = 0 ; @off < @left ; @off ++ ) { @out [ @pos ++ ] = @fn ( @byte , @off ) ; }')
    err,short,pos,idx,first,start,rem,stop,loop,tail,ok=children(rb)
    q.guard(err,'@off > 3');q.guard(short,'@out . len ( ) < @n')
    q(pos,'let mut @pos = 0 ;');q(idx,'let mut @i = 0 ;')
    q(first,'let mut @byte = if ! @input . is_empty ( ) { @input [ 0 ] } else { 0 } ;')
    q(start,'if @off != 0 && @n > 0 { let mut @local = @off ; while @local < 4 && @pos < @n { let @ch = @fn ( @byte , @local ) ? ; @out [ @pos ] = @ch as u8 ; @pos += 1 ; @local += 1 ; } if @pos >= @n { return Ok ( ( ) ) ; } @i += 1 ; }')
    q(rem,'let @left = ( @n - @pos ) % 4 ;')
    q(stop,'let @end = @n - @left ;')
    q(ok,'Ok ( ( ) )')
    def guarded_block(stmt,kind,cond):
        node=children(stmt)[0]
        same(node.type,kind)
        require(not at(node,'alternative'),'unexpected else')
        q(at(node,'condition'),cond)
        guard,*rest=children(at(node,'body') or at(node,'consequence'))
        q.guard(guard,'@i >= @input . len ( )')
        return rest
    load,inc,*stores=guarded_block(loop,'while_expression','@pos < @end')
    q(load,'@byte = @input [ @i ] ;');q(inc,'@i += 1 ;')
    load,step=guarded_block(tail,'if_expression','@left > 0')
    q(load,'@byte = @input [ @i ] ;')
    q(step,'for @local in 0 .. @left { let @ch = @fn ( @byte , @local as u8 ) ? ; @out [ @pos ] = @ch as u8 ; @pos += 1 ; }')
    symbols=' , '.join('b'+repr(char) for char in alphabet)
    ops=[]
    for j in reversed(range(4)):
        ix='@pos'+(' + '+str(j) if j else '')
        ops.append('@out [ '+ix+' ] = @lut [ @byte & 3 ] ; @byte >>= 2 ;')
        q(stores.pop(0),'@out [ '+ix+' ] = [ '+symbols+' ] [ ( @byte & 3 ) as usize ] ;')
        if j:q(stores.pop(0),'@byte >>= 2 ;')
    p(middle,'while ( @pos < @n - @left ) { @byte = @input [ @i ++ ] ; '+' '.join(ops)+' @pos += 4 ; }')
    same(len(stores),1);q(stores[0],'@pos += 4 ;')
    diff=scalar(src,p.map['@fn'],q.map['@fn'],alphabet)
    n,o,L,D,i,j,k=z.Ints('count initial byte_len capacity byte_idx lane written')
    domain=z.And(n>=0,n<2**32,o>=0,o<4,D>=n,D<2**63,L>=1,L<2**63,4*L>=n+o)
    first=z.If(o==0,0,z.If(4-o<n,4-o,n))
    end=n-(n-first)%4
    aligned=z.And(domain,first<=k,k<=end,k+o==4*i)
    active=z.And(aligned,k<end)
    tail=z.And(aligned,k==end,j>=0,j<n-end)
    prefix=z.And(domain,o!=0,k>=0,k<first)
    g={'domain':domain,'domain-full':active,'domain-tail':tail,'domain-head':prefix,
       'query':diff,
       'head':z.And(prefix,z.Or(k+o>=4,k>=D,k>=n,k+1>first)),
       'join':z.And(domain,z.Or(first>n,first<0,end<first,end>n,
                z.And(first<n,z.Or((first+o)%4!=0,(first+o)/4>=L)))),
       'memory-safety':z.And(active,z.Or(i<0,i>=L,i+1>=2**32,k+4>end,k+4>D,k+4>=2**32)),
       'step':z.And(active,z.Or(4*(i+1)!=k+4+o,n-k-4>=n-k,(n-k)%4!=(n-first)%4)),
       'block-lane':z.And(active,0<=j,j<4,z.Or((k+j+o)/4!=i,(k+j+o)%4!=j,k+j>=n)),
       'suffix':z.And(tail,z.Or(i>=L,i<0,j>2,k+j>=D,(k+j+o)/4!=i,(k+j+o)%4!=j)),
       'exit':z.And(domain,z.Or(n-end>=4,end+n-end!=n))}
    return result('All uint32 counts and offsets 0..3, disjoint output of at least count bytes and input of at least max(1, ceil((count+offset)/4)) readable bytes. C loads byte zero even for count zero.',
        'Exactly count output bytes in MSB-first order, untouched suffix, input and frame, normal Rust success.',
        'strictly decreasing remaining output at each live loop step',alphabet=alphabet,model='packed symbol stream'),g
