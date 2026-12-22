"""Translation validation of fixed-width word-array updates.
Normalize carry/borrow idioms and source aliasing explicitly. Natural
numbers denote little-endian arrays modulo the declared bit width.
The proof concerns implementation agreement, not algorithm correctness.
"""
import re
import z3 as z
from .family_proof import children,norm,require
from .ordered_proof import Binder,struct
from .stream_proof import same,condensed,result
from .token_fold import types,params,capture

class Words:
    def __init__(self,src):
        self.src=src;self.done=set();self.goals={}
        f=src.c;r=src.r
        self.ct,=capture(r'struct (\w+) \*',types(f)[0])
        self.rt,=capture(r'&(\w+)',types(r)[0])
        same(types(r)[-1],'&mut '+self.rt)
        self.field,self.extent=capture(r'uint32_t(\w+)\[([1-9]\d*|\([1-9]\d*/[1-9]\d*\))\];',struct(src,'struct '+self.ct))
        pieces=[int(x) for x in self.extent.strip('()').split('/')]
        require(all(0<x<2**31 for x in pieces),'dimension expression')
        self.size=pieces[0]//pieces[1] if len(pieces)>1 else pieces[0]
        require(2<=self.size<=4096,'word count outside checked index range')
        self.lib=condensed((src.roots['rust']/'src/lib.rs').read_text())
        self.length,=re.findall(r'struct'+self.rt+r'\{(?:pub)?'+self.field+r':\[u32;(\w+)\],?\}',self.lib)
        require('const'+self.length+':usize='+str(self.size)+';' in self.lib,'layout mismatch')
        self.pointers='struct '+self.ct+' *'
        self.C={};self.R={}
    def match(self,lang,f,block,roles,pat,*,nonnegative=()):
        """Unify complete effect traces. Function variables are shared by all
        calls; a later rebinding of a primitive must fail closed."""
        roles_=roles.split()
        binder=Binder(f,roles)
        bound=self.C if lang=='c' else self.R
        binder.b.update(bound)
        binder.b.update(T=self.ct if lang=='c' else self.rt,field=self.field)
        pat=pat.replace('$N',self.extent if lang=='c' else self.length)
        if lang=='c':
            steps=children(block)
            for x in steps:
                if not norm(x).startswith('(__builtin_expect'):break
                cond,=capture(r'\(__builtin_expect\(!\((\w+(?:>=0)?)&&"[^"]*"\),0\)\?__assert_rtn\(__func__,"[^"]+",[0-9]+,"(?:\\.|[^"\\])*"\):\(void\)0\);',norm(x))
                legal=[v for v,t in zip(params(f),types(f)) if t==self.pointers]
                legal.extend(binder[key]+'>=0' for key in nonnegative)
                require(cond in legal,'nontrivial guard')
                pat=pat.strip()
            ops=[v for v in steps if not norm(v).startswith('(__builtin_expect')]
            require(ops==steps[len(steps)-len(ops):],'non-entry assertion')
            # Parse the suffix again as a block with token boundaries intact.
            from .family_proof import parser,at
            raw=b'void wrapper(void){'+b'\n'.join(v.text for v in ops)+b'}'
            parsed=parser('c').parse(raw).root_node
            block=at(parsed.named_children[0],'body')
        binder(block,'{ '+pat+' }')
        for k,v in binder.b.items():
            if k.startswith('fn_'):same(bound.setdefault(k,v),v)
        return binder.b
    def cp(self,name,roles,pattern,return_type='void',last=None,**kw):
        f,b=self.src.get('c',name)
        same(f['return_type'],return_type)
        sig=[self.pointers]*len(roles.split())
        if last:sig[-1]=last
        same(types(f),sig)
        return self.match('c',f,b,roles,pattern,**kw)
    def rp(self,name,roles,pattern,ret='()',mode=None):
        f,b=self.src.get('rust',name)
        same(f['return_type'],ret)
        if mode:
            sig={'r':'&'+self.rt,'w':'&mut '+self.rt,'i':'usize'}
            same(types(f),[sig[k] for k in mode])
        require(f['file']==self.src.r['file'] or not roles,'unresolved word operation')
        return self.match('rust',f,b,roles,pattern)
    def init(self):
        if 'init' in self.done:return
        self.cp(self.C['fn_zero'],'a','int @i ; for ( @i = 0 ; @i < $N ; ++ @i ) { @a -> @field [ @i ] = 0 ; }')
        self.rp(self.R['fn_zero'],'','Self { @field : [ 0 ; $N ] }','Self')
        self.done.add('init')
    def plus(self):
        if 'plus' in self.done:return
        self.cp(self.C['fn_add'],'a b dst',
          'uint64_t @x ; int @carry = 0 ; int @i ; for ( @i = 0 ; @i < $N ; ++ @i ) { '
          '@x = ( uint64_t ) @a -> @field [ @i ] + @b -> @field [ @i ] + @carry ; '
          '@carry = ( @x > ( ( uint64_t ) 0xFFFFFFFF ) ) ; @dst -> @field [ @i ] = ( @x & ( ( uint64_t ) 0xFFFFFFFF ) ) ; }')
        self.done.add('plus')
    def product(self,cn,rn):
        if 'product' in self.done:return
        self.cp(cn,'a b dst','struct @T @row ; struct @T @tmp ; int @i , @j ; @fn_zero ( @dst ) ; '
          'for ( @i = 0 ; @i < $N ; ++ @i ) { @fn_zero ( & @row ) ; '
          'for ( @j = 0 ; @j < $N ; ++ @j ) { if ( @i + @j < $N ) { '
          '@fn_zero ( & @tmp ) ; uint64_t @x = ( ( uint64_t ) @a -> @field [ @i ] * ( uint64_t ) @b -> @field [ @j ] ) ; '
          '@fn_wide ( & @tmp , @x ) ; @fn_shift ( & @tmp , @i + @j ) ; @fn_add ( & @tmp , & @row , & @row ) ; } } '
          '@fn_add ( @dst , & @row , @dst ) ; }')
        self.rp(rn,'a b dst','* @dst = @T :: @fn_zero ( ) ; for @i in 0 .. $N { let mut @carry = 0u64 ; '
          'for @j in 0 .. $N { let @k = @i + @j ; if @k >= $N { break ; } '
          'let @prod = ( @a . @field [ @i ] as u64 ) * ( @b . @field [ @j ] as u64 ) ; '
          'let @sum = @dst . @field [ @k ] as u64 + @prod + @carry ; @dst . @field [ @k ] = @sum as u32 ; '
          '@carry = @sum >> 32 ; } }',mode='rrw')
        self.init();self.plus()
        self.cp(self.C['fn_wide'],'dst n','@fn_zero ( @dst ) ; @dst -> @field [ 0 ] = @n ; '
          'uint64_t @w = 32 ; uint64_t @high = @n >> @w ; @dst -> @field [ 1 ] = @high ;',last='uint64_t')
        self.cp(self.C['fn_shift'],'x n','int @i ; for ( @i = ( $N - 1 ) ; @i >= @n ; -- @i ) { '
          '@x -> @field [ @i ] = @x -> @field [ @i - @n ] ; } for ( ; @i >= 0 ; -- @i ) { @x -> @field [ @i ] = 0 ; }',
          last='int',nonnegative=['n'])
        # Invariant for a partial row at place K = B^(i+j):
        # C_value == Rust_value + K*pending_carry modulo B^N.
        # C adds a shifted product. Rust replaces the old digit at K and
        # defers high bits to K*B. At K=B^N all pending carry vanishes.
        B=2**32;N=self.size
        x,y,a,h,mul,lo,hi,K=z.Ints('x y old_digit carry product low high place')
        i,j,t=z.Ints('row col shift_cursor')
        dom=z.And(0<=x,x<B,0<=y,y<B)
        valid=z.And(a>=0,a<B,h>=0,h<B,0<=mul,mul<=(B-1)**2)
        step=z.And(valid,lo>=0,lo<B,a+h+mul==lo+B*hi)
        idx=z.And(0<=i,i<N,0<=j,j<N,i+j<N)
        total=x+y+h
        C=z.Int('old_c');R=z.Int('old_r')
        self.goals.update({'domain':dom,'domain-boundary':z.And(dom,x==B-1,y==B-1),
          'domain-carry':z.And(step,hi>0,K==1),'domain-last':z.And(idx,i+j==N-1),
          'product-bound':z.And(dom,z.Or(x*y<0,x*y>(B-1)**2)),
          'addition':z.And(dom,h>=0,h<=1,z.Or(total>=2**64,total%B+B*z.If(total>=B,1,0)!=total)),
          'irregular-shift':z.And(idx,i+j<=t,t<N,z.Or(t-i-j<0,t-i-j>t,t-i-j>=N)),
          'memory-safety':z.Or(z.And(valid,a+mul+h>=B*B),z.And(idx,z.Or(i+j>=N,i+1>=2**31,j+1>=2**31))),
          'carry':z.And(step,z.Or(hi<0,hi>=B)),
          'conservation':z.And(step,C==R+K*h,C+K*mul!=R+K*(lo-a)+K*B*hi),
          'query':z.And(K==B**N,C==R+K*h,C%(B**N)!=R%(B**N))})
        self.done.add('product')


    def basic(self):
        self.product(self.C['fn_mul'],self.R['fn_mul'])
        self.cp(self.C['fn_copy'],'d a','int @i ; for ( @i = 0 ; @i < $N ; ++ @i ) { @d -> @field [ @i ] = @a -> @field [ @i ] ; }')
        require(re.search(r'#\[derive\([^)]*\bClone\b[^)]*\)\]pubstruct'+self.rt+r'\{',self.lib),'missing derived plain copy')
        self.cp(self.C['fn_dec'],'n','uint32_t @prev ; uint32_t @res ; int @i ; for ( @i = 0 ; @i < $N ; ++ @i ) { '
          '@prev = @n -> @field [ @i ] ; @res = @prev - 1 ; @n -> @field [ @i ] = @res ; if ( ! ( @res > @prev ) ) { break ; } }')
        self.cp(self.C['fn_inc'],'n','uint32_t @res ; uint64_t @prev ; int @i ; for ( @i = 0 ; @i < $N ; ++ @i ) { '
          '@prev = @n -> @field [ @i ] ; @res = @prev + 1 ; @n -> @field [ @i ] = @res ; if ( @res > @prev ) { break ; } }')
        for action,k in [('sub','fn_dec'),('add','fn_inc')]:
            if k not in self.R:continue
            self.rp(self.R[k],'n','for @i in 0 .. $N { let ( @res , @flag ) = @n . @field [ @i ] . overflowing_'+action+
               ' ( 1 ) ; @n . @field [ @i ] = @res ; if ! @flag { break ; } }',mode='w')
        cp=self.cp(self.C['fn_cmp'],'a b','int @i = $N ; do { @i -= 1 ; if ( @a -> @field [ @i ] > @b -> @field [ @i ] ) { return @gt ; } '
          'else if ( @a -> @field [ @i ] < @b -> @field [ @i ] ) { return @lt ; } } while ( @i != 0 ) ; return @eq ;',return_type='int')
        rp=self.rp(self.R['fn_cmp'],'a b','for @i in ( 0 .. $N ) . rev ( ) { if @a . @field [ @i ] > @b . @field [ @i ] { return @gt ; } '
          'if @a . @field [ @i ] < @b . @field [ @i ] { return @lt ; } } @eq','i32','rr')
        for k,v in [('eq',0),('lt',-1),('gt',1)]:
            if k=='eq' and hasattr(self,'eq'):same(self.eq,(cp[k],rp[k]))
            require(re.search(r'\b'+cp[k]+r'\s*=\s*'+str(v)+r'\s*[,}]',self.src.unit) and
                'const'+rp[k]+':i32='+str(v)+';' in self.lib,'compare discriminant')
        # High differing word dominates all less significant words. Carry
        # and borrow pass across a run of maximal and zero digits respectively.
        B=2**32;x,y,p,l,r=z.Ints('digit other_digit scale suffix other_suffix')
        valid=z.And(x>=0,x<B)
        plus=(x+1)%B;minus=(x-1)%B
        self.goals.update({'cmp':z.And(valid,y>=0,y<B,x>y,p>=1,l>=0,l<p,r>=0,r<p,p*x+l<=p*y+r),
            'borrow':z.And(valid,z.Or((minus>x)!=(x==0),minus-B*z.If(x==0,1,0)!=x-1)),
            'increment':z.And(valid,z.Or((plus>x)!=(x<B-1),plus+B*z.If(x==B-1,1,0)!=x+1))})
    def repeat(self,cn,rn):
        cp=self.cp(cn,'a b dst','struct @T @tmp ; @fn_zero ( @dst ) ; if ( @fn_cmp ( @b , @dst ) == @eq ) { @fn_inc ( @dst ) ; } else { '
          'struct @T @count ; @fn_copy ( & @count , @b ) ; @fn_copy ( & @tmp , @a ) ; @fn_dec ( & @count ) ; '
          'while ( ! @fn_empty ( & @count ) ) { @fn_mul ( & @tmp , @a , @dst ) ; @fn_dec ( & @count ) ; @fn_copy ( & @tmp , @dst ) ; } '
          '@fn_copy ( @dst , & @tmp ) ; }')
        rp=self.rp(rn,'a b dst','let @z = @T :: @fn_zero ( ) ; if @fn_cmp ( @b , & @z ) == @eq { let mut @one = @T :: @fn_zero ( ) ; '
          '@one . @field [ 0 ] = 1 ; * @dst = @one ; return ; } let mut @count = @b . clone ( ) ; let mut @tmp = @a . clone ( ) ; '
          '@fn_dec ( & mut @count ) ; while ! @fn_empty ( & @count ) { let mut @v = @T :: @fn_zero ( ) ; '
          '@fn_mul ( & @tmp , @a , & mut @v ) ; @fn_dec ( & mut @count ) ; @tmp = @v ; } * @dst = @tmp ;',mode='rrw')
        self.eq=cp['eq'],rp['eq']
        self.cp(self.C['fn_empty'],'n','int @i ; for ( @i = 0 ; @i < $N ; ++ @i ) { if ( @n -> @field [ @i ] ) { return 0 ; } } return 1 ;',return_type='int')
        self.rp(self.R['fn_empty'],'n','for @i in 0 .. $N { if @n . @field [ @i ] != 0 { return false ; } } true','bool','r')
        self.basic()
        count=z.Int('repeat_count')
        self.goals['decreasing-counter']=z.And(count>0,z.Or(count-1>=count,count-1<0))
        self.goals['domain-repeat']=z.And(count>1,count<2**(32*self.size))
    def bisection(self,cn,rn):
        self.cp(cn,'a out','struct @T @lo , @hi , @mid , @tmp ; @fn_zero ( & @lo ) ; @fn_copy ( & @hi , @a ) ; '
          '@fn_half ( & @hi , & @mid , 1 ) ; @fn_inc ( & @mid ) ; while ( @fn_cmp ( & @hi , & @lo ) > 0 ) { '
          '@fn_mul ( & @mid , & @mid , & @tmp ) ; if ( @fn_cmp ( & @tmp , @a ) > 0 ) { @fn_copy ( & @hi , & @mid ) ; @fn_dec ( & @hi ) ; } '
          'else { @fn_copy ( & @lo , & @mid ) ; } @fn_sub ( & @hi , & @lo , & @mid ) ; @fn_shift1 ( & @mid ) ; '
          '@fn_add ( & @lo , & @mid , & @mid ) ; @fn_inc ( & @mid ) ; } @fn_copy ( @out , & @lo ) ;')
        self.rp(rn,'a out','let mut @lo = @T :: @fn_zero ( ) ; let mut @hi = @a . clone ( ) ; let mut @mid = @T :: @fn_zero ( ) ; '
          '@fn_half ( & @hi , & mut @mid , 1 ) ; @fn_inc ( & mut @mid ) ; while @fn_cmp ( & @hi , & @lo ) > 0 { '
          'let mut @tmp = @T :: @fn_zero ( ) ; @fn_mul ( & @mid , & @mid , & mut @tmp ) ; if @fn_cmp ( & @tmp , @a ) > 0 { '
          '@hi = @mid . clone ( ) ; @fn_dec ( & mut @hi ) ; } else { @lo = @mid . clone ( ) ; } let mut @d = @T :: @fn_zero ( ) ; '
          '@fn_sub ( & @hi , & @lo , & mut @d ) ; @fn_shift1 ( & mut @d ) ; let mut @sum = @T :: @fn_zero ( ) ; '
          '@fn_add ( & @lo , & @d , & mut @sum ) ; @mid = @sum ; @fn_inc ( & mut @mid ) ; } * @out = @lo ;',mode='rw')
        self.basic()
        self.rp(self.R['fn_add'],'a b dst','let mut @carry = 0u64 ; for @i in 0 .. $N { let @sum = @a . @field [ @i ] as u64 + @b . @field [ @i ] as u64 + @carry ; '
          '@dst . @field [ @i ] = @sum as u32 ; @carry = @sum >> 32 ; }',mode='rrw')
        self.cp(self.C['fn_sub'],'a b dst','uint64_t @res ; uint64_t @x ; uint64_t @y ; int @borrow = 0 ; int @i ; for ( @i = 0 ; @i < $N ; ++ @i ) { '
          '@x = ( uint64_t ) @a -> @field [ @i ] + ( ( ( uint64_t ) 0xFFFFFFFF ) + 1 ) ; @y = ( uint64_t ) @b -> @field [ @i ] + @borrow ; ; '
          '@res = ( @x - @y ) ; @dst -> @field [ @i ] = ( uint32_t ) ( @res & ( ( uint64_t ) 0xFFFFFFFF ) ) ; @borrow = ( @res <= ( ( uint64_t ) 0xFFFFFFFF ) ) ; }')
        self.rp(self.R['fn_sub'],'a b dst','let mut @borrow = 0u64 ; for @i in 0 .. $N { let @x = @a . @field [ @i ] as u64 ; '
          'let @y = @b . @field [ @i ] as u64 + @borrow ; let @res = @x . wrapping_sub ( @y ) ; @dst . @field [ @i ] = @res as u32 ; '
          '@borrow = if @x < @y { 1 } else { 0 } ; }',mode='rrw')
        self.cp(self.C['fn_shift1'],'a','int @i ; for ( @i = 0 ; @i < ( $N - 1 ) ; ++ @i ) { @a -> @field [ @i ] = ( @a -> @field [ @i ] >> 1 ) | '
          '( @a -> @field [ @i + 1 ] << ( ( 8 * 4 ) - 1 ) ) ; } @a -> @field [ $N - 1 ] >>= 1 ;')
        self.rp(self.R['fn_shift1'],'a','let mut @carry = 0u32 ; for @i in ( 0 .. $N ) . rev ( ) { let @next = @a . @field [ @i ] & 1 ; '
          '@a . @field [ @i ] = ( @a . @field [ @i ] >> 1 ) | ( @carry << 31 ) ; @carry = @next ; }',mode='w')
        # Both full-word shifts below are unreachable: every call passes one bit.
        self.cp(self.C['fn_half'],'a dst n','@fn_copy ( @dst , @a ) ; const int @width = ( 4 * 8 ) ; int @pages = @n / @width ; '
          'if ( @pages != 0 ) { @unused ( @dst , @pages ) ; @n -= ( @pages * @width ) ; } if ( @n != 0 ) { int @i ; '
          'for ( @i = 0 ; @i < ( $N - 1 ) ; ++ @i ) { @dst -> @field [ @i ] = ( @dst -> @field [ @i ] >> @n ) | '
          '( @dst -> @field [ @i + 1 ] << ( ( 8 * 4 ) - @n ) ) ; } @dst -> @field [ @i ] >>= @n ; }',last='int',nonnegative=['n'])
        self.rp(self.R['fn_half'],'a dst n','@dst . @field = @a . @field ; if @n >= $N * 32 { @dst . @field = [ 0 ; $N ] ; return ; } '
          'let @pages = @n / 32 ; let @bits = @n % 32 ; if @pages != 0 { @unused ( @dst , @pages ) ; } if @bits != 0 { '
          'let @mask = ( 1u32 << @bits ) - 1 ; let mut @carry = 0u32 ; for @i in ( 0 .. $N ) . rev ( ) { '
          'let @next = @dst . @field [ @i ] & @mask ; @dst . @field [ @i ] = ( @dst . @field [ @i ] >> @bits ) | ( @carry << ( 32 - @bits ) ) ; @carry = @next ; } }',mode='rwi')
        B=2**32
        a,b,borrow=z.Ints('digit_left digit_right incoming')
        p=z.And(0<=a,a<B,0<=b,b<B,0<=borrow,borrow<=1)
        diff=a-b-borrow
        lo,hi=z.Ints('lower upper');step=z.And(lo>=0,lo<hi,hi<B**self.size)
        mid=lo+(hi-lo)/2+1
        x,y=z.BitVecs('low_word high_word',32)
        self.goals.update({'domain-step':step,
          'subtraction':z.And(p,z.Or(diff+B<0,diff+B>=2**64,(diff+B)%B!=(diff%(B*B))%B,(diff+B<B)!=(a<b+borrow))),
          'shift':(z.LShR(x,1)|(y<<31))!=z.Extract(31,0,z.LShR(z.Concat(y,x),1)),
          'descent':z.And(step,z.Or(mid<=lo,mid>hi,mid-1-lo>=hi-lo,hi-mid>=hi-lo))})
def derive(ctx,m):
    w=Words(ctx)
    form=m['form']
    {'word_product':w.product,'word_repeat':w.repeat,'word_bisection':w.bisection}[form](ctx.c['name'],ctx.r['name'])
    return result('All values of each initialized little-endian array of '+str(w.size)+' u32 words. Disjoint exclusive output. Immutable inputs may coincide. Representation and standard plain-value copy semantics as checked.',
        'Identical complete output including modular wraparound, termination and unchanged inputs and frame. No mathematical claim about the intended numeric operation.',
        'remaining indices, positive repeat count or decreasing interval width',c=w.C,rust=w.R,word_count=w.size,
        model='little-endian array arithmetic with explicit carry and alias transfer'),w.goals

