import json
from pathlib import Path
import tempfile
import unittest
import test_crate_contracts as fixtures
from automatch.extract import extract_pair
from automatch.memory import proposals,plan
from automatch.verify import verify_pair

class MemoryVerificationTests(unittest.TestCase):
    setUp=fixtures.CargoContextTests.setUp
    def sources(self,c,r):
        (self.c/'original.c').write_text('#include <stdint.h>\n#include <stddef.h>\n#include <string.h>\n'+c)
        (self.r/'src/operations.rs').write_text(r)
        cs,rs=extract_pair(self.c,self.r)
        self.cf=next(f.to_dict() for f in cs if f.name=='calculate');self.rf=next(f.to_dict() for f in rs if f.name=='compute')
    def check(self,bound=2):
        maps=proposals(self.cf,self.rf,bound,6)
        self.assertTrue(maps,(self.cf,self.rf))
        return verify_pair(self.cf,self.rf,maps[0],self.c,self.r,self.root/'run',timeout_s=120)
    def test_mutable_slice_void_final_state(self):
        self.sources('void calculate(uint8_t *p,size_t n,uint8_t k){for(size_t i=0;i<n;i++)p[i]^=k;}',
                     'fn compute(x:&mut [u8], key:u8){for b in x {*b ^= key;}}')
        r=self.check();self.assertEqual(r['status'],'PROVED_SCOPED',r);self.assertTrue(r['native_validation']['final_memory_compared'])
    def test_memory_difference_even_with_equal_return(self):
        self.sources('uint32_t calculate(uint32_t *p){*p=7;return 0;}',
                     'fn compute(x:&mut u32)->u32 {*x=8;0}')
        r=self.check();self.assertEqual(r['status'],'DIFFERENT',r);self.assertEqual(r['counterexample']['difference_kind'],'memory')
        self.assertEqual(r['counterexample']['c_observation']['return_bits'],r['counterexample']['rust_observation']['return_bits'])
    def test_two_disjoint_regions_copy(self):
        self.sources('void calculate(uint16_t *dst,const uint16_t *src,size_t n){memcpy(dst,src,n*sizeof(uint16_t));}',
                     'fn compute(to:&mut [u16], from:&[u16]){to.copy_from_slice(from);}')
        r=self.check();self.assertEqual(r['status'],'PROVED_SCOPED',r)
    def test_scalar_reference_increment(self):
        self.sources('void calculate(uint32_t *p,uint32_t n){*p+=n;}',
                     'fn compute(x:&mut u32, amount:u32){*x=x.wrapping_add(amount);}')
        r=self.check();self.assertEqual(r['status'],'PROVED_SCOPED',r)
    def test_signed_typed_reduction(self):
        self.sources('int32_t calculate(const int16_t *p,size_t n){int32_t s=0;for(size_t i=0;i<n;i++)s+=p[i];return s;}',
                     'fn compute(x:&[i16])->i32 {x.iter().map(|&v|v as i32).sum()}')
        r=self.check();self.assertEqual(r['status'],'PROVED_SCOPED',r)
    def test_unsafe_rust_raw_pointer(self):
        self.sources('void calculate(uint64_t *p){*p^=123;}',
                     'unsafe fn compute(x:*mut u64){*x ^=123;}')
        r=self.check();self.assertEqual(r['status'],'PROVED_SCOPED',r)
    def test_readonly_store_cannot_be_hidden(self):
        self.sources('void calculate(uint32_t *p){*p=7;}', 'fn compute(x:&u32){}')
        r=self.check();self.assertEqual(r['status'],'UNKNOWN',r)
    def test_out_of_bounds_identical_implementations_unknown(self):
        self.sources('void calculate(uint32_t *p){p[1]=7;}', 'unsafe fn compute(x:*mut u32){*x.add(1)=7;}')
        r=self.check();self.assertEqual(r['status'],'UNKNOWN',r)
    def test_relation_validation_rejects_alias_or_mismatched_elements(self):
        self.sources('void calculate(uint32_t *p){*p=7;}', 'fn compute(x:&mut u32){*x=7;}')
        rel=proposals(self.cf,self.rf,2)[0];rel['aliasing']='may_alias'
        with self.assertRaises(ValueError):plan(self.cf,self.rf,rel,True)
        rel.pop('aliasing');rel['buffers'][0]['element']='u16'
        with self.assertRaises(ValueError):plan(self.cf,self.rf,rel,True)
    def test_conditional_memory_update(self):
        self.sources('void calculate(uint32_t *p,uint8_t n){if(n)*p=9;}', 'fn compute(x:&mut u32,k:u8){if k!=0 {*x=9;}}')
        r=self.check();self.assertEqual(r['status'],'PROVED_SCOPED',r)
    def test_memset(self):
        self.sources('void calculate(uint8_t *p,size_t n,uint8_t v){memset(p,v,n);}', 'fn compute(x:&mut [u8],v:u8){x.fill(v);}')
        r=self.check();self.assertEqual(r['status'],'PROVED_SCOPED',r)
    def test_independent_lengths_cartesian_product(self):
        self.sources('uint32_t calculate(const uint8_t *a,size_t n,const uint8_t *b,size_t m){return (n?a[0]:0)+(m?b[0]:0);}',
                     'fn compute(a:&[u8],b:&[u8])->u32 {a.first().copied().unwrap_or(0) as u32+b.first().copied().unwrap_or(0) as u32}')
        maps=proposals(self.cf,self.rf,1,30)
        matching=next(m for m in maps if [x['c_length'] for x in m['buffers']]==['n','m'] and [x['rust_arg'] for x in m['buffers']]==['a','b'])
        r=verify_pair(self.cf,self.rf,matching,self.c,self.r,self.root/'run',timeout_s=120)
        self.assertEqual(r['status'],'PROVED_SCOPED',r);self.assertEqual(r['extent_obligations_required'],4)

class MemoryIRTests(unittest.TestCase):
    def check(self,body,other=None,size=4,bound=8,mutable=True,args='ptr %p'):
        from automatch.vendor.memory_ir import verify_memory
        ir=lambda s:'define i8 @f('+args+') {\n'+s+'\n}'
        with tempfile.TemporaryDirectory() as tmp:return verify_memory(ir(body),ir(other or body),'f',[{'bytes':size,'mutable':mutable}],2000,Path(tmp)/'q.smt2',bound)
    def test_store_then_load(self):
        r=self.check('store i16 259, ptr %p, align 2\n%x = load i8, ptr %p, align 1\nret i8 %x');self.assertEqual(r['status'],'PROVED_SCOPED',r)
    def test_branch_memory_snapshots(self):
        body='entry:\n%c = icmp eq i8 %v, 0\nbr i1 %c, label %a, label %b\na:\nstore i8 1, ptr %p, align 1\nbr label %done\nb:\nstore i8 2, ptr %p, align 1\nbr label %done\ndone:\nret i8 0'
        other='%c = icmp eq i8 %v, 0\n%x = select i1 %c, i8 1, i8 2\nstore i8 %x, ptr %p, align 1\nret i8 0'
        self.assertEqual(self.check(body,other,args='ptr %p, i8 %v')['status'],'PROVED_SCOPED')
    def test_surviving_loop_proved_with_complete_bound(self):
        body='entry:\nbr label %loop\nloop:\n%i = phi i64 [0, %entry], [%next, %loop]\n%q = getelementptr inbounds i8, ptr %p, i64 %i\nstore i8 7, ptr %q, align 1\n%next = add nuw nsw i64 %i, 1\n%done = icmp eq i64 %next, 4\nbr i1 %done, label %exit, label %loop\nexit:\nret i8 0'
        self.assertEqual(self.check(body)['status'],'PROVED_SCOPED')
        r=self.check(body,bound=1);self.assertEqual(r['status'],'UNKNOWN',r)
    def test_memmove_overlapping_offsets(self):
        body='%q = getelementptr inbounds i8, ptr %p, i64 1\ncall void @llvm.memmove.p0.p0.i64(ptr %q, ptr %p, i64 3, i1 false)\nret i8 0'
        r=self.check(body);self.assertEqual(r['status'],'PROVED_SCOPED',r)
        self.assertEqual(self.check(body.replace('memmove','memcpy'))['status'],'UNKNOWN')
    def test_pointer_phi(self):
        body='entry:\n%c = icmp eq i8 %v, 0\nbr i1 %c, label %a, label %b\na:\n%q = getelementptr inbounds i8, ptr %p, i64 1\nbr label %done\nb:\nbr label %done\ndone:\n%r = phi ptr [%q, %a], [%p, %b]\nstore i8 0, ptr %r, align 1\nret i8 0'
        self.assertEqual(self.check(body,args='ptr %p, i8 %v')['status'],'PROVED_SCOPED')

class IntegerIRTests(unittest.TestCase):
    def check(self,body,other=None):
        from automatch.vendor.verify_ir import verify
        ir=lambda b:'define i8 @f(i8 %x, i8 %y) {\n'+b+'\n}'
        with tempfile.TemporaryDirectory() as tmp:return verify(ir(body),ir(other or body),'f',out=Path(tmp)/'q.smt2',timeout=2000)
    def test_safe_unsigned_and_signed_flags(self):
        r=self.check('%a = and i8 %x, 15\n%b = and i8 %y, 15\n%c = add nuw nsw i8 %a, %b\nret i8 %c');self.assertEqual(r['status'],'PROVED_SCOPED',r)
    def test_overflow_cannot_be_filtered_away(self):
        for op in ['add nuw','sub nuw','mul nsw','shl nsw']:
            self.assertEqual(self.check('%z = '+op+' i8 %x, %y\nret i8 %z')['status'],'UNKNOWN')
    def test_dynamic_masked_shift(self):
        self.assertEqual(self.check('%n = and i8 %y, 7\n%z = lshr i8 %x, %n\nret i8 %z')['status'],'PROVED_SCOPED')
    def test_nonzero_division_and_zero_refusal(self):
        for op in ['udiv','urem']:
            self.assertEqual(self.check('%n = or i8 %y, 1\n%z = '+op+' i8 %x, %n\nret i8 %z')['status'],'PROVED_SCOPED')
            self.assertEqual(self.check('%z = '+op+' i8 %x, %y\nret i8 %z')['status'],'UNKNOWN')
    def test_nneg_and_disjoint_obligations(self):
        self.assertEqual(self.check('%a = or disjoint i8 %x, %y\nret i8 %a')['status'],'UNKNOWN')
        self.assertEqual(self.check('%a = and i8 %x, 127\n%b = zext nneg i8 %a to i16\n%c = trunc i16 %b to i8\nret i8 %c')['status'],'PROVED_SCOPED')
    def test_bit_intrinsic(self):
        r=self.check('%a = call i8 @llvm.ctpop.i8(i8 %x)\nret i8 %a');self.assertEqual(r['status'],'PROVED_SCOPED',r)

class RangeContractTests(unittest.TestCase):
    setUp=fixtures.CargoContextTests.setUp
    def test_integer_ranges_prove_signed_add_and_reject_unsafe_domain(self):
        from automatch.contracts import PURE
        (self.c/'original.c').write_text('#include <stdint.h>\nint32_t calculate(int32_t x){return x+1;}')
        (self.r/'src/operations.rs').write_text('fn compute(x:i32)->i32 {x+1}')
        cs,rs=extract_pair(self.c,self.r);cf=cs[0].to_dict();rf=next(f.to_dict() for f in rs if f.name=='compute');mapping=[{'c_arg':'x','rust_arg':'x'}]
        contract={**PURE,'schema_version':2,'inputs':{'policy':'integer_ranges','ranges':[{'arg_index':0,'min':-100,'max':100}]}}
        result=verify_pair(cf,rf,mapping,self.c,self.r,self.root/'safe',timeout_s=60,contract=contract)
        self.assertEqual(result['status'],'PROVED_SCOPED',result)
        result=verify_pair(cf,rf,mapping,self.c,self.r,self.root/'all',timeout_s=60)
        self.assertEqual(result['status'],'UNKNOWN',result)
    def test_invalid_range_not_ignored(self):
        from automatch.contracts import PURE,validate,bind_ranges
        for inputs in [{'policy':'integer_ranges','ranges':[{'arg_index':0,'min':5,'max':1}]}, {'policy':'integer_ranges','ranges':[{'arg_index':0,'min':False,'max':1}]}]:
            with self.assertRaises(ValueError):validate({**PURE,'schema_version':2,'inputs':inputs})
        c=validate({**PURE,'schema_version':2,'inputs':{'policy':'integer_ranges','ranges':[{'arg_index':1,'min':0,'max':255}]}})
        with self.assertRaises(ValueError):bind_ranges(c,['u8'])
        with self.assertRaises(ValueError):bind_ranges(c,['u8','i8'])

class InitializationIRTests(unittest.TestCase):
    check=MemoryIRTests.check
    # The cases below exercise the attribute's shadow initialization semantics,
    # not a test-data restriction or an ignored compiler promise.
    def test_initializes_requires_every_promised_write(self):
        args='ptr initializes((0, 4)) %p'
        self.assertEqual(self.check('ret i8 0',args=args)['status'],'UNKNOWN')
        self.assertEqual(self.check('store i32 7, ptr %p, align 4\nret i8 0',args=args)['status'],'PROVED_SCOPED')
    def test_initializes_load_before_write_is_not_concrete_input(self):
        body='%x = load i8, ptr %p, align 1\nstore i32 7, ptr %p, align 4\nret i8 %x'
        self.assertEqual(self.check(body,args='ptr initializes((0, 4)) %p')['status'],'UNKNOWN')

class ExtendedSemanticGuardTests(unittest.TestCase):
    def test_intrinsic_range_is_obligation(self):
        check=IntegerIRTests.check
        good=check(self,'%x1 = call range(i8 0, 9) i8 @llvm.ctpop.i8(i8 %x)\nret i8 %x1')
        self.assertEqual(good['status'],'PROVED_SCOPED',good)
        bad=check(self,'%x1 = call range(i8 0, 2) i8 @llvm.ctpop.i8(i8 %x)\nret i8 %x1')
        self.assertEqual(bad['status'],'UNKNOWN',bad)
    def test_noalias_marker_does_not_skip_stores(self):
        check=MemoryIRTests.check
        a='call void @llvm.experimental.noalias.scope.decl(metadata !0)\nstore i8 1, ptr %p, align 1\nret i8 0'
        b='store i8 2, ptr %p, align 1\nret i8 0'
        self.assertEqual(check(self,a,b)['status'],'COUNTEREXAMPLE_MODEL')

class IndependentIntegerOracleTests(unittest.TestCase):
    def test_eight_bit_results_and_safety_against_integer_oracle(self):
        import random
        from automatch.vendor.verify_ir import Engine
        e=Engine();x=e.input('i8',0);y=e.input('i8',1);env={'%x':x,'%y':y};rng=random.Random(517)
        vectors=list(__import__('itertools').product([0,1,7,8,15,63,127,128,129,254,255],repeat=2))+[(rng.randrange(256),rng.randrange(256)) for _ in range(128)]
        def signed(n):return n-256 if n>=128 else n
        for op in ['add nuw','add nsw','sub nuw','sub nsw','mul nuw','mul nsw','shl nuw','shl nsw','lshr exact','udiv','sdiv','urem','srem','or disjoint']:
            expr,guard=e.instruction(op+' i8 %x, %y',env);name=op.split()[0]
            for a,b in vectors:
                if name in {'add','sub','mul'}:
                    av,bv=(signed(a),signed(b)) if op.endswith('nsw') else (a,b)
                    v={'add':lambda:av+bv,'sub':lambda:av-bv,'mul':lambda:av*bv}[name]()
                    safe=(-128<=v<=127) if op.endswith('nsw') else (0<=v<=255)
                elif name=='shl':
                    v=(signed(a) if op.endswith('nsw') else a)<<b
                    safe=b<8 and ((-128<=v<=127) if op.endswith('nsw') else (0<=v<=255))
                elif name=='lshr':v=a>>b;safe=b<8 and (v<<b)==a
                elif name=='or':v=a|b;safe=(a&b)==0
                else:
                    av,bv=(signed(a),signed(b)) if name.startswith('s') else (a,b)
                    safe=bv!=0 and not (name.startswith('s') and av==-128 and bv==-1)
                    if not safe:v=0
                    else:
                        q=abs(av)//abs(bv)*(1 if av*bv>=0 else -1)
                        v=q if name.endswith('div') else av-q*bv
                terms=[e.s.mkBitVector(8,a),e.s.mkBitVector(8,b)]
                got=e.s.simplify(guard.substitute([x,y],terms)).getBooleanValue()
                self.assertEqual(got,safe,(op,a,b))
                if safe:self.assertEqual(int(e.s.simplify(expr.substitute([x,y],terms)).getBitVectorValue(10)),v%256,(op,a,b))
        for op in ['ctpop','ctlz','cttz','abs']:
            call='call i8 @llvm.'+op+'.i8(i8 %x'+(', i1 false' if op!='ctpop' else '')+')'
            expr,guard=e.instruction(call,env)
            for a in range(256):
                expected={'ctpop':a.bit_count(),'ctlz':8-a.bit_length(),'cttz':(a&-a).bit_length()-1 if a else 8,'abs':abs(signed(a))%256}[op]
                value=e.s.simplify(expr.substitute([x],[e.s.mkBitVector(8,a)]))
                self.assertEqual(int(value.getBitVectorValue(10)),expected,(op,a))
