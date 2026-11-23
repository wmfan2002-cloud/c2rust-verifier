"""Independent checks of temporary stack memory and overflow aggregate semantics."""
import ctypes
import itertools
from pathlib import Path
import random
import shutil
import subprocess
import tempfile
import unittest

from automatch.vendor.memory_ir import MemoryEngine, verify_memory
from cvc5 import Kind as K


class StackMemoryIRTests(unittest.TestCase):
    def check(self,body,other=None,arguments='i8 %x',allocations=None,output='i8'):
        ir=lambda x:'define '+output+' @f('+arguments+') {\n'+x+'\n}\n'
        with tempfile.TemporaryDirectory() as tmp:
            return verify_memory(ir(body),ir(other if other is not None else body),'f',allocations or [],3000,Path(tmp)/'q.smt2')

    def test_stack_scalar_matches_direct_result(self):
        body='%local = alloca i8, align 1\nstore i8 %x, ptr %local, align 1\n%r = load i8, ptr %local, align 1\nret i8 %r'
        r=self.check(body,'ret i8 %x')
        self.assertEqual(r['status'],'PROVED_SCOPED',r)

    def test_stack_array_typed_gep_and_little_endian(self):
        body='%local = alloca [4 x i16], align 2\n%q = getelementptr inbounds [4 x i16], ptr %local, i64 0, i64 2\nstore i16 513, ptr %q, align 2\n%r = load i8, ptr %q, align 1\nret i8 %r'
        self.assertEqual(self.check(body,'ret i8 1')['status'],'PROVED_SCOPED')

    def test_branch_stack_snapshots_do_not_leak(self):
        body='entry:\n%local = alloca i8, align 1\n%c = icmp eq i8 %x, 0\nbr i1 %c, label %a, label %b\na:\nstore i8 11, ptr %local, align 1\nbr label %done\nb:\nstore i8 22, ptr %local, align 1\nbr label %done\ndone:\n%r = load i8, ptr %local, align 1\nret i8 %r'
        expected='%c = icmp eq i8 %x, 0\n%r = select i1 %c, i8 11, i8 22\nret i8 %r'
        self.assertEqual(self.check(body,expected)['status'],'PROVED_SCOPED')

    def test_uninitialized_and_partially_initialized_stack_are_unknown(self):
        for store in ['', 'store i8 %x, ptr %local, align 1\n']:
            body='%local = alloca i16, align 2\n'+store+'%v = load i16, ptr %local, align 2\n%r = trunc i16 %v to i8\nret i8 %r'
            r=self.check(body)
            self.assertEqual(r['status'],'UNKNOWN',r)

    def test_missing_branch_write_is_not_hidden(self):
        body='entry:\n%local = alloca i8, align 1\n%c = icmp eq i8 %x, 0\nbr i1 %c, label %a, label %done\na:\nstore i8 11, ptr %local, align 1\nbr label %done\ndone:\n%r = load i8, ptr %local, align 1\nret i8 %r'
        self.assertEqual(self.check(body)['status'],'UNKNOWN')

    def test_out_of_bounds_and_misaligned_stack_are_unknown(self):
        for declaration,gep,alignment in [
            ('alloca i8, align 1','getelementptr inbounds i8, ptr %local, i64 1',1),
            ('alloca [4 x i8], align 4','getelementptr inbounds i8, ptr %local, i64 1',2),
            ('alloca [4 x i8], align 1','getelementptr inbounds i8, ptr %local, i64 0',4),
        ]:
            body='%local = '+declaration+'\n%q = '+gep+'\nstore i16 1, ptr %q, align '+str(alignment)+'\nret i8 0'
            self.assertEqual(self.check(body)['status'],'UNKNOWN')

    def test_stack_changes_are_not_caller_visible(self):
        a='%local = alloca i8, align 1\nstore i8 1, ptr %local, align 1\nret i8 %x'
        b=a.replace('store i8 1','store i8 2')
        self.assertEqual(self.check(a,b)['status'],'PROVED_SCOPED')

    def test_stack_difference_reaches_external_memory(self):
        a='%local = alloca i8, align 1\nstore i8 1, ptr %local, align 1\n%r = load i8, ptr %local, align 1\nstore i8 %r, ptr %p, align 1\nret i8 0'
        b=a.replace('store i8 1','store i8 2')
        r=self.check(a,b,arguments='ptr %p',allocations=[{'bytes':1,'mutable':True}])
        self.assertEqual(r['status'],'COUNTEREXAMPLE_MODEL',r)

    def test_lifetimes_and_restart_initializedness(self):
        head='%local = alloca i8, align 1\ncall void @llvm.lifetime.start.p0(i64 1, ptr %local)\nstore i8 %x, ptr %local, align 1\n'
        tail='%r = load i8, ptr %local, align 1\nret i8 %r'
        self.assertEqual(self.check(head+tail,'ret i8 %x')['status'],'PROVED_SCOPED')
        dead='call void @llvm.lifetime.end.p0(i64 1, ptr %local)\n'
        self.assertEqual(self.check(head+dead+tail)['status'],'UNKNOWN')
        self.assertEqual(self.check(head+dead+'call void @llvm.lifetime.start.p0(i64 1, ptr %local)\n'+tail)['status'],'UNKNOWN')
        before='%local = alloca i8, align 1\nstore i8 %x, ptr %local, align 1\ncall void @llvm.lifetime.start.p0(i64 1, ptr %local)\nstore i8 %x, ptr %local, align 1\n'+tail
        self.assertEqual(self.check(before)['status'],'UNKNOWN')

    def test_dynamic_or_large_allocations_and_wrong_lifetimes_rejected(self):
        for allocation in ['alloca i8, i8 %x, align 1','alloca [2049 x i8], align 1','alloca i32, align 256']:
            r=self.check('%local = '+allocation+'\nret i8 0')
            self.assertEqual(r['status'],'UNKNOWN',r)
        body='%local = alloca i8, align 1\ncall void @llvm.lifetime.start.p0(i64 2, ptr %local)\nret i8 0'
        self.assertEqual(self.check(body)['status'],'UNKNOWN')

    def test_memory_intrinsic_initializes_stack(self):
        body='%local = alloca [4 x i8], align 4\ncall void @llvm.memset.p0.i64(ptr align 4 %local, i8 %x, i64 4, i1 false)\n%q = getelementptr inbounds [4 x i8], ptr %local, i64 0, i64 3\n%r = load i8, ptr %q, align 1\nret i8 %r'
        self.assertEqual(self.check(body,'ret i8 %x')['status'],'PROVED_SCOPED')


class OverflowAggregateTests(unittest.TestCase):
    def test_overflow_results_and_flags_against_integer_oracle(self):
        e=MemoryEngine([]);x=e.input('i8',0);y=e.input('i8',1);env={'%x':x,'%y':y}
        def signed(n):return n-256 if n>=128 else n
        # Boundary cross product and deterministic random inputs independently
        # validate both result and overflow flag for all six intrinsic forms.
        vectors=list(itertools.product([0,1,2,63,64,126,127,128,129,254,255],repeat=2))
        rng=random.Random(782151);vectors += [(rng.randrange(256),rng.randrange(256)) for _ in range(256)]
        for signedness,name in itertools.product(['u','s'],['add','sub','mul']):
            aggregate,guard=e.instruction('call { i8, i1 } @llvm.'+signedness+name+'.with.overflow.i8(i8 %x, i8 %y)',env)
            env['%pair']=aggregate
            result,_=e.instruction('extractvalue { i8, i1 } %pair, 0',env)
            overflow,_=e.instruction('extractvalue { i8, i1 } %pair, 1',env)
            self.assertEqual(e.s.simplify(guard),e.true)
            for a,b in vectors:
                av,bv=(signed(a),signed(b)) if signedness=='s' else (a,b)
                value={'add':lambda:av+bv,'sub':lambda:av-bv,'mul':lambda:av*bv}[name]()
                expected=not (-128<=value<=127 if signedness=='s' else 0<=value<=255)
                terms=[e.bv(a,8),e.bv(b,8)]
                self.assertEqual(int(e.s.simplify(result.substitute([x,y],terms)).getBitVectorValue(10)),value%256,(signedness,name,a,b))
                self.assertEqual(e.s.simplify(overflow.substitute([x,y],terms)).getBooleanValue(),expected,(signedness,name,a,b))

    def test_overflow_is_observed_behavior_not_excluded_input(self):
        a='%pair = call { i8, i1 } @llvm.uadd.with.overflow.i8(i8 %x, i8 1)\n%overflow = extractvalue { i8, i1 } %pair, 1\n%r = zext i1 %overflow to i8\nret i8 %r'
        r=StackMemoryIRTests.check(self,a,'ret i8 0')
        self.assertEqual(r['status'],'COUNTEREXAMPLE_MODEL',r)
        self.assertEqual(r['input_bits'],[255])

    def test_wrong_aggregate_type_and_unsupported_extract_are_unknown(self):
        for extraction in ['extractvalue { i16, i1 } %pair, 0','extractvalue { i8, i1 } %pair, 2']:
            body='%pair = call { i8, i1 } @llvm.uadd.with.overflow.i8(i8 %x, i8 1)\n%r = '+extraction+'\nret i8 %r'
            self.assertEqual(StackMemoryIRTests.check(self,body)['status'],'UNKNOWN')


class SwitchIRTests(unittest.TestCase):
    def test_cases_default_negative_and_phi_predecessors(self):
        body='entry:\nswitch i8 %x, label %other [\ni8 0, label %zero\ni8 -1, label %negative\n]\nzero:\nbr label %done\nnegative:\nbr label %done\nother:\nbr label %done\ndone:\n%r = phi i8 [11, %zero], [22, %negative], [33, %other]\nret i8 %r'
        expected='%zero = icmp eq i8 %x, 0\n%negative = icmp eq i8 %x, 255\n%a = select i1 %negative, i8 22, i8 33\n%r = select i1 %zero, i8 11, i8 %a\nret i8 %r'
        r=StackMemoryIRTests.check(self,body,expected)
        self.assertEqual(r['status'],'PROVED_SCOPED',r)

    def test_multiple_cases_same_destination_preserve_source_phi(self):
        body='entry:\nswitch i8 %x, label %done [\ni8 1, label %a\ni8 2, label %a\n]\na:\nbr label %done\ndone:\n%r = phi i8 [7, %entry], [9, %a]\nret i8 %r'
        expected='%a = icmp eq i8 %x, 1\n%b = icmp eq i8 %x, 2\n%c = or i1 %a, %b\n%r = select i1 %c, i8 9, i8 7\nret i8 %r'
        self.assertEqual(StackMemoryIRTests.check(self,body,expected)['status'],'PROVED_SCOPED')

    def test_empty_switch_and_path_local_memory(self):
        body='entry:\n%local = alloca i8, align 1\nswitch i8 %x, label %a [i8 1, label %b]\na:\nstore i8 7, ptr %local, align 1\nbr label %done\nb:\nstore i8 9, ptr %local, align 1\nbr label %done\ndone:\n%r = load i8, ptr %local, align 1\nret i8 %r'
        expected='%c = icmp eq i8 %x, 1\n%r = select i1 %c, i8 9, i8 7\nret i8 %r'
        self.assertEqual(StackMemoryIRTests.check(self,body,expected)['status'],'PROVED_SCOPED')
        self.assertEqual(StackMemoryIRTests.check(self,'switch i8 %x, label %a []\na:\nret i8 %x','ret i8 %x')['status'],'PROVED_SCOPED')

    def test_missing_store_on_switch_edge_stays_unknown(self):
        body='entry:\n%local = alloca i8, align 1\nswitch i8 %x, label %done [i8 1, label %a]\na:\nstore i8 7, ptr %local, align 1\nbr label %done\ndone:\n%r = load i8, ptr %local, align 1\nret i8 %r'
        self.assertEqual(StackMemoryIRTests.check(self,body)['status'],'UNKNOWN')

    def test_malformed_cases_and_duplicate_values_are_rejected(self):
        for cases in ['i8 1, label %a i8 1, label %a','i8 -1, label %a i8 255, label %a','i16 1, label %a','i8 %x, label %a','i8 1, label %a trailing']:
            body='switch i8 %x, label %a ['+cases+']\na:\nret i8 %x'
            r=StackMemoryIRTests.check(self,body)
            self.assertEqual(r['status'],'UNKNOWN',r)


class ConstantVectorMemoryTests(unittest.TestCase):
    def test_native_vector_store_matches_formula_and_byte_layout(self):
        clang=shutil.which('clang');self.assertIsNotNone(clang)
        ir='define i8 @f(ptr %p) {\nstore <2 x i16> <i16 258, i16 -1>, ptr %p, align 1\nret i8 0\n}\n'
        with tempfile.TemporaryDirectory() as tmp:
            directory=Path(tmp);source=directory/'vector.ll';source.write_text(ir);library=directory/'vector.dylib'
            subprocess.run([clang,'-shared','-fPIC','-x','ir',str(source),'-o',str(library)],check=True,capture_output=True)
            handle=ctypes.CDLL(str(library));native=handle.f;native.argtypes=[ctypes.c_void_p];native.restype=ctypes.c_uint8
            e=MemoryEngine([{'bytes':4,'mutable':True}]);formula,defined,_=e.execute(ir,'f',initialize=True)
            self.assertEqual(e.s.simplify(defined),e.true)
            for fill in [0,1,127,255]:
                block=(ctypes.c_uint8*4)(*[fill]*4)
                result=native(block);value=int(e.s.simplify(formula.substitute(e.inputs,[e.bv(fill,8)]*4)).getBitVectorValue(10))
                self.assertEqual(result,0);self.assertEqual(list(block),[2,1,255,255])
                self.assertEqual(list(value.to_bytes(4,'big')),[2,1,255,255])

    def test_constant_vector_store_matches_scalar_little_endian_layout(self):
        for vector,scalar,size in [
            ('<4 x i8> <i8 8, i8 0, i8 0, i8 0>','i32 8',4),
            ('<2 x i16> <i16 258, i16 -1>','i32 4294902018',4),
            ('<1 x i8> <i8 -1>','i8 255',1),
            ('<4 x i16> zeroinitializer','i64 0',8),
        ]:
            a='store '+vector+', ptr %p, align 1\nret i8 0'
            b='store '+scalar+', ptr %p, align 1\nret i8 0'
            r=StackMemoryIRTests.check(self,a,b,arguments='ptr %p',allocations=[{'bytes':size,'mutable':True}])
            self.assertEqual(r['status'],'PROVED_SCOPED',r)

    def test_stack_vector_initialization_and_real_memory_difference(self):
        a='%local = alloca [4 x i8], align 1\nstore <4 x i8> <i8 8, i8 0, i8 0, i8 0>, ptr %local, align 1\n%x1 = load i8, ptr %local, align 1\nret i8 %x1'
        self.assertEqual(StackMemoryIRTests.check(self,a,'ret i8 8')['status'],'PROVED_SCOPED')
        b=a.replace('i8 8,','i8 9,')
        self.assertEqual(StackMemoryIRTests.check(self,a,b)['status'],'COUNTEREXAMPLE_MODEL')

    def test_vector_poison_undef_type_count_and_bounds_not_ignored(self):
        for value in ['<i8 1, i8 poison>','<i8 1, i8 undef>','<i8 1, i8 %x>','<i8 1>','<i8 1, i16 2>']:
            a='store <2 x i8> '+value+', ptr %p, align 1\nret i8 0'
            r=StackMemoryIRTests.check(self,a,arguments='ptr %p, i8 %x',allocations=[{'bytes':2,'mutable':True}])
            self.assertEqual(r['status'],'UNKNOWN',r)
        a='store <4 x i8> zeroinitializer, ptr %p, align 1\nret i8 0'
        self.assertEqual(StackMemoryIRTests.check(self,a,arguments='ptr %p',allocations=[{'bytes':3,'mutable':True}])['status'],'UNKNOWN')


class IndependentNativeStackTests(unittest.TestCase):
    def test_compiler_stack_formula_matches_native_and_direct_algorithm(self):
        clang=shutil.which('clang')
        self.assertIsNotNone(clang,'Clang is required for release validation')
        source='#include <stdint.h>\nuint32_t f(uint32_t x){uint32_t a[4];a[0]=x;a[1]=x^0x4a;a[2]=a[0]+a[1];a[3]=a[2]^0x77;return a[3];}\n'
        with tempfile.TemporaryDirectory() as tmp:
            directory=Path(tmp);c=directory/'stack.c';c.write_text(source)
            ir=directory/'stack.ll';lib=directory/'stack.dylib'
            subprocess.run([clang,'-O0','-S','-emit-llvm',str(c),'-o',str(ir)],check=True,capture_output=True)
            subprocess.run([clang,'-O0','-shared','-fPIC',str(c),'-o',str(lib)],check=True,capture_output=True)
            self.assertIn('alloca [4 x i32]',ir.read_text())
            e=MemoryEngine([]);formula,defined,_=e.execute(ir.read_text(),'f',initialize=True)
            self.assertEqual(e.s.simplify(defined),e.true)
            handle=ctypes.CDLL(str(lib));native=handle.f;native.argtypes=[ctypes.c_uint32];native.restype=ctypes.c_uint32
            rng=random.Random(77138);vectors=[0,1,0x7fffffff,0x80000000,0xffffffff]+[rng.getrandbits(32) for _ in range(128)]
            for x in vectors:
                value=int(e.s.simplify(formula.substitute(e.inputs,[e.bv(x,32)])).getBitVectorValue(10))
                expected=((x+(x^0x4a))&0xffffffff)^0x77
                self.assertEqual(value,expected,x);self.assertEqual(native(x),expected,x)

    def test_compiled_switch_and_overflow_aggregates_match_native(self):
        clang=shutil.which('clang');self.assertIsNotNone(clang)
        switches='uint32_t choose(uint32_t x){switch(x&7){case 0:return 10;case 2:case 5:return 20;case 7:return 30;default:return 40;}}\n'
        functions=[]
        for signedness,name in itertools.product(['u','s'],['add','sub','mul']):
            ty='uint8_t' if signedness=='u' else 'int8_t'
            functions.append('uint16_t '+signedness+name+'('+ty+' a,'+ty+' b){'+ty+' z;int flag=__builtin_'+name+'_overflow(a,b,&z);return (uint8_t)z+((uint16_t)flag<<8);}')
        with tempfile.TemporaryDirectory() as tmp:
            directory=Path(tmp);c=directory/'native.c';c.write_text('#include <stdint.h>\n'+switches+'\n'.join(functions))
            lib=directory/'native.dylib';subprocess.run([clang,'-O0','-shared','-fPIC',str(c),'-o',str(lib)],check=True,capture_output=True)
            handle=ctypes.CDLL(str(lib));ir=directory/'native.ll'
            for optimization in ['-O0','-O2']:
                subprocess.run([clang,optimization,'-S','-emit-llvm',str(c),'-o',str(ir)],check=True,capture_output=True)
                if optimization=='-O0':
                    self.assertIn('switch i32',ir.read_text());engine=MemoryEngine([])
                    formula,defined,_=engine.execute(ir.read_text(),'choose',initialize=True)
                    engine.s.push();engine.s.assertFormula(engine.t(K.NOT,defined))
                    self.assertTrue(engine.s.checkSat().isUnsat());engine.s.pop()
                    choose=handle.choose;choose.argtypes=[ctypes.c_uint32];choose.restype=ctypes.c_uint32
                    for x in range(256):
                        got=int(engine.s.simplify(formula.substitute(engine.inputs,[engine.bv(x,32)])).getBitVectorValue(10))
                        self.assertEqual(got,choose(x),x)
                else:
                    self.assertIn('with.overflow.i8',ir.read_text())
                    for signedness,name in itertools.product(['u','s'],['add','sub','mul']):
                        engine=MemoryEngine([]);formula,defined,_=engine.execute(ir.read_text(),signedness+name,initialize=True)
                        engine.s.push();engine.s.assertFormula(engine.t(K.NOT,defined))
                        self.assertTrue(engine.s.checkSat().isUnsat());engine.s.pop()
                        fn=getattr(handle,signedness+name);fn.argtypes=[ctypes.c_uint8,ctypes.c_uint8];fn.restype=ctypes.c_uint16
                        for a,b in itertools.product([0,1,2,63,64,127,128,129,254,255],repeat=2):
                            got=int(engine.s.simplify(formula.substitute(engine.inputs,[engine.bv(a,8),engine.bv(b,8)])).getBitVectorValue(10))
                            self.assertEqual(got,fn(a,b),(signedness,name,a,b))
