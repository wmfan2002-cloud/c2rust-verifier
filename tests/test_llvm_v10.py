import unittest,tempfile
from pathlib import Path
from automatch.vendor.memory_ir import verify_memory

class LLVMv10Tests(unittest.TestCase):
    def test_three_way_signed_and_unsigned_integer_comparison(self):
        for intrinsic,predicate in [('scmp','slt'),('ucmp','ult')]:
            actual=f'%r = call i64 @llvm.{intrinsic}.i64.i64(i64 %x, i64 1)\nret i64 %r'
            expected=f'%lt = icmp {predicate} i64 %x, 1\n%eq = icmp eq i64 %x, 1\n%other = select i1 %eq, i64 0, i64 1\n%r = select i1 %lt, i64 -1, i64 %other\nret i64 %r'
            self.assertEqual(self.prove(actual,expected)['status'],'PROVED_SCOPED')
        signed='%r = call i64 @llvm.scmp.i64.i64(i64 %x, i64 1)\nret i64 %r'
        self.assertEqual(self.prove(signed,signed.replace('scmp','ucmp'))['status'],'COUNTEREXAMPLE_MODEL')
    def prove(self,body,other=None):
        head='target datalayout = "e-p:64:64-i64:64-i128:128"\n%Pair = type { i8, [2 x i64] }\n'
        ir=lambda b:head+'define i64 @f(i64 %x) {\n'+b+'\n}\n'
        with tempfile.TemporaryDirectory() as t:return verify_memory(ir(body),ir(other or body),'f',[],5000,Path(t)/'q.smt2')
    def test_named_aggregate_alignment_and_gep(self):
        body='%p = alloca %Pair, align 64\n%q = getelementptr inbounds %Pair, ptr %p, i64 0, i32 1, i64 1\nstore i64 %x, ptr %q, align 8\n%r = load i64, ptr %q, align 8\nret i64 %r'
        self.assertEqual(self.prove(body,'ret i64 %x')['status'],'PROVED_SCOPED')
        self.assertEqual(self.prove(body.replace('store i64 %x','store i64 7'),'ret i64 %x')['status'],'COUNTEREXAMPLE_MODEL')
    def test_uninitialized_aggregate_leaf_and_invalid_index_refused(self):
        for idx in [0,2]:
            body=f'%p = alloca %Pair, align 64\n%q = getelementptr inbounds %Pair, ptr %p, i64 0, i32 1, i64 {idx}\n%r = load i64, ptr %q, align 8\nret i64 %r'
            self.assertEqual(self.prove(body)['status'],'UNKNOWN')
    def test_ssa_array_poison_only_allowed_if_overwritten(self):
        body='%a = insertvalue [2 x i64] poison, i64 %x, 0\n%r = extractvalue [2 x i64] %a, 0\nret i64 %r'
        self.assertEqual(self.prove(body,'ret i64 %x')['status'],'PROVED_SCOPED')
        self.assertEqual(self.prove(body.replace('%a, 0','%a, 1'))['status'],'UNKNOWN')
    def test_large_initialized_stack(self):
        body='%p = alloca [512 x i8], align 64\n%q = getelementptr inbounds i8, ptr %p, i64 504\nstore i64 %x, ptr %q, align 8\n%r = load i64, ptr %q, align 8\nret i64 %r'
        self.assertEqual(self.prove(body,'ret i64 %x')['status'],'PROVED_SCOPED')
        self.assertEqual(self.prove(body.replace('i64 504','i64 512'))['status'],'UNKNOWN')
