import test_crate_contracts as fixtures
from automatch.extract import extract_pair

# Reuse the fixture without inheriting its test methods.
import unittest
class ExtendedSupportTests(unittest.TestCase):
    setUp=fixtures.CargoContextTests.setUp
    verify=fixtures.CargoContextTests.verify
    def reset_sources(self,c,r):
        (self.c/'original.c').write_text(c)
        (self.r/'src/operations.rs').write_text(r)
        cs,rs=extract_pair(self.c,self.r)
        self.cf=next(f.to_dict() for f in cs if f.name=='calculate')
        self.rf=next(f.to_dict() for f in rs if f.name=='compute')
    def test_alias_and_target_sized_integers(self):
        self.reset_sources('#include <stddef.h>\ntypedef size_t count_t; count_t calculate(count_t x) {return x ^ 7;}',
                           'fn compute(value:usize)->usize {value ^ 7}')
        self.assertEqual(self.verify('size')['status'],'PROVED_SCOPED')
    def test_custom_unsigned_alias(self):
        self.reset_sources('#include <stdint.h>\ntypedef uint64_t Word; Word calculate(Word x) {return x ^ 7;}',
                           'fn compute(value:u64)->u64 {value ^ 7}')
        self.assertEqual(self.verify('alias')['status'],'PROVED_SCOPED')
    def test_forged_signed_alias_is_rejected(self):
        self.reset_sources('typedef long long Word; Word calculate(Word x) {return x;}',
                           'fn compute(value:u64)->u64 {value}')
        self.cf['params'][0]['desugared_type']='unsigned long long'
        self.cf['return_desugared_type']='unsigned long long'
        result=self.verify('forged-sign')
        self.assertEqual(result['status'],'UNKNOWN',result)
        self.assertIn('alias signedness mismatch',(self.root/'forged-sign/c-ir.log').read_text())
    def test_forged_float_alias_is_rejected(self):
        self.reset_sources('typedef double Word; Word calculate(Word x) {return x;}',
                           'fn compute(value:i64)->i64 {value}')
        self.cf['params'][0]['desugared_type']='long long'
        self.cf['return_desugared_type']='long long'
        result=self.verify('forged-kind')
        self.assertEqual(result['status'],'UNKNOWN',result)
        self.assertIn('integer kind mismatch',(self.root/'forged-kind/c-ir.log').read_text())
    def test_nested_module_uses_correct_scope(self):
        self.reset_sources('#include <stdint.h>\nuint64_t calculate(uint64_t x) {return x ^ 7;}',
            'mod first {mod inner {fn compute(value:u64)->u64 {value ^ helper::mask()} }}\nmod second {fn compute(value:u64)->u64 {value}}')
        self.assertEqual(self.rf['scope_kinds'],['mod','mod'])
        result=self.verify('nested')
        self.assertEqual(result['status'],'PROVED_SCOPED',result)
        _,rs=extract_pair(self.c,self.r)
        self.rf=next(f.to_dict() for f in rs if f.qualified_name=='second::compute')
        result=self.verify('sibling')
        self.assertEqual(result['status'],'DIFFERENT',result)
        self.assertTrue(result['counterexample']['confirmed'])
    def test_associated_function_remains_unknown(self):
        self.reset_sources('#include <stdint.h>\nuint64_t calculate(uint64_t x) {return x ^ 7;}',
                           'struct Object; impl Object {fn compute(value:u64)->u64 {value ^ 7}}')
        result=self.verify('associated')
        self.assertEqual(result['status'],'UNKNOWN',result)

    def test_unreachable_external_reference_does_not_block_scalar_replay(self):
        self.reset_sources('#include <stdint.h>\nextern uint64_t missing(uint64_t); uint64_t unused(uint64_t x){return missing(x);} uint64_t calculate(uint64_t x){return x ^ 7;}',
                           'fn compute(value:u64)->u64 {value ^ 7}')
        result=self.verify('unused-external')
        self.assertEqual(result['status'],'PROVED_SCOPED',result)
    def test_reachable_external_reference_remains_unknown(self):
        self.reset_sources('#include <stdint.h>\nextern uint64_t missing(uint64_t); uint64_t calculate(uint64_t x){return missing(x);}',
                           'fn compute(value:u64)->u64 {value}')
        result=self.verify('reachable-external')
        self.assertEqual(result['status'],'UNKNOWN',result)
        self.assertEqual(result['diagnosis']['detail'],'link_failure',result)

    def test_compiled_signed_minimum_and_mutation(self):
        from automatch.verify import verify_pair
        c='#include <stdint.h>\nint64_t calculate(int64_t x, int64_t y) {return x < y ? x : y;}'
        for name,op,status in [('signed-min','min','PROVED_SCOPED'),('signed-mutant','max','DIFFERENT')]:
            self.reset_sources(c,'fn compute(value:i64,other:i64)->i64 {value.'+op+'(other)}')
            result=verify_pair(self.cf,self.rf,[{'c_arg':'x','rust_arg':'value'},{'c_arg':'y','rust_arg':'other'}],self.c,self.r,self.root/name,timeout_s=60)
            self.assertEqual(result['status'],status,result)
            if status=='DIFFERENT':self.assertTrue(result['counterexample']['confirmed'])

class MinMaxSemanticsTests(unittest.TestCase):
    def test_all_minmax_forms_against_compare_select(self):
        from automatch.vendor.verify_ir import verify
        for width in [8,16,32,64]:
            for name,pred in [('smin','slt'),('smax','sgt'),('umin','ult'),('umax','ugt')]:
                ty=f'i{width}'
                head=f'define {ty} @f({ty} %a, {ty} %b) {{\n'
                left=head+f'%r = call {ty} @llvm.{name}.{ty}({ty} %a, {ty} %b)\nret {ty} %r\n}}'
                right=head+f'%c = icmp {pred} {ty} %a, %b\n%r = select i1 %c, {ty} %a, {ty} %b\nret {ty} %r\n}}'
                with self.subTest(width=width,name=name):
                    self.assertEqual(verify(left,right,'f')['status'],'PROVED_SCOPED')
    def test_minmax_poison_and_width_mismatch_are_unknown(self):
        from automatch.vendor.verify_ir import verify
        right='define i8 @f(i8 %a, i8 %b) {\nret i8 %a\n}'
        for call in ['call i8 @llvm.umin.i16(i8 %a, i8 %b)', 'call i8 @llvm.umin.i8(i8 poison, i8 %b)']:
            left='define i8 @f(i8 %a, i8 %b) {\n%r = '+call+'\nret i8 %r\n}'
            self.assertEqual(verify(left,right,'f')['status'],'UNKNOWN')

    def test_supported_intrinsic_range_is_checked_before_difference(self):
        from automatch.vendor.verify_ir import verify
        left='define i8 @f(i8 %a, i8 %b) {\n%r = call noundef range(i8 0, 8) i8 @llvm.umin.i8(i8 %a, i8 7)\nret i8 %r\n}'
        right='define i8 @f(i8 %a, i8 %b) {\nret i8 %a\n}'
        result=verify(left,right,'f')
        self.assertEqual(result['definedness_query'],'unsat')
        self.assertEqual(result['status'],'COUNTEREXAMPLE_MODEL')
