"""Soundness regressions for repository-generated compiler IR."""
from pathlib import Path
import tempfile
import unittest
from automatch.vendor.memory_ir import verify_memory


class RepositoryIRTests(unittest.TestCase):
    def check(self,c,r=None):
        with tempfile.TemporaryDirectory() as d:
            return verify_memory(c,r or c,'entry',[],10000,Path(d)/'query.smt2',8)

    def test_readonly_table_and_out_of_bounds(self):
        source='''@table = private unnamed_addr constant [2 x i32] [i32 3, i32 -3], align 4
define i32 @entry(i8 %x) {
  %masked = and i8 %x, 1
  %index = zext i8 %masked to i64
  %p = getelementptr inbounds [2 x i32], ptr @table, i64 0, i64 %index
  %v = load i32, ptr %p, align 4
  ret i32 %v
}
'''
        self.assertEqual(self.check(source)['status'],'PROVED_SCOPED')
        self.assertEqual(self.check(source.replace('and i8 %x, 1','and i8 %x, 3'))['status'],'UNKNOWN')
        self.assertEqual(self.check(source.replace('constant','global'))['status'],'UNKNOWN')
        self.assertEqual(self.check(source.replace('private unnamed_addr ',''))['status'],'UNKNOWN')
        self.assertEqual(self.check(source,source.replace('i32 -3','i32 -4'))['status'],'COUNTEREXAMPLE_MODEL')

    def test_repeated_switch_edges_and_conflicting_phi(self):
        ir='''define i8 @entry(i8 %x) {
start:
  switch i8 %x, label %exit [i8 0, label %exit i8 1, label %exit]
exit:
  %v = phi i8 [ 7, %start ], [ 7, %start ], [ 7, %start ]
  ret i8 %v
}
'''
        self.assertEqual(self.check(ir)['status'],'PROVED_SCOPED')
        self.assertEqual(self.check(ir.replace('[ 7, %start ]','[ 6, %start ]',1))['status'],'UNKNOWN')

    def test_samesign_is_a_safety_obligation(self):
        ir='''define i1 @entry(i8 %x) {
  %y = and i8 %x, 127
  %r = icmp samesign ult i8 %y, 3
  ret i1 %r
}
'''
        self.assertEqual(self.check(ir)['status'],'PROVED_SCOPED')
        self.assertEqual(self.check(ir.replace('and i8 %x, 127','or i8 %x, 0'))['status'],'UNKNOWN')

