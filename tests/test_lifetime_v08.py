"""LLVM lifetime spelling support without relaxing stack safety obligations."""
import ctypes
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from automatch.vendor.memory_ir import MemoryEngine, verify_memory


class LifetimePointerAttributeTests(unittest.TestCase):
    def check(self, body, other=None, arguments='i8 %x', allocations=None):
        def ir(text):
            return 'define i8 @f('+arguments+') {\n'+text+'\n}\n'
        with tempfile.TemporaryDirectory() as temporary:
            return verify_memory(ir(body), ir(body if other is None else other), 'f',
                                 allocations or [], 3000, Path(temporary)/'query.smt2')

    def marker(self, action, attrs='nonnull', size=None, symbol='%local'):
        return 'call void @llvm.lifetime.'+action+'.p0('+('i64 '+str(size)+', ' if size is not None else '')+'ptr '+(attrs+' ' if attrs else '')+symbol+')\n'

    def test_modern_and_legacy_spelling_preserve_valid_stack_result(self):
        for attrs in ['', 'noundef', 'nonnull', 'noundef nonnull', 'nonnull noundef']:
            for size in [None, 1, -1]:
                with self.subTest(attrs=attrs, size=size):
                    body='%local = alloca i8, align 1\n'+self.marker('start',attrs,size)
                    body+='store i8 %x, ptr %local, align 1\n%r = load i8, ptr %local, align 1\n'
                    body+=self.marker('end',attrs,size)+'ret i8 %r'
                    result=self.check(body,'ret i8 %x')
                    self.assertEqual(result['status'],'PROVED_SCOPED',result)
                    self.assertEqual(result['memory_safety_query'],'unsat')
                    self.assertEqual(result['solver_result'],'unsat')

    def test_actual_rust_stack_symbol_and_no_size_intrinsic(self):
        # This is the spelling emitted by the archived xxHash Rust artifact.
        body='%buf.i.i = alloca [24 x i8], align 8\n'
        body+=self.marker('start','nonnull',symbol='%buf.i.i')
        body+='store i8 %x, ptr %buf.i.i, align 8\n%r = load i8, ptr %buf.i.i, align 8\n'
        body+=self.marker('end','nonnull',symbol='%buf.i.i')+'ret i8 %r'
        result=self.check(body,'ret i8 %x')
        self.assertEqual(result['status'],'PROVED_SCOPED',result)

    def test_same_parser_collects_modern_initial_liveness(self):
        # A marker-bearing alloca is dead before its first lifetime.start.
        # Recognizing the call but missing it in the pre-scan would prove this.
        for attrs,size in [('nonnull',None),('noundef nonnull',1),('nonnull noundef',None)]:
            body='%local = alloca i8, align 1\nstore i8 %x, ptr %local, align 1\n'
            body+=self.marker('start',attrs,size)+'store i8 %x, ptr %local, align 1\nret i8 %x'
            result=self.check(body)
            self.assertEqual(result['status'],'UNKNOWN',result)

    def test_start_does_not_initialize_memory(self):
        body='%local = alloca i8, align 1\n'+self.marker('start')
        body+='%r = load i8, ptr %local, align 1\nret i8 %r'
        self.assertEqual(self.check(body)['status'],'UNKNOWN')

    def test_end_prohibits_subsequent_reads(self):
        body='%local = alloca i8, align 1\n'+self.marker('start')
        body+='store i8 %x, ptr %local, align 1\n'+self.marker('end')
        body+='%r = load i8, ptr %local, align 1\nret i8 %r'
        self.assertEqual(self.check(body)['status'],'UNKNOWN')

    def test_restart_discards_previous_initializedness(self):
        body='%local = alloca i8, align 1\n'+self.marker('start')
        body+='store i8 %x, ptr %local, align 1\n'+self.marker('end')+self.marker('start')
        body+='%r = load i8, ptr %local, align 1\nret i8 %r'
        self.assertEqual(self.check(body)['status'],'UNKNOWN')

    def test_restart_followed_by_full_write_is_valid(self):
        body='%local = alloca i8, align 1\n'+self.marker('start')
        body+='store i8 11, ptr %local, align 1\n'+self.marker('end')+self.marker('start')
        body+='store i8 %x, ptr %local, align 1\n%r = load i8, ptr %local, align 1\nret i8 %r'
        self.assertEqual(self.check(body,'ret i8 %x')['status'],'PROVED_SCOPED')

    def test_unknown_pointer_attributes_are_not_ignored(self):
        for attrs in ['readonly','align 1','dereferenceable(1)','nonnull unknown','captures(none)']:
            body='%local = alloca i8, align 1\n'+self.marker('start',attrs)
            body+='store i8 %x, ptr %local, align 1\nret i8 %x'
            with self.subTest(attrs=attrs):
                self.assertEqual(self.check(body)['status'],'UNKNOWN')

    def test_incorrect_size_and_nonstack_markers_remain_unknown(self):
        for size in [0,2,-2]:
            body='%local = alloca i8, align 1\n'+self.marker('start',size=size)+'ret i8 %x'
            with self.subTest(size=size):
                self.assertEqual(self.check(body)['status'],'UNKNOWN')
        result=self.check(self.marker('start',symbol='%p')+'ret i8 %x',arguments='ptr %p, i8 %x',
                          allocations=[{'bytes':1,'mutable':True}])
        self.assertEqual(result['status'],'UNKNOWN',result)

    def test_marker_on_derived_stack_pointer_remains_unknown(self):
        body='%local = alloca [2 x i8], align 1\n%q = getelementptr inbounds i8, ptr %local, i64 1\n'
        body+=self.marker('start',symbol='%q')+'ret i8 %x'
        self.assertEqual(self.check(body)['status'],'UNKNOWN')

    def test_marker_metadata_and_tail_use_same_grammar(self):
        engine=MemoryEngine([])
        for line in ['tail '+self.marker('start','noundef nonnull',1).strip()+' #2',
                     self.marker('start','nonnull',None).strip()+', !dbg !7']:
            self.assertEqual(engine.lifetime_marker(line)[::2],('start','%local'))
        self.assertIsNone(engine.lifetime_marker(self.marker('start','readonly')))
        self.assertIsNone(engine.lifetime_marker('call void @unrelated(ptr nonnull %local)'))

    def test_modern_formula_agrees_with_native_legacy_spelling(self):
        body='%local = alloca i8, align 1\n'+self.marker('start')
        body+='store i8 %x, ptr %local, align 1\n%r = load i8, ptr %local, align 1\n'
        body+=self.marker('end')+'ret i8 %r'
        result=self.check(body,'ret i8 %x')
        self.assertEqual(result['status'],'PROVED_SCOPED',result)
        # Apple Clang's LLVM reader still requires the legacy size operand,
        # while the archived Rust compiler emits the newer no-size spelling.
        # Check the modeled spellings against one another, then compile the
        # legacy spelling as an independent native oracle for all u8 inputs.
        legacy=body.replace('.p0(ptr nonnull ','.p0(i64 1, ptr nonnull ')
        self.assertEqual(self.check(body,legacy)['status'],'PROVED_SCOPED')
        ir='define i8 @f(i8 %x) {\n'+legacy+'\n}\n'
        ir+='declare void @llvm.lifetime.start.p0(i64, ptr)\ndeclare void @llvm.lifetime.end.p0(i64, ptr)\n'
        clang=shutil.which('clang')
        self.assertIsNotNone(clang)
        with tempfile.TemporaryDirectory() as temporary:
            directory=Path(temporary);source=directory/'native.ll'
            library=directory/('native.dylib' if sys.platform=='darwin' else 'native.so')
            source.write_text(ir)
            subprocess.run([clang,'-shared','-fPIC','-x','ir',str(source),'-o',str(library)],
                           check=True,capture_output=True)
            handle=ctypes.CDLL(str(library));function=handle.f
            function.argtypes=[ctypes.c_uint8];function.restype=ctypes.c_uint8
            self.assertEqual([function(i) for i in range(256)],list(range(256)))


if __name__=='__main__':
    unittest.main()
