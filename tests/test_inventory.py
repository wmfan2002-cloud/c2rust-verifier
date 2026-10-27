"""Regression tests for source identity and complete definition inventories."""
import hashlib
import shutil
import tempfile
import unittest
from pathlib import Path

from automatch.extract import Function, Param, extract_c, extract_rust, extract_pair, dump


class RustInventoryTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.root = Path(self.temp.name)
    def tearDown(self):
        self.temp.cleanup()
    def source(self, text, name='lib.rs'):
        path = self.root/name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def test_scopes_receivers_and_stable_ids(self):
        self.source('''mod nested {
    struct Left; struct Right;
    impl Left { pub fn get(&mut self, x: u64) -> u64 { x } }
    impl Right { pub fn get(&self, x: u64) -> u64 { x + 1 } }
}''')
        fns = extract_rust(self.root)
        self.assertEqual([f.qualified_name for f in fns], ['nested::Left::get', 'nested::Right::get'])
        self.assertEqual(len({f.stable_id for f in fns}), 2)
        self.assertEqual(fns[0].receiver, Param('self', '&mut self'))
        self.assertEqual(fns[0].params, [Param('x', 'u64')])
        self.assertEqual(fns[0].to_dict()['receiver'], {'name':'self', 'type':'&mut self', 'desugared_type':''})
        self.assertEqual([f.stable_id for f in fns], [f.stable_id for f in extract_rust(self.root)])

    def test_comments_literals_and_original_line_offsets(self):
        source = '''/* first line
/* nested comment with fn fake() { } */
third line */
pub fn real(x: u32) -> u32 {
    let s = r###" } // fn counterfeit() { "###;
    let t = "\\\" } /* not a comment */";
    let c = '}';
    x
}
'''
        path = self.source(source)
        fn, = extract_rust(self.root)
        self.assertEqual(fn.name, 'real')
        self.assertEqual(fn.line, 4)
        self.assertEqual(fn.end_line, 9)
        self.assertIn('counterfeit', fn.body)
        self.assertTrue(fn.body.endswith('}'))
        self.assertEqual(fn.source_sha256, hashlib.sha256(path.read_bytes()).hexdigest())

    def test_complete_body_and_nested_parameter_types(self):
        source = 'pub fn process<' + "'a" + '>(x: &' + "'a" + ' [(u64, u64)], f: fn(u64, u64) -> u64) -> (u64, u64) {\n' + '// padding\n'*300 + '(f(x[0].0, x[0].1), 0)\n}'
        self.source(source)
        fn, = extract_rust(self.root)
        self.assertEqual(len(fn.params), 2)
        self.assertEqual(fn.params[1].type, 'fn(u64, u64) -> u64')
        self.assertEqual(fn.return_type, '(u64, u64)')
        self.assertGreater(len(fn.body), 2000)
        self.assertIn('f(x[0].0, x[0].1)', fn.body)

    def test_test_modules_and_test_functions_excluded(self):
        self.source('''#[cfg(test)] mod tests { fn helper() -> u32 { 9 } }
#[test] fn arbitrary_name() { assert!(true); }
pub fn production() -> u32 { 1 }
mod normal { pub fn inner() -> u32 { 2 } }
''')
        self.source('fn helper_in_external_tests() { }', name='tests.rs')
        fns=extract_rust(self.root)
        self.assertEqual([f.qualified_name for f in fns], ['production','normal::inner'])

    def test_declarations_do_not_consume_next_body(self):
        self.source('''trait Shape {
    fn declaration(&self) -> u64;
    fn defaulted(&self) -> u64 { 4 }
}
fn next() -> u64 { 5 }
''')
        fns=extract_rust(self.root)
        self.assertEqual([f.qualified_name for f in fns], ['Shape::defaulted','next'])

    def test_diagnostics_for_macros_and_conditional_items(self):
        self.source('''macro_rules! create { () => { fn generated() -> u64 { 9 } } }
create!();
#[cfg(feature = "foo")] fn conditional() -> u64 { 2 }
''')
        diagnostics=[]
        fns=extract_rust(self.root,diagnostics)
        self.assertEqual([f.name for f in fns], ['conditional'])
        self.assertEqual({d['code'] for d in diagnostics}, {'macros_not_expanded','cfg_not_resolved'})

    def test_trait_impl_scope_and_explicit_receiver(self):
        self.source('''impl<T> Trait<T> for Container<T> where T: Copy {
    fn consume(self: Box<Self>, x: T) -> T { x }
}''')
        fn,=extract_rust(self.root)
        self.assertEqual(fn.qualified_name, '<Container<T> as Trait<T>>::consume')
        self.assertEqual(fn.receiver, Param('self','Box<Self>'))


@unittest.skipUnless(shutil.which('clang'), 'clang is required for C extraction')
class CInventoryTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory()
        self.root=Path(self.temp.name)
    def tearDown(self):
        self.temp.cleanup()
    def source(self,name,text):
        path=self.root/name
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(text)
        return path

    def test_file_scoped_statics_not_deduplicated_and_declarations_excluded(self):
        self.source('a.c','int declared(int x);\nstatic unsigned same(unsigned x) { return x; }\n')
        self.source('b.c','static unsigned same(unsigned x) { return x + 1; }\n')
        fns=extract_c(self.root)
        self.assertEqual(len(fns),2)
        self.assertEqual([f.return_type for f in fns],['unsigned int','unsigned int'])
        self.assertEqual(len({f.stable_id for f in fns}),2)
        self.assertEqual([f.qualified_name for f in fns],['a.c::same','b.c::same'])

    def test_complete_c_body_and_calls_only(self):
        path=self.source('source.c','int helper(int x) { return x; }\nint apply(int x) {\n' + '/* comment */\n'*250 + 'int local = x; return helper(local);\n}\n')
        fns=extract_c(self.root)
        self.assertEqual([f.name for f in fns],['helper','apply'])
        self.assertEqual(fns[1].callees,['helper'])
        self.assertGreater(len(fns[1].body),2000)
        self.assertTrue(fns[1].body.endswith('}'))
        self.assertEqual(fns[1].source_sha256,hashlib.sha256(path.read_bytes()).hexdigest())

    def test_compile_errors_visible_and_flags_honored(self):
        self.source('configured.c','#ifndef ENABLE_CODE\n#error missing configuration\n#endif\nint active(void) { return 1; }\n')
        diagnostics=[]
        self.assertEqual(extract_c(self.root,diagnostics),[])
        self.assertEqual(diagnostics[0]['code'],'compiler_error')
        self.assertIn('missing configuration',diagnostics[0]['message'])
        diagnostics=[]
        fn,=extract_c(self.root,diagnostics,c_flags=['-DENABLE_CODE'])
        self.assertEqual(fn.name,'active')
        self.assertEqual(diagnostics,[])

    def test_included_header_definitions_have_their_own_file(self):
        self.source('shared.h','static int shared(int x) { return x; }\n')
        self.source('main.c','#include "shared.h"\nint entry(int x) { return shared(x); }\n')
        fns=extract_c(self.root)
        self.assertEqual([(f.file,f.name) for f in fns],[('main.c','entry'),('shared.h','shared')])

    def test_typedef_metadata_preserves_nominal_and_underlying_types(self):
        self.source('aliases.c', 'typedef unsigned long long hash_t;\n'
                    'typedef hash_t alias_t;\n'
                    'typedef unsigned long target_word;\n'
                    'alias_t step(alias_t x) { return x; }\n'
                    'target_word platform(target_word x) { return x; }\n')
        step, platform = extract_c(self.root)
        self.assertEqual(step.return_type, 'alias_t')
        self.assertEqual(step.params[0].type, 'alias_t')
        self.assertEqual(step.return_desugared_type, 'unsigned long long')
        self.assertEqual(step.params[0].desugared_type, 'unsigned long long')
        self.assertEqual(platform.return_type, 'target_word')
        self.assertEqual(platform.return_desugared_type, 'unsigned long')
        self.assertEqual(platform.params[0].desugared_type, 'unsigned long')

    def test_utf8_offsets_and_compatibility_api(self):
        self.source('unicode.c','/* π λ */\nint actual(void) { return 3; }\n')
        rust=self.root/'rust'
        rust.mkdir();(rust/'lib.rs').write_text('fn actual() -> i32 { 3 }')
        c,r=extract_pair(self.root,rust,diagnostics=[],c_flags=[])
        self.assertEqual((c[0].line,c[0].end_line),(2,2))
        self.assertEqual(c[0].body,'{ return 3; }')
        out=self.root/'inventory.json';dump(c,out)
        self.assertIn('stable_id',out.read_text())
        self.assertEqual(Function('legacy','a.c',1,'int').params,[])


if __name__=='__main__':
    unittest.main()
