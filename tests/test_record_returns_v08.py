"""Flat return-record observations, inherent constructors and fail-closed checks."""
import copy
import importlib.util
from pathlib import Path
import shutil
import tempfile
import unittest

from automatch.extract import extract_pair
from automatch.record_returns import c_shape, proposals, plan, validate_sources, associated_scope, adapters, contract
from automatch.verify import verify_pair


HAVE_BACKEND = bool(importlib.util.find_spec('cvc5')) and all(shutil.which(t) for t in ['clang', 'cargo', 'rustc'])


class RecordReturnTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.c = self.root/'c'
        self.r = self.root/'rust'
        self.c.mkdir()
        (self.r/'src').mkdir(parents=True)
        (self.r/'Cargo.toml').write_text('[package]\nname="returned_record_fixture"\nversion="0.1.0"\nedition="2021"\n')
        (self.r/'src/lib.rs').write_text('mod operations;\n')

    def sources(self, c, rust):
        (self.c/'original.c').write_text('#include <stdint.h>\n#include <stdbool.h>\n' + c)
        (self.r/'src/operations.rs').write_text(rust)
        cs, rs = extract_pair(self.c, self.r)
        self.cf = next(f.to_dict() for f in cs if f.name == 'calculate')
        self.rf = next(f.to_dict() for f in rs if f.name == 'compute')

    def mixed_fixture(self, impl=True):
        rust = 'struct Answer{tag:i16,flag:bool,total:u32}\n'
        body = 'fn compute(x:u32)->' + ('Self' if impl else 'Answer') + '{Answer{tag:-3,flag:x==0,total:x^7}}'
        self.sources('typedef struct{uint32_t amount;bool ok;int16_t id;} Output;\n'
                     'Output calculate(uint32_t x){Output v={x^7,x==0,-3};return v;}',
                     rust + ('impl Answer{' + body + '}' if impl else body))

    def mapping(self):
        values = proposals(self.cf, self.rf, self.c, self.r)
        self.assertTrue(values, (self.cf, self.rf))
        return values[0]

    def check(self, relation=None, name='proof'):
        return verify_pair(self.cf, self.rf, relation or self.mapping(), self.c, self.r,
                           self.root/name, timeout_s=90)

    def test_source_discovery_and_canonical_output_plan(self):
        self.mixed_fixture()
        relation = self.mapping()
        self.assertTrue(c_shape(self.cf))
        self.assertEqual(plan(self.cf, self.rf, relation, True)['logical_bytes'], 7)
        self.assertEqual(relation['fields'], [
            {'c_field': 'amount', 'rust_field': 'total', 'type': 'u32'},
            {'c_field': 'ok', 'rust_field': 'flag', 'type': 'bool'},
            {'c_field': 'id', 'rust_field': 'tag', 'type': 'i16'}])
        validate_sources(self.cf, self.rf, relation, self.c, self.r)
        spec = contract(relation)
        self.assertEqual(spec['observations'], ['all_logical_return_record_fields'])
        self.assertEqual(spec['memory']['policy'], 'adapter_output_only')

    def test_inherent_bridge_is_after_impl_and_binds_original_target(self):
        self.mixed_fixture()
        text = (self.r/'src/operations.rs').read_text()
        context = associated_scope(text, self.rf)
        self.assertEqual(context['call'], 'Answer::compute')
        self.assertEqual(context['closing'], len(text)-1)
        ctext, rtext, spec = adapters(self.cf, self.rf, self.c/'original.c',
                                    self.r/'src/operations.rs', self.mapping(), True)
        self.assertIn('Answer::compute', rtext)
        self.assertIn('logical[4] = record.ok ? 1 : 0;', ctext)
        self.assertEqual(spec['allocations'][0]['bytes'], 7)

    def test_partial_and_duplicate_fields_refused(self):
        self.mixed_fixture()
        relation = self.mapping()
        relation['fields'].pop()
        with self.assertRaisesRegex(ValueError, 'bijectively'):
            plan(self.cf, self.rf, relation, True)
        relation = self.mapping()
        relation['fields'][1]['rust_field'] = relation['fields'][0]['rust_field']
        with self.assertRaisesRegex(ValueError, 'bijectively'):
            plan(self.cf, self.rf, relation, True)

    def test_forged_complete_schema_cannot_omit_actual_fields(self):
        self.mixed_fixture()
        relation = self.mapping()
        relation['fields'].pop()
        relation['c_record']['fields'].pop()
        relation['rust_record']['fields'] = [f for f in relation['rust_record']['fields'] if f['name'] != 'tag']
        plan(self.cf, self.rf, relation, True)
        with self.assertRaisesRegex(ValueError, 'stale or incomplete'):
            validate_sources(self.cf, self.rf, relation, self.c, self.r)

    def test_stale_hash_and_fabricated_bodies_refused(self):
        self.mixed_fixture()
        relation = self.mapping()
        c = copy.deepcopy(self.cf)
        c['body'] = '{return (Output){0};}'
        with self.assertRaisesRegex(ValueError, 'body inventory'):
            validate_sources(c, self.rf, relation, self.c, self.r)
        r = copy.deepcopy(self.rf)
        r['body'] = '{panic!()}'
        with self.assertRaisesRegex(ValueError, 'body/signature inventory'):
            validate_sources(self.cf, r, relation, self.c, self.r)
        for language in ['c', 'rust']:
            c, r = copy.deepcopy(self.cf), copy.deepcopy(self.rf)
            (c if language == 'c' else r)['column'] += 1
            with self.assertRaisesRegex(ValueError, 'inventory'):
                validate_sources(c, r, relation, self.c, self.r)
        (self.r/'src/operations.rs').write_text((self.r/'src/operations.rs').read_text()+'\n')
        with self.assertRaisesRegex(ValueError, 'hash is stale'):
            validate_sources(self.cf, self.rf, relation, self.c, self.r)

    def test_pointer_array_bitfield_and_nested_return_fields_refused(self):
        for fields in ['uint32_t *x;', 'uint32_t x[2];', 'uint32_t x:3;', 'struct{uint32_t n;}x;']:
            self.sources('typedef struct{'+fields+'} Output;\nOutput calculate(void){return (Output){0};}',
                         'struct Answer{x:u32}\nfn compute()->Answer{Answer{x:0}}')
            self.assertEqual(proposals(self.cf, self.rf, self.c, self.r), [])

    def test_trait_generic_receiver_and_nested_impl_refused(self):
        examples = [
            'struct Answer{x:u32}\ntrait Make{fn compute()->Self;} impl Make for Answer{fn compute()->Self{Self{x:0}}}',
            'struct Answer{x:u32}\nimpl Answer{fn compute<T>()->Self{Self{x:0}}}',
            'struct Answer{x:u32}\nimpl Answer{fn compute(&self)->Self{Self{x:0}}}',
            'mod nested{struct Answer{x:u32} impl Answer{fn compute()->Self{Self{x:0}}}}',
        ]
        for rust in examples:
            self.sources('typedef struct{uint32_t x;}Output;\nOutput calculate(void){return (Output){0};}', rust)
            self.assertEqual(proposals(self.cf, self.rf, self.c, self.r), [], self.rf)

    @unittest.skipUnless(HAVE_BACKEND, 'requires clang, Cargo, rustc and cvc5')
    def test_equivalent_inherent_constructor_proves_all_fields(self):
        self.mixed_fixture()
        result = self.check()
        self.assertEqual(result['status'], 'PROVED_SCOPED', result)
        self.assertTrue(result['native_validation']['final_memory_compared'])
        self.assertTrue(result['source_inputs_unchanged'])
        bridge_source = next((self.root/'proof/crate-source/src').glob('operations.rs')).read_text()
        self.assertGreater(bridge_source.index('pub fn __automatch_observe_v09'),
                           len((self.r/'src/operations.rs').read_text()))

    @unittest.skipUnless(HAVE_BACKEND, 'requires clang, Cargo, rustc and cvc5')
    def test_equivalent_free_function_return(self):
        self.mixed_fixture(impl=False)
        result = self.check()
        self.assertEqual(result['status'], 'PROVED_SCOPED', result)

    @unittest.skipUnless(HAVE_BACKEND, 'requires clang, Cargo, rustc and cvc5')
    def test_zero_input_record_difference_replays(self):
        self.sources('typedef struct{int x;int y;bool packed;int page;} Output;\n'
                     'Output calculate(void){return (Output){0,0,false,0};}',
                     'struct Answer{x:i32,y:i32,packed:bool,page:i32}\n'
                     'impl Answer{fn compute()->Self{Self{x:0,y:0,packed:false,page:-1}}}')
        result = self.check()
        self.assertEqual(result['status'], 'DIFFERENT', result)
        witness = result['counterexample']
        self.assertTrue(witness['confirmed'])
        self.assertEqual(witness['difference_kind'], 'memory')
        self.assertEqual(witness['c_observation']['return_bits'], 0)
        self.assertEqual(witness['rust_observation']['return_bits'], 0)
        self.assertEqual(witness['c_observation']['region_bytes'][0][-4:], [0,0,0,0])
        self.assertEqual(witness['rust_observation']['region_bytes'][0][-4:], [255,255,255,255])
        page = next(f for f in witness['returned_record_fields'] if f['c_field'] == 'page')
        self.assertEqual((page['c_value'], page['rust_value'], page['equal']), (0, -1, False))

    @unittest.skipUnless(HAVE_BACKEND, 'requires clang, Cargo, rustc and cvc5')
    def test_signed_arithmetic_ub_remains_unknown(self):
        self.sources('typedef struct{int32_t x;}Output;\n'
                     'Output calculate(int32_t x){return (Output){x+1};}',
                     'struct Answer{x:i32}\nfn compute(x:i32)->Answer{Answer{x:x.wrapping_add(1)}}')
        result = self.check()
        self.assertEqual(result['status'], 'UNKNOWN', result)
        self.assertIn('safety', result.get('reason', ''))

    @unittest.skipUnless(HAVE_BACKEND, 'requires clang, Cargo, rustc and cvc5')
    def test_inactive_module_does_not_prove(self):
        self.mixed_fixture()
        (self.r/'src/lib.rs').write_text('#[cfg(any())] mod operations;\n')
        self.assertEqual(self.check()['status'], 'UNKNOWN')


if __name__ == '__main__':
    unittest.main()
