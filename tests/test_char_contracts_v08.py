"""Plain-C-char contracts retain all object bits and actual build signedness."""
import copy
import json
import unittest
from unittest.mock import patch

import test_crate_contracts as fixtures
from automatch.char_contracts import adapters, c_shape, contract, plan, proposals, verify
from automatch.extract import extract_pair


class PlainCharContractTests(unittest.TestCase):
    setUp = fixtures.CargoContextTests.setUp

    def sources(self, c, rust):
        (self.c / 'original.c').write_text('#include <stdint.h>\n#include <stdbool.h>\n' + c)
        (self.r / 'src/operations.rs').write_text(rust)
        cs, rs = extract_pair(self.c, self.r)
        self.cf = next(f.to_dict() for f in cs if f.name == 'calculate')
        self.rf = next(f.to_dict() for f in rs if f.name == 'compute')

    def relation(self):
        found = proposals(self.cf, self.rf, limit=12)
        self.assertTrue(found, (self.cf, self.rf))
        return found[0]

    def check(self, label='char', flags=None, relation=None):
        return verify(self.cf, self.rf, relation or self.relation(), self.c, self.r,
                      self.root / label, timeout_s=90, c_flags=flags)

    def test_explicit_contract_has_no_ascii_or_signedness_assumption(self):
        self.sources('int calculate(char x){return (unsigned char)x;}',
                     'fn compute(value:u8)->i32{value as i32}')
        value = contract(self.relation())
        self.assertEqual(value['kind'], 'plain_char_bits')
        self.assertFalse(value['input_representation']['ascii_restriction'])
        self.assertIn('all 256', value['input_representation']['plain_char'])
        self.assertIn('actual C compilation', value['input_representation']['signedness'])
        self.assertEqual(value['memory'], {'policy': 'no_observable_access'})
        self.assertEqual(value['termination']['block_repeat_bound'], 16)

    def test_plan_and_adapters_preserve_both_original_inventories(self):
        self.sources('int calculate(char x){return (unsigned char)x;}',
                     'fn compute(value:i8)->i32{value as u8 as i32}')
        before = copy.deepcopy((self.cf, self.rf))
        relation = self.relation()
        spec = plan(self.cf, self.rf, relation, True)
        self.assertEqual(spec['c_types'], ['u8'])
        self.assertEqual(spec['r_types'], ['i8'])
        ctext, rtext = adapters(self.cf, self.rf, self.c / 'original.c',
                               self.r / 'src/operations.rs', relation, True)
        self.assertIn('CHAR_BIT == 8', ctext)
        self.assertIn('__builtin_memcpy(&char_arg0, &arg0, 1)', ctext)
        self.assertIn('arg0 as i8', rtext)
        self.assertEqual((self.cf, self.rf), before)

    def test_ascii_hex_classifier_proves_all_256_char_representations(self):
        self.sources("int calculate(char x){if(x>='0'&&x<='9')return x-'0';if(x>='A'&&x<='F')return x-'A'+10;if(x>='a'&&x<='f')return x-'a'+10;return -1;}",
                     "fn compute(y:u8)->i32{if y>=b'0'&&y<=b'9'{return (y-b'0')as i32}if y>=b'A'&&y<=b'F'{return (y-b'A')as i32+10}if y>=b'a'&&y<=b'f'{return (y-b'a')as i32+10}-1}")
        result = self.check(flags=['-fsigned-char'])
        self.assertEqual(result['status'], 'PROVED_SCOPED', result)
        self.assertEqual(result['contract']['inputs_in_c_parameter_order'], ['u8'])
        self.assertTrue(result['native_validation']['all_agree'])
        self.assertTrue(result['source_inputs_unchanged'])
        self.assertFalse(result['observation_contract']['input_representation']['ascii_restriction'])

    def test_high_character_bug_is_replayed_without_ascii_restriction(self):
        self.sources('int calculate(char x){return (unsigned char)x>=128?7:0;}',
                     'fn compute(y:u8)->i32{if y>=128{8}else{0}}')
        result = self.check()
        self.assertEqual(result['status'], 'DIFFERENT', result)
        self.assertTrue(result['counterexample']['confirmed'])
        self.assertGreaterEqual(result['counterexample']['input_bits'][0], 128)

    def test_actual_build_flags_control_plain_char_signedness(self):
        self.sources('int calculate(char x){return x<0;}', 'fn compute(y:u8)->i32{0}')
        unsigned = self.check('unsigned-char', flags=['-funsigned-char'])
        signed = self.check('signed-char', flags=['-fsigned-char'])
        self.assertEqual(unsigned['status'], 'PROVED_SCOPED', unsigned)
        self.assertEqual(signed['status'], 'DIFFERENT', signed)
        self.assertTrue(signed['counterexample']['confirmed'])
        self.assertIn('-funsigned-char', unsigned['build_configuration']['c_flags'])
        self.assertIn('-fsigned-char', signed['build_configuration']['c_flags'])

    def test_signed_rust_input_uses_same_char_bits(self):
        self.sources('int calculate(char x){return x;}', 'fn compute(y:i8)->i32{y as i32}')
        result = self.check(flags=['-fsigned-char'])
        self.assertEqual(result['status'], 'PROVED_SCOPED', result)

    def test_char_return_compares_bits_and_zero_argument_function(self):
        self.sources('char calculate(void){return (char)255;}', 'fn compute()->i8{-1}')
        result = self.check()
        self.assertEqual(result['status'], 'PROVED_SCOPED', result)
        self.assertEqual(result['contract']['output'], 'u8')
        self.assertTrue(plan(self.cf, self.rf, self.relation(), True)['char_output'])

    def test_char_input_and_return_compare_complete_byte(self):
        self.sources('char calculate(char x){return x;}', 'fn compute(y:i8)->i8{y}')
        result = self.check(flags=['-funsigned-char'])
        self.assertEqual(result['status'], 'PROVED_SCOPED', result)

    def test_other_scalar_bijection_preserves_exact_kinds(self):
        self.sources('uint32_t calculate(char x,uint32_t delta){return (unsigned char)x+delta;}',
                     'fn compute(delta:u32,y:u8)->u32{(y as u32).wrapping_add(delta)}')
        relation = self.relation()
        spec = plan(self.cf, self.rf, relation, True)
        self.assertEqual(spec['c_types'], ['u8', 'u32'])
        self.assertEqual(spec['permutation'], [1, 0])
        self.assertEqual(self.check(relation=relation)['status'], 'PROVED_SCOPED')

    def test_unicode_bool_pointer_and_nonchar_relations_are_refused(self):
        cases = [('int calculate(char x){return x;}', 'fn compute(y:char)->i32{y as i32}'),
                 ('int calculate(char x){return x;}', 'fn compute(y:bool)->i32{y as i32}'),
                 ('int calculate(char *x){return 0;}', 'fn compute(y:*const u8)->i32{0}'),
                 ('int calculate(signed char x){return x;}', 'fn compute(y:i8)->i32{y as i32}')]
        for c, rust in cases:
            with self.subTest(rust=rust, c=c):
                self.sources(c, rust)
                self.assertEqual(proposals(self.cf, self.rf), [])

    def test_partial_duplicate_extra_clause_and_wrong_kind_are_refused(self):
        self.sources('int calculate(char x,int y){return x+y;}', 'fn compute(a:u8,b:i32)->i32{a as i32+b}')
        relation = self.relation()
        values = []
        bad = copy.deepcopy(relation); bad['scalars'].pop(); values.append(bad)
        bad = copy.deepcopy(relation); bad['scalars'][1] = bad['scalars'][0]; values.append(bad)
        bad = copy.deepcopy(relation); bad['ascii_only'] = True; values.append(bad)
        bad = copy.deepcopy(relation); bad['kind'] = 'scalar'; values.append(bad)
        for value in values:
            with self.subTest(relation=value):
                with self.assertRaises(ValueError):
                    plan(self.cf, self.rf, value, True)
        self.rf['params'][1]['type'] = 'u32'
        self.assertEqual(proposals(self.cf, self.rf), [])

    def test_method_scope_is_not_enabled_by_char_contract(self):
        self.sources('int calculate(char x){return x;}', 'fn compute(y:u8)->i32{y as i32}')
        relation = self.relation()
        self.rf['qualified_name'] = 'Object::compute'
        self.rf['scope_kinds'] = ['impl']
        with self.assertRaisesRegex(ValueError, 'nested or qualified'):
            plan(self.cf, self.rf, relation, True)

    def test_wrapper_dispatches_original_inventories_and_private_obligation(self):
        self.sources('int calculate(char x){return (unsigned char)x;}', 'fn compute(y:u8)->i32{y as i32}')
        relation = self.relation()
        with patch('automatch.verify.verify_pair', return_value={'status': 'UNKNOWN'}) as backend:
            verify(self.cf, self.rf, relation, self.c, self.r, self.root / 'mock')
        args, kwargs = backend.call_args
        self.assertIs(args[0], self.cf)
        self.assertIs(args[1], self.rf)
        self.assertTrue(kwargs['_char_obligation'])

    def test_stale_source_hash_remains_unknown(self):
        self.sources('int calculate(char x){return (unsigned char)x;}', 'fn compute(y:u8)->i32{y as i32}')
        relation = self.relation()
        (self.c / 'original.c').write_text('int calculate(char x){return 99;}')
        result = self.check(relation=relation)
        self.assertEqual(result['status'], 'UNKNOWN', result)
        self.assertIn('stale', result['reason'])

    def test_unsupported_nonchar_alias_is_not_silently_retyped(self):
        self.sources('int calculate(char x,int y){return x+y;}', 'fn compute(a:u8,b:i32)->i32{a as i32+b}')
        relation = self.relation()
        self.cf['params'][1]['type'] = 'void *'
        self.cf['params'][1]['desugared_type'] = ''
        with self.assertRaises(ValueError):
            plan(self.cf, self.rf, relation, True)


if __name__ == '__main__':
    unittest.main()
