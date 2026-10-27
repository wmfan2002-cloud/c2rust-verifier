"""Logical record contracts across independently declared C and Rust layouts."""
import copy
from pathlib import Path
import unittest
import test_crate_contracts as fixtures
from automatch.extract import extract_pair
from automatch.records import c_shape, proposals, plan, validate_sources
from automatch.verify import verify_pair


class RecordVerificationTests(unittest.TestCase):
    setUp = fixtures.CargoContextTests.setUp

    def sources(self, c, rust):
        (self.c/'original.c').write_text('#include <stdint.h>\n#include <stddef.h>\n' + c)
        (self.r/'src/operations.rs').write_text(rust)
        cs, rs = extract_pair(self.c, self.r)
        self.cf = next(f.to_dict() for f in cs if f.name == 'calculate')
        self.rf = next(f.to_dict() for f in rs if f.name == 'compute')

    def mappings(self):
        return proposals(self.cf, self.rf, self.c, self.r, limit=16)

    def check(self, mapping=None, name='record'):
        maps = self.mappings()
        self.assertTrue(maps, (self.cf, self.rf))
        return verify_pair(self.cf, self.rf, mapping or maps[0], self.c, self.r, self.root/name, timeout_s=120)

    def test_reordered_fields_different_integer_widths(self):
        self.sources('struct State{uint32_t count;uint8_t flags;};\nuint32_t calculate(struct State *p,uint32_t x){p->count+=x;p->flags^=3;return p->count;}',
                     'struct State{flags:u8,count:u32}\nfn compute(q:&mut State,k:u32)->u32{q.count=q.count.wrapping_add(k);q.flags^=3;q.count}')
        result = self.check()
        self.assertEqual(result['status'], 'PROVED_SCOPED', result)
        self.assertTrue(result['native_validation']['final_memory_compared'])
        self.assertEqual(result['observation_contract']['observations'], ['return', 'all_final_logical_integer_fields'])

    def test_renamed_same_width_fields_require_verified_bijection(self):
        self.sources('typedef struct{uint32_t left;uint32_t right;} Pair;\nuint32_t calculate(Pair *p){p->left^=7;p->right^=13;return p->left;}',
                     'struct Other{beta:u32,alpha:u32}\nfn compute(q:&mut Other)->u32{q.alpha^=7;q.beta^=13;q.alpha}')
        maps = self.mappings()
        self.assertEqual(len(maps), 2)
        good = next(m for m in maps if m['fields'][0]['rust_field'] == 'alpha')
        bad = next(m for m in maps if m['fields'][0]['rust_field'] == 'beta')
        self.assertEqual(self.check(good, 'good')['status'], 'PROVED_SCOPED')
        self.assertEqual(self.check(bad, 'bad')['status'], 'DIFFERENT')

    def test_final_state_difference_with_equal_return(self):
        self.sources('struct State{uint32_t count;};\nuint8_t calculate(struct State *p){p->count=7;return 0;}',
                     'struct Other{value:u32}\nfn compute(q:&mut Other)->u8{q.value=8;0}')
        result = self.check()
        self.assertEqual(result['status'], 'DIFFERENT', result)
        witness = result['counterexample']
        self.assertTrue(witness['confirmed'])
        self.assertEqual(witness['difference_kind'], 'memory')
        self.assertEqual(witness['c_observation']['return_bits'], witness['rust_observation']['return_bits'])

    def test_readonly_signed_fields_and_void(self):
        self.sources('struct State{int16_t low;int32_t high;};\nint32_t calculate(const struct State *p){return p->low;}',
                     'struct Other{renamed:i16,spare:i32}\nfn compute(q:&Other)->i32{q.renamed as i32}')
        self.assertEqual(self.check()['status'], 'PROVED_SCOPED')
        self.sources('struct State{uint64_t value;};\nvoid calculate(struct State *p){p->value^=91;}',
                     'struct Other{payload:u64}\nfn compute(q:&mut Other){q.payload^=91;}')
        self.assertEqual(self.check(name='void')['status'], 'PROVED_SCOPED')

    def test_shared_rust_reference_cannot_hide_c_mutation(self):
        self.sources('struct State{uint32_t value;};\nuint8_t calculate(struct State *p){p->value=7;return 0;}',
                     'struct Other{payload:u32}\nfn compute(q:&Other)->u8{0}')
        self.assertEqual(self.check()['status'], 'DIFFERENT')

    def test_extra_scalar_bijection_and_conditional_memory(self):
        self.sources('struct State{uint8_t value;};\nvoid calculate(struct State *p,uint8_t x,uint32_t y){if(y)p->value^=x;}',
                     'struct Other{payload:u8}\nfn compute(y:u32,q:&mut Other,x:u8){if y!=0{q.payload^=x;}}')
        self.assertEqual(self.check()['status'], 'PROVED_SCOPED')

    def test_nested_pointer_union_array_and_bitfield_refused(self):
        for fields in ['uint8_t *data;', 'union {uint32_t x;uint8_t y;} data;', 'uint32_t data[2];', 'uint32_t data:3;']:
            self.sources('struct State{'+fields+'};\nvoid calculate(struct State *p){}',
                         'struct Other{payload:u32}\nfn compute(q:&mut Other){}')
            self.assertTrue(c_shape(self.cf))
            self.assertEqual(self.mappings(), [])

    def test_padding_observation_and_pointer_escape_refused(self):
        for body in ['return sizeof(*p);', 'return ((uint8_t*)p)[0];', 'return helper(p);', 'return helper(&p->value);']:
            self.sources('struct State{uint32_t value;};\nstatic uint32_t helper(void *p){return 0;}\nuint32_t calculate(struct State *p){'+body+'}',
                         'struct Other{payload:u32}\nfn compute(q:&Other)->u32{q.payload}')
            self.assertEqual(self.mappings(), [])

    def test_partial_fields_forged_contract_refused(self):
        self.sources('struct State{uint32_t a;uint32_t b;};\nuint32_t calculate(struct State *p){return p->a;}',
                     'struct Other{x:u32,y:u32}\nfn compute(q:&Other)->u32{q.x}')
        mapping = self.mappings()[0]
        mapping['c_record']['fields'].pop()
        mapping['rust_record']['fields'].pop()
        mapping['fields'].pop()
        # It is internally well formed but does not cover the actual declarations.
        plan(self.cf, self.rf, mapping, True)
        with self.assertRaisesRegex(ValueError, 'stale or incomplete'):
            validate_sources(self.cf, self.rf, mapping, self.c, self.r)
        self.assertEqual(self.check(mapping)['status'], 'UNKNOWN')

    def test_mapping_must_cover_fields_bijectively(self):
        self.sources('struct State{uint32_t a;uint32_t b;};\nuint32_t calculate(struct State *p){return p->a;}',
                     'struct Other{x:u32,y:u32}\nfn compute(q:&Other)->u32{q.x}')
        mapping = self.mappings()[0]
        mapping['fields'][1]['rust_field'] = mapping['fields'][0]['rust_field']
        with self.assertRaisesRegex(ValueError, 'bijectively'):
            plan(self.cf, self.rf, mapping, True)

    def test_field_overflow_is_unknown(self):
        self.sources('struct State{int32_t value;};\nint32_t calculate(struct State *p){p->value++;return p->value;}',
                     'struct Other{payload:i32}\nfn compute(q:&mut Other)->i32{q.payload+=1;q.payload}')
        self.assertEqual(self.check()['status'], 'UNKNOWN')

    def test_inactive_crate_module_is_unknown(self):
        self.sources('struct State{uint32_t value;};\nuint32_t calculate(const struct State *p){return p->value;}',
                     'struct Other{payload:u32}\nfn compute(q:&Other)->u32{q.payload}')
        (self.r/'src/lib.rs').write_text('#[cfg(feature="changed")] mod operations;')
        self.assertEqual(self.check()['status'], 'UNKNOWN')
