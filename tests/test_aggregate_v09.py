import copy
import unittest
import test_record_returns_v08 as fixtures
from automatch.record_returns import proposals,validate_sources


class AggregateTests(unittest.TestCase):
    setUp=fixtures.RecordReturnTests.setUp
    sources=fixtures.RecordReturnTests.sources
    mapping=fixtures.RecordReturnTests.mapping
    check=fixtures.RecordReturnTests.check
    def test_named_nested_struct_and_fixed_array_observations(self):
        self.sources('typedef struct{uint32_t n;uint16_t a[2];}Inner; typedef struct{Inner inner;bool yes;}Output;\n'
                     'Output calculate(uint32_t x){Output v={{x,{3,7}},x==0};return v;}',
                     'struct Inner{a:[u16;2],n:u32} struct Answer{yes:bool,inner:Inner}\n'
                     'fn compute(x:u32)->Answer{Answer{yes:x==0,inner:Inner{a:[3,7],n:x}}}')
        relation=self.mapping()
        self.assertEqual([f['name'] for f in relation['c_record']['fields']],['inner.n','inner.a[0]','inner.a[1]','yes'])
        self.assertEqual(self.check(relation)['status'],'PROVED_SCOPED')
        forged=copy.deepcopy(relation);forged['c_record']['fields'].pop();forged['rust_record']['fields']=[f for f in forged['rust_record']['fields'] if f['name']!='yes'];forged['fields']=[f for f in forged['fields'] if f['c_field']!='yes']
        with self.assertRaisesRegex(ValueError,'stale or incomplete'):validate_sources(self.cf,self.rf,forged,self.c,self.r)

    def test_difference_in_nested_array_leaf_is_replayed(self):
        self.sources('typedef struct{uint16_t a[2];}Output; Output calculate(void){return (Output){{3,7}};}',
                     'struct Answer{a:[u16;2]} fn compute()->Answer{Answer{a:[3,8]}}')
        result=self.check();self.assertEqual(result['status'],'DIFFERENT',result)
        self.assertTrue(result['counterexample']['confirmed'])
        self.assertTrue(any(f['c_field']=='a[1]' and not f['equal'] for f in result['counterexample']['returned_record_fields']))
