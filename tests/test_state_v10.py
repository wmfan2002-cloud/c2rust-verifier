import unittest
import test_records as fixtures
from automatch.state_records import proposals
from automatch.verify import verify_pair

class StateTests(unittest.TestCase):
    setUp=fixtures.RecordVerificationTests.setUp
    sources=fixtures.RecordVerificationTests.sources
    check=fixtures.RecordVerificationTests.check
    def mappings(self):return proposals(self.cf,self.rf,self.c,self.r,limit=6)
    def test_nested_array_multiple_objects_and_mutable_receiver(self):
        self.sources('typedef struct{uint32_t a[2];}State; uint32_t calculate(State *a,const State *b){a->a[1]^=b->a[0];return a->a[1];}',
                     'struct State{a:[u32;2]} impl State{fn compute(&mut self,b:&State)->u32{self.a[1]^=b.a[0];self.a[1]}}')
        result=self.check(name='nested')
        self.assertEqual(result['status'],'PROVED_SCOPED',result.get('reason'))
        self.assertEqual(result['observation_contract']['memory']['aliasing'],'source objects are disjoint; overlapping aliases excluded')
    def test_nan_sensitive_comparison_is_replayed(self):
        self.sources('struct A{double min;double max;}; int calculate(const struct A *a,const struct A *b){return !(a->min>b->max || a->max<b->min);}',
                     'struct B{min:f64,max:f64} fn compute(a:&B,b:&B)->bool{a.min<=b.max && a.max>=b.min}')
        result=self.check(name='nan')
        self.assertEqual(result['status'],'DIFFERENT',result.get('reason'))
        self.assertTrue(result['counterexample']['confirmed'])
    def test_nested_final_state_mismatch(self):
        self.sources('struct A{uint32_t x[2];}; int calculate(struct A *a){a->x[1]=7;return 0;}',
                     'struct B{x:[u32;2]} fn compute(a:&mut B)->i32{a.x[1]=8;0}')
        result=self.check(name='state-diff');self.assertEqual(result['status'],'DIFFERENT',result.get('reason'))
        self.assertEqual(result['counterexample']['difference_kind'],'memory')
    def test_void_pointer_typedef_scalar_to_ordering(self):
        self.sources('#include <stddef.h>\nint calculate(const void *a,const void *b){size_t x=*(const size_t*)a,y=*(const size_t*)b;return (x>y)-(x<y);}',
                     'fn compute(a:&usize,b:&usize)->std::cmp::Ordering{a.cmp(b)}')
        result=self.check(name='scalar-ordering')
        self.assertEqual(result['status'],'PROVED_SCOPED',result.get('reason'))
    def test_forged_omitted_field_refused(self):
        self.sources('struct A{uint32_t x[2];}; int calculate(struct A *a){a->x[1]=7;return 0;}',
                     'struct B{x:[u32;2]} fn compute(a:&mut B)->i32{a.x[1]=8;0}')
        rel=self.mappings()[0];rel['records'][0]['fields'].pop()
        result=verify_pair(self.cf,self.rf,rel,self.c,self.r,self.root/'forged',timeout_s=90)
        self.assertEqual(result['status'],'UNKNOWN')
