import copy
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest
from automatch.diagnostics import coverage,function_resolution
from automatch.state_records import proposals
import test_records as fixtures
import test_crate_contracts as cargo_fixtures

class CustomCrateRoot(unittest.TestCase):
    setUp=cargo_fixtures.CargoContextTests.setUp
    verify=cargo_fixtures.CargoContextTests.verify
    def test_custom_root_preserves_modules_dependencies_and_features(self):
        (self.r/'src/lib.rs').rename(self.r/'src/root.rs')
        manifest=self.r/'Cargo.toml';manifest.write_text(manifest.read_text()+'\n[lib]\npath="src/root.rs"\n')
        good=self.verify('custom-root')
        self.assertEqual(good['status'],'PROVED_SCOPED',good.get('reason'))
        changed=self.verify('custom-feature',{'features':['changed']})
        self.assertEqual(changed['status'],'DIFFERENT',changed.get('reason'))
        self.assertTrue(changed['counterexample']['confirmed'])

class StageAccounting(unittest.TestCase):
    def test_original_rules_required_for_missing_header_trigger(self):
        from automatch.prepare import missing_local_headers
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);(root/'file.c').write_text('#include "generated.h"\n#include <stdio.h>\n')
            self.assertEqual(missing_local_headers(root),[])
            (root/'Makefile').write_text('all:\n\ttouch generated.h\n')
            self.assertEqual(missing_local_headers(root),[{'source':'file.c','header':'generated.h'}])
            (root/'generated.h').write_text('');self.assertEqual(missing_local_headers(root),[])
    def row(self):return {'c_entry':'c:one','c_name':'one','status':'UNKNOWN','attempts':[],'candidates':[{'rust_id':'r:one'}]}
    def test_unattempted_is_not_a_solver_failure(self):
        row=self.row();self.assertEqual(function_resolution(row)['stage'],'relation_generation')
        row['rejected_relations']=[{'reason':'unsupported pointer state','stage':'typed_relation_preflight'}]
        self.assertEqual(function_resolution(row)['stage'],'relation_preflight')
        row['reason']='Explicit verification budget exhausted';self.assertEqual(function_resolution(row)['stage'],'not_scheduled')
    def test_candidate_and_function_denominators_are_distinct(self):
        one=self.row();one['status']='PROVED_SCOPED_CANDIDATE'
        one['attempts']=[{'verification':{'status':'PROVED_SCOPED'}},{'verification':{'status':'DIFFERENT','counterexample':{'confirmed':True}}}]
        two=self.row();two['c_entry']='c:two'
        result=coverage([one,two],[])
        self.assertEqual((result['functions_in_inventory'],result['functions_attempted'],result['functions_with_scoped_candidate_proof']),(2,1,1))
        self.assertEqual((result['candidate_checks_attempted'],result['candidate_checks_proved']),(2,1))
        self.assertEqual(result['functions'][0]['resolution']['stage'],'scoped_proof')
        self.assertEqual(result['diagnosis_counts']['replayed_candidate_difference'],1)

class NestedFieldSearch(unittest.TestCase):
    setUp=fixtures.RecordVerificationTests.setUp
    sources=fixtures.RecordVerificationTests.sources
    check=fixtures.RecordVerificationTests.check
    def mappings(self):return proposals(self.cf,self.rf,self.c,self.r,limit=6)
    def test_nonfirst_nested_mapping_requires_proof(self):
        self.sources('struct A{uint32_t values[2];}; uint32_t calculate(struct A *a){a->values[0]^=7;a->values[1]^=13;return a->values[0];}',
                     'struct B{values:[u32;2]} impl B{fn compute(&mut self)->u32{self.values[1]^=7;self.values[0]^=13;self.values[1]}}')
        maps=self.mappings();self.assertGreaterEqual(len(maps),2)
        self.assertEqual(self.check(maps[0],'first')['status'],'DIFFERENT')
        self.assertEqual(self.check(maps[1],'alternative')['status'],'PROVED_SCOPED')
    def test_heap_shape_rejection_has_field_path(self):
        self.sources('struct A{uint32_t *values;}; uint32_t calculate(struct A *a){return a->values[0];}',
                     'struct B{values:Vec<u32>} impl B{fn compute(&self)->u32{self.values[0]}}')
        reasons=[];self.assertEqual(proposals(self.cf,self.rf,self.c,self.r,diagnostics=reasons),[])
        self.assertIn('struct A.values',reasons[0]['reason']);self.assertIn('pointee/alias/lifetime',reasons[0]['reason'])
    def test_nullable_pointer_presence_contract_and_guards(self):
        self.sources('struct Node{struct Node *left;struct Node *right;uint32_t idx;}; int calculate(const struct Node *n){return n->left==0 && n->right==0;}',
                     'struct RNode{left:Option<usize>,right:Option<usize>,idx:u32} impl RNode{fn compute(&self)->bool{self.left.is_none()&&self.right.is_none()}}')
        maps=self.mappings();self.assertTrue(maps)
        proved=self.check(maps[0],'nullable-leaf')
        self.assertEqual(proved['status'],'PROVED_SCOPED',proved.get('reason'))
        self.assertIn('nullable_pointer_fields',proved['observation_contract'])
        self.sources('struct Node{struct Node *left;struct Node *right;uint32_t idx;}; int calculate(const struct Node *n){return n->left!=0 && n->left->idx==0;}',
                     'struct RNode{left:Option<usize>,right:Option<usize>,idx:u32} impl RNode{fn compute(&self)->bool{self.left.is_some()}}')
        deref=self.check(self.mappings()[0],'nullable-deref')
        self.assertEqual(deref['status'],'UNKNOWN')

class PairedComparison(unittest.TestCase):
    def setUp(self):
        scripts=Path(__file__).resolve().parents[1]/'scripts';sys.path.insert(0,str(scripts))
        self.addCleanup(lambda:sys.path.remove(str(scripts)))
        spec=importlib.util.spec_from_file_location('paired_v11',scripts/'paired_repair_v11.py');self.mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(self.mod)
        self.temp=tempfile.TemporaryDirectory();self.addCleanup(self.temp.cleanup);self.root=Path(self.temp.name)
    def records(self):
        a={'arm':'offline','manifest_sha256':'fixed','runtime_sha256':{'code':'fixed'},'budget':{'wall_seconds':600},'acceptance_gates':['proof','tests'],
           'run_status':'COMPLETED','independent_evaluation':False,'cases':[{'id':'a','accepted':False,'execution':{'wall_seconds':1}}]}
        b=copy.deepcopy(a);b['arm']='deepseek';b['cases'][0]['accepted']=True
        b['cases'][0]['outcome']={'result':{'patches':[{'status':'ACCEPTED_CANDIDATE_PATCH','edit':{'kind':'integer_literal'}}]}}
        return a,b
    def compare(self,a,b):
        x=self.root/'a.json';y=self.root/'b.json';x.write_text(json.dumps(a));y.write_text(json.dumps(b));return self.mod.compare(x,y)
    def test_unequal_budget_refused(self):
        a,b=self.records();b['budget']['wall_seconds']=1200
        with self.assertRaisesRegex(ValueError,'unpaired'):self.compare(a,b)
    def test_fallback_and_development_not_labeled_independent(self):
        a,b=self.records();result=self.compare(a,b)
        self.assertFalse(result['independent_evaluation']);self.assertEqual(result['cases'][0]['assisted_patch_kinds'],['integer_literal'])
