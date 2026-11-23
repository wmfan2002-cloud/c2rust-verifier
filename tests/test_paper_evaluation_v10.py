import copy
import unittest
from automatch.paper_evaluation import assess

class PaperEvaluationTests(unittest.TestCase):
    def report(self, subject='xxhash'):
        def m(v):return {'status':'measured','value':v}
        return {'schema':'chorus.eval.v2','subject':subject,'metrics':{
            'm1_build_success':m({'ok':True}),
            'm4_test_pass':m({'heldout':{'n':178,'pass':178}}),
            'm5_fuzz_divergence':m({'erh_cli_diff':{'n_cases':10,'n_divergences':0,'n_referee_undecided':0,'evidence':{'both_ran':10}}})}}
    def test_all_required_layers(self):
        self.assertEqual(assess(self.report(),'xxhash')['status'],'PASS_OBSERVED_CHECKS')
    def test_friendly_package_verdict_does_not_override_missing_differential(self):
        r=self.report();r['metrics'].pop('m5_fuzz_divergence');r['verdict']={'functional':{'verdict':'pass'}}
        self.assertEqual(assess(r,'xxhash')['status'],'UNKNOWN')
    def test_partial_and_wrong_identity_remain_unknown(self):
        r=self.report();r['partial']={};self.assertEqual(assess(r,'xxhash')['status'],'UNKNOWN')
        self.assertEqual(assess(self.report(),'jq')['status'],'UNKNOWN')
    def test_applicable_metamorphic_required(self):
        r=self.report('bzip2');self.assertEqual(assess(r,'bzip2')['status'],'UNKNOWN')
        r['metrics']['m6_metamorphic_violations']={'status':'measured','value':{'n_sampled':10,'n_violations':0}}
        self.assertEqual(assess(r,'bzip2')['status'],'PASS_OBSERVED_CHECKS')
    def test_empty_invalid_and_unexecuted_counts_refused(self):
        for key,value in [('n_cases',0),('n_cases',True),('n_cases',-1),('n_divergences',11),('n_referee_undecided',1),('evidence',{'both_ran':0})]:
            r=self.report();r['metrics']['m5_fuzz_divergence']['value']['erh_cli_diff'][key]=value
            self.assertEqual(assess(r,'xxhash')['status'],'UNKNOWN')
    def test_actual_failures_are_visible(self):
        r=self.report();r['metrics']['m4_test_pass']['value']['heldout']['pass']=177
        self.assertEqual(assess(r,'xxhash')['status'],'FAIL_OBSERVED_CHECKS')
    def test_wrong_library_driver_is_not_accepted(self):
        self.assertEqual(assess(self.report('libtommath'),'libtommath')['status'],'UNKNOWN')
