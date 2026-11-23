import unittest
from automatch.diagnostics import diagnose

class DiagnosisTests(unittest.TestCase):
    def test_repository_failures_have_distinct_categories(self):
        cases={'target not found in selected library module graph':'build_or_configuration',
               'memory obligations unresolved: path budget exceeded':'resource_or_solver_limit',
               'instruction syntax: call void @external()':'unsupported_feature_or_contract',
               'access outside declared allocations: @mutable_global':'unsupported_feature_or_contract'}
        for reason,category in cases.items():
            self.assertEqual(diagnose({'status':'UNKNOWN','reason':reason})['category'],category)

    def test_replayed_difference_keeps_multiple_causes(self):
        result=diagnose({'status':'DIFFERENT','counterexample':{'confirmed':True}})
        self.assertEqual(result['category'],'replayed_candidate_difference')
        self.assertEqual(result['translation_identity'],'unestablished')
