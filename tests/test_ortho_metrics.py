import unittest
from scripts.audit_ortho_metrics import aggregate


def row(name, built, passed, failed, safety='100'):
    return dict(project=name, compile_pass=str(built), OKs=str(passed), Fails=str(failed),
                safe_api_ratio_pct='100', safe_code_ratio_pct=safety, clippy_warnings='0')


class MetricsTests(unittest.TestCase):
    def test_failed_builds_remain_in_project_denominator(self):
        result = aggregate([row('a',1,3,0), row('b',0,-1,-1)])
        self.assertEqual(result['build_rate_pct'],50)
        self.assertEqual(result['strict_test_rate_pct'],50)
        self.assertEqual(result['case_pass_rate_pct'],100)

    def test_safety_population_and_clipping_are_explicit(self):
        result=aggregate([row('a',1,1,0,'80'),row('b',1,0,1,'-20'),row('c',0,-1,-1,'100')])
        self.assertEqual(result['build_passing_mean_safe_code_pct'],30)
        self.assertEqual(result['build_passing_mean_safe_code_clipped_pct'],40)

    def test_duplicate_projects_and_partial_counts_rejected(self):
        with self.assertRaises(ValueError): aggregate([row('a',1,1,0)]*2)
        with self.assertRaises(ValueError): aggregate([row('a',1,1,'')])
