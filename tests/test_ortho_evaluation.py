import unittest
from automatch.ortho_evaluation import classify_blackbox


class OrthoEvidenceTests(unittest.TestCase):
    def test_link_failure_counted_as_scenario(self):
        row = dict(layer='L2', c_built='True', rust_built='True', scenarios_tested='1',
                   scenarios_passed='0', behavior_equivalent='False', rust_exitcode='', c_exitcode='')
        self.assertEqual(classify_blackbox(row)[0], 'UNKNOWN')
        row.update(rust_exitcode='1', c_exitcode='0')
        self.assertEqual(classify_blackbox(row)[0], 'TEST_FAILURE')

    def test_last_success_does_not_adjudicate_earlier_failed_link(self):
        row = dict(layer='L2', c_built='True', rust_built='True', scenarios_tested='2',
                   scenarios_passed='1', behavior_equivalent='False', rust_exitcode='0', c_exitcode='0')
        self.assertEqual(classify_blackbox(row)[0], 'UNKNOWN')

    def test_test_only_evidence(self):
        row = dict(layer='L1', c_built='True', rust_built='True', scenarios_tested='2',
                   scenarios_passed='2', behavior_equivalent='True', rust_exitcode='0', c_exitcode='0')
        self.assertEqual(classify_blackbox(row)[0], 'TESTS_AGREE')
        row.update(scenarios_passed='1', behavior_equivalent='False', stdout_match='False')
        self.assertEqual(classify_blackbox(row)[0], 'TEST_DIFFERENCE')
