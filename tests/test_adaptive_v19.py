import json
import os
from pathlib import Path
import tempfile
import time
import unittest
from automatch.adaptive import role_conflict, route
from automatch.correspondence import decision
from automatch.advisory import validate_shape
from automatch.relational_chc import validate_product
from automatch.vendor.verify_ir import Unsupported


class AdaptiveTests(unittest.TestCase):
    def test_match_abstention(self):
        self.assertEqual(role_conflict('codec_encode','decodeChunk'),['encode','decode'])
        self.assertIsNone(role_conflict('get_encoding','decode'))
        self.assertEqual(decision([dict(rust_id='x',score=.99,role_conflict=['push','pop'])])['status'],'ABSTAIN')

    def test_classification(self):
        row=dict(attempts=[dict(verification={'reason':'clang build failed'})])
        self.assertEqual(route({},row)['observed'],'build')
        self.assertEqual(route({},dict(witness=True))['observed'],'candidate_difference')
        self.assertEqual(route(dict(callees=['malloc']),{})['suggested_strategy'],'allocation_and_ownership')

    def test_attempt_under_budget_message(self):
        row=dict(reason='No supported verified candidate within the search/build budgets',
                 attempts=[dict(verification=dict(topology_results=[dict(reason='loop_bound_cutoff')]))])
        self.assertEqual(route({},row)['observed'],'loop_bound')

    def test_closed_language(self):
        with self.assertRaises(ValueError):
            validate_shape({'scan':{'mapping':['(assert false)']}})

    def test_product_mutation(self):
        assets=Path(os.environ.get('VERIFIER_EVIDENCE',Path(__file__).resolve().parents[2]/'dev_relational')).parent/'dev_v19'
        f=assets/'products1/btree_max/induction.json'
        if not f.exists():self.skipTest('compiled evidence unavailable')
        try:import z3
        except ImportError:self.skipTest('portfolio dependency unavailable')
        trace=json.loads(f.read_text())
        sug=json.loads((assets/'untrusted-proposal.json').read_text())['proposals']
        with tempfile.TemporaryDirectory() as d:
            result=validate_product(trace,'ordered_descent',Path(d)/'valid',time.monotonic()+20,sug)
            self.assertIn('unchanged_rank',result['advisory_rejected'])
            trace['traces']['step_internal'][1]['results'][0][2]='(+ 1 n)'
            with self.assertRaises((Unsupported,ValueError)):
                validate_product(trace,'ordered_descent',Path(d)/'mutated',time.monotonic()+20,sug)

