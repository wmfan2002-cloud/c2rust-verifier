"""Negative controls on the independently rebuilt, full-domain C arithmetic failures."""
import copy
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest

from automatch.checked_numeric import boundary_diagnosis
from automatch.diagnostics import diagnose

BASE = Path(os.environ.get('VERIFIER_EVIDENCE',
    Path(__file__).resolve().parents[2]/'dev_relational')).resolve().parent


class NumericEvidenceChecks(unittest.TestCase):
    def fixtures(self):
        rows = BASE/'dev_v19/semver/run1/rows.json'
        if not rows.is_file():
            self.skipTest('requires full-domain numeric verification evidence under dev_v19')
        cases = []
        for row in json.loads(rows.read_bytes()):
            p = BASE / row['result']
            cases.append((json.loads(p.read_bytes()),p.parent))
        self.assertEqual(len(cases),3)
        return cases

    def test_exact_or_unchecked_boundaries_stay_unknown(self):
        for result,source in self.fixtures():
            prior = copy.deepcopy(result)
            info = diagnose(result,source)
            self.assertEqual(info['category'],'contract_safety_or_termination_unestablished')
            self.assertEqual(result,prior)
            self.assertEqual(result['status'],'UNKNOWN')
            evidence = info['signed_boundary']
            self.assertEqual(evidence['input_value'],2**31-1)
            if importlib.util.find_spec('z3'):
                self.assertEqual(info['detail'],'signed_field_boundary_verified')
                self.assertEqual(evidence['independent_replay']['failure_xor_boundary'],'unsat')
            else:
                self.assertEqual(info['detail'],'signed_field_boundary_candidate')

    def test_malformed_and_restricted_do_not_pass(self):
        result,source = self.fixtures()[0]
        self.assertIsNone(boundary_diagnosis(dict(result,status='PROVED_SCOPED'),source))
        self.assertIsNone(boundary_diagnosis(dict(result,source_inputs_unchanged=False),source))
        for extra in [dict(cutoff_paths=1),dict(c_safe=True),dict(rust_safe=False),
                      dict(unsafe_input_bits=[0]*20),dict(unsafe_input_bits=[])]:
            obj = dict(result,solver=dict(result['solver'],**extra))
            self.assertIsNone(boundary_diagnosis(obj,source))
        result['candidate']['argument_mapping']['byte_constraints']=[dict(kind='signed_int_range')]
        self.assertIsNone(boundary_diagnosis(result,source))

    def test_changed_obligation_never_claims_exact_failure_set(self):
        result,source = self.fixtures()[0]
        with tempfile.TemporaryDirectory() as work:
            work=Path(work)
            (work/'adapter.c').write_bytes((source/'adapter.c').read_bytes())
            text=(source/'memory-safety.smt2').read_text()
            for mutation in (text.replace('(check-sat)','(assert false)\n(check-sat)'),
                             text.split('(assert ')[0]+'(assert true)\n(check-sat)',
                             text.replace('(check-sat)','(reset)\n(check-sat)')):
                self.assertNotEqual(text,mutation)
                (work/'memory-safety.smt2').write_text(mutation)
                self.assertEqual(diagnose(result,work)['detail'],'signed_field_boundary_candidate')

