"""Negative controls on real compiled proof artifacts. Set VERIFIER_EVIDENCE for a relocated archive."""
import json
import os
from pathlib import Path
import re
import tempfile
import time
import unittest

from automatch import descent_ir, scan_ir, inductive_heap
from automatch.verify import verify_pair
from automatch.vendor import vector_growth

ROOT = Path(os.environ.get('VERIFIER_EVIDENCE', Path(__file__).resolve().parents[2] / 'dev_relational'))


class InductionControls(unittest.TestCase):
    def fixture(self, kind):
        index = ROOT / 'checked/index.json'
        if not index.exists():
            self.skipTest('compiled repository evidence unavailable')
        for row in json.loads(index.read_text()):
            if row['status'] != 'PROVED_SCOPED':
                continue
            d = index.parent / row['repo'] / Path(row['file']).parent.name
            v = json.loads((d / 'result.json').read_text())
            if v['candidate']['argument_mapping']['form'] == kind:
                return d, v
        self.fail('missing positive control for ' + kind)

    def mutant(self, kind, regex, replacement, why):
        d, v = self.fixture(kind)
        m = v['candidate']['argument_mapping']
        c = v['candidate']['c']
        ci = (d / 'c.ll').read_text()
        ri = (d / 'rust.ll').read_text()
        start = ri.index('@automatch_entry(')
        end = ri.index('\n}', start)
        body, n = re.subn(regex, replacement, ri[start:end], count=1)
        self.assertEqual(n, 1)
        checker = descent_ir if kind == 'ordered_descent' else scan_ir
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaisesRegex(ValueError, why):
                checker.discharge(ci, ri[:start]+body+ri[end:], c['name'], m,
                    v['observation_contract']['layout_fields'], Path(td), time.monotonic()+10)

    def test_negative_constant_in_assume(self):
        self.mutant('last_prefix', 'start:\n', 'start:\n  %auditcmp = icmp ne i32 %t, -1\n  tail call void @llvm.assume(i1 %auditcmp)\n', 'memory-safety returned sat')

    def test_overstated_readable_extent(self):
        self.mutant('first_equal', r'dereferenceable\(96\)', 'dereferenceable(32768)', 'unjustified dereferenceable extent')

    def test_overaligned_comparator(self):
        self.mutant('first_equal', r'@memcmp\(ptr nonnull', '@memcmp(ptr nonnull align 256', 'unjustified comparator')

    def test_step_must_reestablish_counter(self):
        self.mutant('last_prefix', r'(add nuw nsw i64 %[-\w.]+, )1\b', r'\g<1>2',
                    'memory-safety returned sat')

    def test_first_result_requires_correct_predicate(self):
        self.mutant('first_equal', r'icmp eq i32', 'icmp ne i32', 'query returned sat')

    def test_tree_write_is_rejected(self):
        self.mutant('ordered_descent', 'start:\n', 'start:\n  store i8 0, ptr %t, align 1\n',
                    'unrecognized LLVM')

    def test_missing_alignment_proof(self):
        self.mutant('last_prefix', r'(load i64, ptr %[-\w.]+, align )8', r'\g<1>16', 'load alignment')

    def test_assumption_not_silently_dropped(self):
        self.mutant('first_equal', r'(load i64, ptr %[-\w.]+, align 8)', r'\1, !range !88',
                    'unsupported metadata')

    def test_untrusted_mapping_and_explicit_contract(self):
        for kind in ['ordered_descent','first_equal','last_prefix']:
            _, v = self.fixture(kind)
            c,r,m = (v['candidate'][k] for k in ('c','rust','argument_mapping'))
            self.assertIn(m,inductive_heap.proposals(c,r))
            with tempfile.TemporaryDirectory() as td:
                root = Path(td)
                result = verify_pair(c,r,dict(m,ignore_memory=True),root,root,root/'bad')
                self.assertEqual(result['status'],'UNKNOWN')
                self.assertIn('untrusted',result['reason'])
                result = verify_pair(c,r,m,root,root,root/'explicit',contract={'observe':'all'})
                self.assertEqual(result['status'],'UNKNOWN')
                self.assertIn('explicit contract',result['reason'])


class TextViewChecks(unittest.TestCase):
    def fixture(self):
        p=ROOT/'views/index.json'
        if not p.exists():
            self.skipTest('counted view evidence unavailable')
        row,=json.loads(p.read_text())
        return json.loads((p.parent/row['repo']/Path(row['file']).parent.name/'result.json').read_text())

    def test_complete_domain_required(self):
        from automatch import enum_context
        v=self.fixture()
        m=v['candidate']['argument_mapping']
        self.assertEqual([t['n'] for t in enum_context.topologies(m)], list(range(5)))
        self.assertEqual(v['counterexample']['initial_region_bytes'][0], [0])
        with self.assertRaises(ValueError):
            enum_context.adapters({}, {}, '', '', m, {'label':'view_length_5','n':5}, True)

    def test_patch_requires_replayed_return_and_inferred_view(self):
        from automatch.repair import patches
        v=self.fixture()
        r=v['candidate']['rust']
        m=v['candidate']['argument_mapping']
        w=v['counterexample']
        text=(ROOT/'repairs/cwalk'/r['file']).read_text()
        def proposed(witness,relation):
            return [d['kind'] for _,d in patches(r,text,witness,1,relation=relation)]
        self.assertEqual(proposed(w,m), ['counted_prefix'])
        self.assertNotIn('counted_prefix',proposed(dict(w,confirmed=False),m))
        self.assertNotIn('counted_prefix',proposed(w,None))

    def test_missing_context_does_not_suppress_witness(self):
        p=ROOT/'growth1/index.json'
        if not p.exists():
            self.skipTest('context witness unavailable')
        row,=[x for x in json.loads(p.read_text()) if x['status']=='DIFFERENT']
        v=json.loads((p.parent/row['repo']/row['c']/'result.json').read_text())
        witness=v['counterexample']
        self.assertTrue(witness['confirmed'])
        self.assertNotEqual(witness['c_observation']['return_bits'],witness['rust_observation']['return_bits'])


class VectorChecks(unittest.TestCase):
    def test_symbols_alone_never_enable_model(self):
        self.assertFalse(vector_growth.recognized('', '_RNvMs4_NtCxyz_5alloc7raw_vecINtB5_6RawVecTjjEE8grow_oneCz_1a'))

    def test_changed_growth_is_rejected(self):
        p = ROOT / 'probes/closed.ll'
        if not p.exists():
            self.skipTest('compiler ABI probe unavailable')
        ir = p.read_text()
        symbol, = re.findall(r'^define internal fastcc void @([-\w.]+grow_one\w*)\(', ir,re.M)
        self.assertTrue(vector_growth.recognized(ir,symbol))
        for a,b in [('shl i64 %cap, 4','shl i64 %cap, 3'),('i64 4)','i64 2)'),
                    ('store ptr %v.0','store ptr null'),('align 8','align 16'),
                    ('i64 0, -9223372036854775808','i64 1, -9223372036854775808')]:
            self.assertIn(a,ir)
            self.assertFalse(vector_growth.recognized(ir.replace(a,b),symbol),a)


if __name__=='__main__':
    unittest.main()
