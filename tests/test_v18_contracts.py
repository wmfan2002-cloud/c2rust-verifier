"""Regression controls for scoped contract generation and memory observations."""
import json
import os
from pathlib import Path
import unittest

from automatch import bit_writer, borrowed_slice, record_pool, view_state, composite_contracts
from automatch.finite_contracts import validate_sources


class ObservationTests(unittest.TestCase):
    def test_pending_window_complete(self):
        cases = bit_writer.topologies({})
        self.assertEqual([(c['n'],c['i']) for c in cases],
                         [(2,0),(3,0),(3,1),(4,0),(4,1),(4,2)])
        with self.assertRaises(ValueError):
            bit_writer.adapters({}, {}, None, None, {}, {'n':2,'i':1}, True)

    def test_unused_and_target_only_fields(self):
        mapping = {'state':[{'k_rust':'usize'}], 'rust_tag':'tag','shared':['x'],'framed':['meta']}
        a = [0]*32
        b = a.copy()
        b[20],b[31] = 42, 55
        w = dict(confirmed=True, difference_kind='memory',
                 c_observation=dict(region_bytes=[[],a]),rust_observation=dict(region_bytes=[[],b]))
        self.assertEqual(record_pool.changed_fields(mapping,w),['meta','tag'])
        self.assertFalse(record_pool.changed_fields(mapping,dict(w,confirmed=False)))
        b.pop()
        self.assertFalse(record_pool.changed_fields(mapping,w))

    def test_independent_join_sizes(self):
        cases = view_state.topologies(dict(mode='binary_join'))
        self.assertEqual(len(cases),14)
        self.assertEqual(len({t['label'] for t in cases}),14)
        self.assertEqual({tuple(t['lengths']) for t in cases if t['sep']==1},
                         {(),(0,),(1,),(0,0),(0,1),(1,0),(1,1)})

    def test_absence_and_offset_are_distinct(self):
        cases=borrowed_slice.cases(dict(states=[0,1],max_length=4,optional_length=True))
        self.assertEqual(len(cases),20)
        for t in cases:
            c,r=borrowed_slice.encode(dict(name='slice_fn'),t)
            for i in range(t['n']+1):
                self.assertIn(f'ans={(i+1)*256}',c)
                self.assertIn(f'code={(i+1)*256}',r)
            self.assertIn('UINT64_MAX',c)
            self.assertIn('u64::MAX-1',r)
            self.assertEqual('&len' in c, t['has_len'])

    def test_untrusted_record_capacity_and_attributes(self):
        base=Path(os.environ.get('VERIFIER_EVIDENCE', Path(__file__).resolve().parents[2]/'dev_relational')).resolve().parent
        index=base/'dev_v18/pool1/index.json'
        if not index.is_file():
            self.skipTest('requires original repository snapshots')
        x,=json.loads(index.read_text())
        v=json.loads((index.parent/x['repo']/Path(x['file']).parent.name/'result.json').read_text())
        c,r,m=[v['candidate'][key] for key in ('c','rust','argument_mapping')]
        sources=base/'formal_verification_results/runs'/x['repo']/'sources'
        cr,rr=sources/'c',sources/'rust'
        self.assertTrue(v['counterexample']['confirmed'])
        self.assertEqual(v['status'],'DIFFERENT')
        self.assertTrue(record_pool.changed_fields(m,v['counterexample']))
        p=composite_contracts.proposals(c,r,cr,rr)
        self.assertIn(m,p)
        self.assertNotIn(dict(m,max_capacity=1),p)
        self.assertNotIn(dict(m,framed=[]),p)
        with self.assertRaisesRegex(ValueError,'attribute inventory'):
            validate_sources(c,dict(r,attributes=['#[inline]']),cr,rr)

