"""Control tests on compiled, previously proved C/Rust functions.

The hash-only fixture answers stand in for the independent replay in unit
tests. They are never published as new proofs. dev_v19/deps/check.py consumes
real independent solver responses.
"""
import copy
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from automatch import proof_graph as graph
from automatch.proof_cache import ProofCache


class GraphChecks(unittest.TestCase):
    def test_conflicting_solver_answers_block_reuse(self):
        item=dict(sha256='abcd',answer='sat',expected='sat',matched=True)
        for other in (dict(item,answer='unknown',matched=False),dict(item,answer='unsat')):
            self.assertEqual(graph.replay_answers([item,other,item]), {'abcd':'unknown'})

    def test_no_self_validating_cycles(self):
        g=dict(nodes={n:dict(dependencies=d) for n,d in
                      [('a',['b']),('b',['a']),('c',['b']),('d',[])]})
        self.assertEqual(graph.invalidated(g,['a']),['a','b','c'])

    def fixture(self):
        root=Path(os.environ.get('VERIFIER_EVIDENCE',
                      Path(__file__).resolve().parents[2]/'dev_relational')).resolve().parent
        ledger=root/'dev_v18/verified-ledger.json'
        if not ledger.is_file():
            self.skipTest('requires original evaluation evidence')
        d=json.loads(ledger.read_text())
        d['functions']=[r for r in d['functions'] if r['repo']=='cwalk'
                        and r['c'] in ('cwk_path_is_relative','cwk_path_is_absolute',
                          'cwk_path_get_root','cwk_path_get_root_windows','cwk_path_is_separator')]
        self.assertEqual(len(d['functions']),5)
        answers={h:a for row in d['functions'] for t in row['proofs'] for _,a,h in t['queries']}
        paths={r['c']:r['proofs'][0]['result'] for r in d['functions']}
        return root,d,answers,paths

    def test_changed_leaf_invalidates_transitive_caller(self):
        root,d,answers,paths=self.fixture()
        g=graph.build_graph(root,d,answers)
        leaf=paths['cwk_path_is_separator']
        caller=paths['cwk_path_is_relative']
        self.assertTrue(g['nodes'][caller]['reusable'])
        self.assertNotIn(leaf,g['nodes'][caller]['dependencies'])
        self.assertIn(caller,graph.invalidated(g,[leaf]))
        query=next(x['proofs'][0]['queries'][0][2] for x in d['functions']
                   if x['proofs'][0]['result']==leaf)
        answers[query]='unknown'
        new=graph.build_graph(root,d,answers)
        self.assertFalse(new['nodes'][leaf]['reusable'])
        self.assertFalse(new['nodes'][caller]['reusable'])
        self.assertNotEqual(g['nodes'][caller]['summary_sha256'],new['nodes'][caller]['summary_sha256'])

    def test_only_exact_candidate_and_contract(self):
        root,d,answers,paths=self.fixture()
        leaf=paths['cwk_path_is_separator']
        d['functions']=[r for r in d['functions'] if r['proofs'][0]['result']==leaf]
        g=graph.build_graph(root,d,answers)
        v=json.loads((root/leaf).read_text())
        kwargs=dict(result=leaf,candidate=v['candidate'],contract=v['observation_contract'])
        self.assertEqual(graph.lookup(root,d,g,answers,**kwargs)['status'],'PROVED_SCOPED')
        for k in ('contract','candidate'):
            self.assertIsNone(graph.lookup(root,d,g,answers,**dict(kwargs,**{k:{}})))
        edited=copy.deepcopy(g)
        edited['nodes'][leaf]['contract_sha256']='bad'
        with self.assertRaises(ValueError):
            graph.verify_graph(root,d,edited,answers)
        with patch.object(graph,'compute_checker_digest',return_value='new-checker'):
            with self.assertRaises(ValueError):
                graph.verify_graph(root,d,g,answers)
        with self.assertRaises(ValueError):
            graph.verify_graph(root,d,g,answers,context={'model':'revised'})

    def test_restricted_child_cannot_replace_parent_safety(self):
        root,d,answers,paths=self.fixture()
        archived=json.loads((root/'dev_v18/verified-ledger.json').read_text())
        with tempfile.TemporaryDirectory() as td:
            cache=ProofCache(Path(td)/'cache')
            for x in archived['excluded']:
                p=root/x['artifact']
                v=json.loads(p.read_bytes())
                solver=json.loads((p.parent/'solver-result.json').read_bytes())
                self.assertEqual(v['status'],'PROVED_SCOPED')
                self.assertEqual(solver['memory_safety_query'],'sat')
                self.assertFalse((p.parent/'query.smt2').exists())
                self.assertTrue(list(p.parent.glob('*/query.smt2')))
                key=cache.make_key(c_fingerprint='c',rust_fingerprint='r',
                                   entry={'instance':x['c']})
                cache.put(key,v,evidence_dir=p.parent)
                self.assertIsNone(cache.get(key))
            # A genuine declared topology remains cacheable.
            q=root/paths['cwk_path_is_separator']
            record=json.loads(q.read_bytes())
            key=cache.make_key(c_fingerprint='c',rust_fingerprint='r',
                               entry={'instance':'valid'})
            cache.put(key,record,evidence_dir=q.parent)
            self.assertEqual(cache.get(key)['status'],'PROVED_SCOPED')
            bad=dict(record,observation_contract={})
            other=cache.make_key(c_fingerprint='c',rust_fingerprint='r',
                                 entry={'instance':'modified'})
            cache.put(other,bad,evidence_dir=q.parent)
            self.assertIsNone(cache.get(other))

    def test_missing_leaf_and_stale_sources(self):
        root,d,answers,paths=self.fixture()
        row,=[r for r in d['functions'] if r['c']=='cwk_path_is_separator']
        d['functions']=[row]
        t=row['proofs'][0]
        with tempfile.TemporaryDirectory() as td:
            outside=Path(td)
            bad=copy.deepcopy(d)
            bad['source_roots']['cwalk']['rust']=str(outside)
            self.assertEqual(graph.build_graph(root,bad,answers)['counts']['errors'],1)
        for field in ('contract','queries','result_sha256'):
            bad=copy.deepcopy(d)
            changed=bad['functions'][0]['proofs'][0]
            changed[field]={'contract':dict(t['contract'],ignore_mutations=True),
                            'queries':t['queries'][1:],'result_sha256':'invalid'}[field]
            with self.subTest(field=field):
                g=graph.build_graph(root,bad,answers)
                self.assertEqual(g['counts']['errors'],1)
                self.assertEqual(g['counts']['reusable'],0)

