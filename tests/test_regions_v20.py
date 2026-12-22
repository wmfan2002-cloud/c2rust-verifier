"""Mutate compiled transitions and receipts from the evaluation workspace."""
import os,json,tempfile,time,re
from pathlib import Path
import unittest
from automatch import region_ir,adaptive
from automatch.proof_graph import build_graph
from types import SimpleNamespace

ROOT=Path(os.environ.get('VERIFIER_EVIDENCE',Path(__file__).resolve().parents[2]/'dev_relational')).parent
D=ROOT/'dev_v20'
read=lambda p:json.loads(p.read_bytes())

class CheckRegions(unittest.TestCase):
    def fixture(self,kind):
        if not (D/'finalscreen/index.json').exists():self.skipTest('compiled evidence unavailable')
        try:import z3
        except ImportError:self.skipTest('solver portfolio unavailable')
        for rec in read(D/'finalscreen/index.json'):
            f=ROOT/Path(rec['file']).relative_to(Path(rec['file']).parents[4])
            v=read(f);m=v['candidate']['argument_mapping']
            if m['form']==kind:
                return [(f.parent/(k+'.ll')).read_text() for k in ('c','rust')],m,v
        self.fail('no compiled '+kind)
    def mutate(self,kind,side,source,target):
        irs,m,v=self.fixture(kind)
        section=irs[side].index('@automatch_entry(') if kind!='recursive_search' else irs[side].index('@find_bin_tree(')
        start=irs[side].index(source,section)
        irs[side]=irs[side][:start]+irs[side][start:].replace(source,target,1)
        with tempfile.TemporaryDirectory() as t:
            with self.assertRaises((KeyError,ValueError)):
                region_ir.discharge(*irs,v['candidate']['c']['name'],m,v['observation_contract']['fields'],Path(t),time.monotonic()+15)
    def test_increment(self):self.mutate('reserve',0,'add nuw i64 %3, 1','add nuw i64 %3, 2')
    def test_leaf_frame(self):self.mutate('index',0,'i64 24','i64 16')
    def test_new_memory_effect(self):self.mutate('value',0,'store double %1','store double 0.000000e+00')
    def test_final_tag(self):self.mutate('consume_vector',0,'or disjoint i32 %27, 1','or disjoint i32 %27, 0')
    def test_bit_position(self):self.mutate('read_step',0,'lshr i32 %26, 15','lshr i32 %26, 14')
    def test_unowned_read(self):self.mutate('read_step',0,'i8, ptr %16, i64 1','i8, ptr %16, i64 2')
    def test_recursive_condition(self):self.mutate('recursive_search',0,'icmp sgt i32','icmp sle i32')
    def test_recursive_descent(self):self.mutate('recursive_search',0,'ptr %8, i64 32','ptr %8, i64 24')
    def test_schedule(self):
        g=SimpleNamespace(edges={'r':['a'],'s':['a','old'],'t':['b','missing']},callers_of={'a':['r','s'],'b':['t']})
        wave=[(0,dict(stable_id='b')),(1,dict(stable_id='a'))]
        self.assertEqual(adaptive.schedule_wave(wave,g,{'old'},{}),wave[::-1])
        self.assertEqual(adaptive.schedule_wave(wave,g,{'old'},{'b':1}),wave)
    def test_recovered_domain(self):
        import copy
        p=D/'check3/candidate.json'
        if not p.exists():self.skipTest('compiled evidence unavailable')
        d=read(p)
        row=next(x for x in d['functions'] if x['proofs'] and x['proofs'][0].get('recovered_domains'))
        d['functions']=[copy.deepcopy(row)]
        t=d['functions'][0]['proofs'][0]
        answers={h:v for q,v,h in t['queries']}
        answers.update({r['sha256']:'sat' for r in t['recovered_domains'].values()})
        self.assertEqual(build_graph(ROOT,d,answers)['counts']['errors'],0)
        r=next(iter(t['recovered_domains'].values()))
        h=r['sha256']
        answers[h]='unknown'
        self.assertGreater(build_graph(ROOT,d,answers)['counts']['errors'],0)
        answers[h]='sat'
        r['artifact']='0'*64
        self.assertGreater(build_graph(ROOT,d,answers)['counts']['errors'],0)

