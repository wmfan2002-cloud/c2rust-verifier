"""Regression checks on proof obligations and evidence integrity."""
import json
import hashlib
import tempfile
import time
import unittest
from pathlib import Path

from automatch import borrowed_heap, heap_graph, enum_context, cursor_contracts, diagnostics
from automatch.proof_cache import ProofCache, compute_tree_fingerprint
from automatch.vendor.memory_ir import MemoryEngine
from automatch.vendor.pbt_prefilter import check_native_strings


class RelationalHeapTests(unittest.TestCase):
    def test_shared_suffix_completeness_and_separation(self):
        root=dict(struct_map={},rust_form='raw',nullable=True)
        ts=heap_graph._two_lists([root,root],3,True)
        shapes=set()
        for t in ts:
            edges={x:y for x,slot,y in t['edges']}
            self.assertEqual(set(edges),set(range(t['nodes'])))
            def reachable(node):
                seen=set()
                while node is not None:
                    self.assertNotIn(node,seen)
                    seen.add(node)
                    node=edges[node]
                return seen
            a,b=map(reachable,t['root_nodes'])
            self.assertEqual(a|b,set(edges))
            shapes.add((len(a-b),len(b-a),len(a&b)))
        self.assertEqual(shapes,{(a,b,c) for a in range(4) for b in range(4) for c in range(4) if a+b+c<=3})
        self.assertEqual(len(ts),len(shapes))
        for rt in (dict(root,owned=True),dict(root,rust_form='ref',mutable=True)):
            with self.assertRaises(ValueError):
                heap_graph._two_lists([root,rt],3,True)
            self.assertEqual(len(heap_graph._two_lists([root,rt],3,False)),10)

    def test_readonly_reject_effects_and_unknown_slots(self):
        layout={'size':16,'align':8,'slots':{0:('i64','c_field')}}
        load='%v = load i64, ptr %x, align 8'
        def extract(body):
            ir='define i64 @f(ptr readonly %x) local_unnamed_addr {\nentry:\n'+body+'\nret i64 %v\n}\n'
            return borrowed_heap.extract(ir,'f','c',layout)
        self.assertEqual(extract(load)['paths'],[('true','c_field')])
        for body in [load+'\nstore i64 2, ptr %x, align 8',
                     load+'\ncall void @external()',
                     '%y = getelementptr inbounds i8, ptr %x, i64 8\n'+load.replace('%x','%y'),
                     load.replace('align 8','align 16'), 'br label %entry\n'+load]:
            with self.assertRaises(ValueError):extract(body)

    def test_exact_utf8_and_replay_domain(self):
        good=['','a','01','c280','dfbf','e0a080','ed9fbf','ee8080','efbfbf','f0908080','f48fbfbf','c2a3c3a9','61626364']
        bad=['00','ff','80','c0af','c180','c2','e09fa0','eda080','f08f8080','f4908080','f5808080','410042']
        for h in good+bad:
            buf=(b'a' if h=='a' else bytes.fromhex(h))+b'\0'
            with self.subTest(h=h):
                constraints=[dict(kind='utf8_cstring',allocation=0,payload_length=len(buf)-1)]
                e=MemoryEngine([],byte_constraints=constraints)
                e.initial=[[e.bv(x,8) for x in buf]]
                self.assertEqual(str(e.s.simplify(e._byte_constraint_formula())),str(h in good).lower())
                if h in good:check_native_strings(buf,[len(buf)],constraints)
                else:
                    with self.assertRaises(ValueError):check_native_strings(buf,[len(buf)],constraints)
                with self.assertRaises(ValueError):check_native_strings(buf[:-1]+b'X',[len(buf)],constraints)

    def test_indexed_flag_rejects_wrong_none_live_and_out_of_bounds_access(self):
        c=dict(return_type='i32',bad=['false'],paths=[
            ('present','c_flag'),('(not present)','(_ bv0 32)')])
        guard='(bvult idx len)'
        r=dict(return_type='i1',bad=['false'],stride=8,none='(_ bv0 32)',
               paths=[(guard,'((_ zero_extend 24) r_flag)'),(f'(not {guard})','(_ bv0 32)')])
        for mutation,stage in [
            (dict(none='(_ bv1 32)'),'query'),
            (dict(paths=[('true','(_ bv0 32)')]),'query'),
            (dict(bad=[f'(not {guard})']),'memory-safety')]:
            with tempfile.TemporaryDirectory() as tmp:
                log={}
                with self.assertRaises(ValueError):
                    borrowed_heap.check(c,dict(r,**mutation),'optional_index',Path(tmp),time.monotonic()+4,log)
                self.assertEqual(log[stage],'sat')
                for phase in ('domain-absent','domain-past-end','domain-live'):
                    self.assertEqual(log[phase],'sat')

    def test_switch_ranges_exact_partition(self):
        e=MemoryEngine([])
        # Adjacent ranges, a hole, signed constants, explicit default and wrap.
        cases={0:'x',1:'x',2:'x',3:'d',4:'x',125:'y',126:'y',127:'y',
               -128:'y',-127:'y',-2:'x',-1:'x'}
        switch='switch i8 %v, label %d [ '+' '.join(
            f'i8 {n}, label %{label}' for n,label in cases.items())+' ]'
        for n in range(256):
            edges=e.terminator(switch,{'%v':e.bv(n,8)})
            live=[t for t,p in edges if str(e.s.simplify(p))=='true']
            self.assertEqual(live,[cases.get(n if n<128 else n-256,'d')])

    def test_complete_context_and_cursor_domains(self):
        states=[dict(value=i) for i in [1,7]]
        contexts=enum_context.topologies({'states':states,'max_length':3})
        self.assertEqual({(t['state']['value'],t['n']) for t in contexts},{(k,n) for k in (1,7) for n in range(4)})
        ts=cursor_contracts.topologies({'max_length':3})
        self.assertEqual(len(ts),20)
        self.assertTrue(all(0<=t['start']<=t['pos']<=t['n'] for t in ts))

    def test_report_accepts_legacy_frame(self):
        self.assertEqual(diagnostics._memory({'memory':'frame description'}),{})
        self.assertEqual(diagnostics._memory({'memory':{'policy':'no_observable_access'}})['policy'],'no_observable_access')

    def test_cache_requires_original_evidence_and_build_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            cfg=root/'.cargo'/'config.toml'
            cfg.parent.mkdir()
            cfg.write_text('[build]\n')
            old=compute_tree_fingerprint(root,('.rs',))
            cfg.write_text('[build]\nrustflags=["-C", "overflow-checks=yes"]\n')
            self.assertNotEqual(old,compute_tree_fingerprint(root,('.rs',)))
            cache=ProofCache(root/'cache')
            args=dict(c_fingerprint='cc',rust_fingerprint=old,entry={},checker_digest='engine')
            key=cache.make_key(**args)
            self.assertNotEqual(key,cache.make_key(**args,c_build_cfg={'c_flags':['-DNDEBUG']}))
            a,b=[cache.make_key(**args,callee_summaries=[{'digest':'same','body':body}]) for body in ['x','y']]
            self.assertNotEqual(a,b)
            evidence=root/'evidence'
            evidence.mkdir()
            q=evidence/'query.smt2'
            q.write_text('(assert false)\n(check-sat)\n')
            record=dict(status='PROVED_SCOPED',query_replay={'matches':True},source_inputs_unchanged=True)
            cache.put(key,record,evidence_dir=evidence)
            self.assertIsNone(cache.get(key))
            (evidence/'result.json').write_text(json.dumps(record))
            for name in ('c.ll','rust.ll','adapter.c','adapter.rs','source-sha256.json','memory-safety.smt2'):
                (evidence/name).write_text(name)
            manifest={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in evidence.iterdir()}
            (evidence/'artifact-sha256.json').write_text(json.dumps(manifest))
            cache.put(key,record,evidence_dir=evidence)
            self.assertIsNotNone(cache.get(key))
            q.write_text('(assert true)\n(check-sat)\n')
            self.assertIsNone(cache.get(key))
            payload=cache._entry_path(key)
            blob=json.loads(payload.read_text())
            blob['record']['status']='DIFFERENT'
            payload.write_text(json.dumps(blob))
            self.assertIsNone(cache.get(key))

