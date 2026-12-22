"""Adversarial changes to real source pairs, with a successful control per case."""
from pathlib import Path
import copy,os,shutil,tempfile,unittest,json
from automatch import family_proof as fp
ROOT=Path(os.environ.get('VERIFIER_EVIDENCE',Path(__file__).resolve().parents[2]/'dev_relational')).parent
D=ROOT/'dev_v21'
def read(p):return json.loads(p.read_bytes())

@unittest.skipUnless((D/'complete/index.json').is_file(),'source family evidence unavailable')
class RealObligations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        try:
            import z3,tree_sitter,tree_sitter_rust,tree_sitter_c
        except ImportError as e:raise unittest.SkipTest(str(e))
        cls.z=z3
        cls.rows={x['c']:x for x in read(D/'complete/index.json')}
        cls.trees=read(ROOT/'dev_v20/final/verified-ledger.json')['source_roots']
    def prove(self,fn,roots,unit,aux):
        contract,goals=fp.derive(*fn,roots,unit,aux)
        for key,q in goals.items():
            sol=self.z.Solver();sol.set(timeout=7000);sol.add(q)
            a=str(sol.check())
            self.assertIn(a,('sat','unsat'))
            if a!=('sat' if key.startswith('domain') else 'unsat'):return False
        return True
    def probe(self,case,path,old,new):
        a=self.rows[case]
        p=D/'complete'/a['repo']/Path(a['file']).parent.name
        v=read(p/'result.json')
        fn=tuple(v['candidate'][k] for k in ('c','rust','argument_mapping'))
        roots={k:ROOT/self.trees[a['repo']][k] for k in ('c','rust')}
        unit=(p/'unit.i').read_text()
        aux=read(p/'auxiliary.json') if (p/'auxiliary.json').exists() else {}
        with tempfile.TemporaryDirectory() as t:
            if path:
                top=Path(t)/'tree'
                shutil.copytree(roots['rust']/'src',top/'src')
                roots['rust']=top
            self.assertTrue(self.prove(fn,roots,unit,aux))
            if path=='aux':
                filename,=aux.keys()
                self.assertIn(old,aux[filename])
                aux[filename]=aux[filename].replace(old,new,1)
            elif path:
                file=top/'src'/path
                original=file.read_text()
                self.assertIn(old,original)
                file.write_text(original.replace(old,new,1))
            else:
                self.assertIn(old,unit)
                unit=unit.replace(old,new,1)
            try:ok=self.prove(fn,roots,unit,aux)
            except (ValueError,KeyError):return
            self.assertFalse(ok,'admitted a changed live transition')
    def test_numeric_radix(self):self.probe('semver_gt','compare.rs','saturating_mul(10)','saturating_mul(11)')
    def test_propagated_order(self):self.probe('semver_gt','compare.rs','x.major, y.major','y.major, x.major')
    def test_split_delimiter(self):self.probe('compare_prerelease','compare.rs',"x.split('.')","x.split(',')")
    def test_terminating_continuation(self):self.probe('compare_prerelease','compare.rs','index += 1','index += 0')
    def test_alphabet(self):self.probe('semver_clean','parser.rs',"'-' | '+'","'-' | '*'")
    def test_filter_boundary(self):self.probe('semver_clean','parser.rs','usize = 255','usize = 254')
    def test_allocation_effect(self):self.probe('_iterator_push','iterator.rs','self.data.push(value);','self.data.clear(); self.data.push(value);')
    def test_comparator(self):self.probe('kdtree_iterator_sort','utils.rs','a.cmp(b)','b.cmp(a)')
    def test_slot(self):self.probe('btree_get',None,'return node->items+btree->elsize*index;', 'return node->items+btree->elsize*(index+1);')
    def test_lower_bound_progress(self):self.probe('btree_node_bsearch',None,'i = j+1;','i = j;')
    def test_borrow(self):self.probe('btree_get','lib.rs','compare(item, key)','compare(key, item)')
    def test_child(self):self.probe('btree_node_scan','lib.rs','scan_node(&node.children[i], iter)','scan_node(&node.children[i+1], iter)')
    def test_range_child(self):self.probe('btree_ascend','lib.rs','ascend_node(&node.children[i], pivot','ascend_node(&node.children[0], pivot')
    def test_cursor(self):self.probe('btree_iter_last','iter.rs','node.items.len().saturating_sub(1)','node.items.len().saturating_sub(2)')
    def test_dictionary(self):self.probe('smaz_decompress','tables.rs','&[32],','&[33],')
    def test_clip(self):self.probe('NMask','mask.rs',".fill(b'N')",".fill(b'X')")
    def test_arena_order(self):self.probe('_report_all_leaves','kdtree.rs','self.report_all_leaves_from_node(left, iter)?','self.report_all_leaves_from_node(node_idx, iter)?')
    def test_arena_emit(self):self.probe('_report_all_leaves','iterator.rs','self.data.push(value);','self.data.push(0);')
    def test_arena_lookup(self):self.probe('_report_all_leaves','kdtree.rs','.get(idx)','.get(0)')
    def test_bit_lane(self):self.probe('b64_encode','encode.rs','b0 & 0xfc','b0 & 0xf8')
    def test_padding(self):self.probe('b64_encode','encode.rs',"out.push('=');","out.push('!');")
    def test_page_allocation(self):self.probe('b64_encode','aux','buf->bufc++;','buf->bufc--;')
    def test_alphabet_length(self):self.probe('b64_encode','lib.rs','ABCDEFGHIJKLMNOPQRSTUVWXYZ','BACDEFGHIJKLMNOPQRSTUVWXYZ')
    def test_conditional_separate(self):
        for row in self.rows.values():
            if row['form'] in ('digit_scan','map_ascii') or row['c']=='softMask':
                self.assertEqual(row['status'],'CONDITIONAL_ONLY')
    def test_dependency_changes(self):
        from automatch.proof_graph import build_graph
        p=D/'complete-replay/candidate.json'
        if not p.exists():self.skipTest('replay input unavailable')
        d=read(p)
        d['functions']=[r for r in d['functions'] if r['repo']=='btree_c' and r['c']=='btree_ascend']
        t=d['functions'][0]['proofs'][0]
        ans={h:a for _,a,h in t['queries']}
        g=build_graph(ROOT,d,ans)
        self.assertEqual(g['counts']['reusable'],1)
        missing=dict(ans)
        key=next(h for q,a,h in t['queries'] if q.endswith('/preservation.smt2'))
        missing.pop(key)
        self.assertEqual(build_graph(ROOT,d,missing)['counts']['reusable'],0)
        t['contract']['dependencies'].clear()
        self.assertEqual(build_graph(ROOT,d,ans)['counts']['reusable'],0)

