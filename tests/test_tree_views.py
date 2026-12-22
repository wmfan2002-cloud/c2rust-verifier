"""Tree ownership and guarded symbolic pointer regression checks."""
import unittest

from automatch import tree_views
from automatch.vendor.memory_ir import K, MemoryEngine, Pointer


class ArenaContracts(unittest.TestCase):
    def test_every_shape_is_a_disjoint_tree_with_inverse_backlinks(self):
        cases = tree_views.topologies({'mode':'lookup'})
        self.assertEqual([sum(len(x['nodes'])==n for x in cases) for n in range(4)], [1,1,2,5])
        seen_shapes=set()
        for case in cases:
            nodes=case['nodes']
            visited=set()
            def walk(i,parent):
                if i is None:
                    return ()
                self.assertNotIn(i,visited)
                visited.add(i)
                self.assertEqual(nodes[i]['parent'],parent)
                return tuple(walk(k,i) for k in nodes[i]['children'])
            shape=walk(0,None) if nodes else ()
            self.assertEqual(visited,set(range(len(nodes))))
            self.assertNotIn(shape,seen_shapes)
            seen_shapes.add(shape)

    def test_cyclic_or_out_of_range_edge_never_generates_a_bridge(self):
        m={'mode':'lookup'}
        for i in [0,1,-1]:
            case=tree_views.topologies(m)[1]
            case['nodes'][0]['children'][0]=i
            with self.assertRaises(ValueError):
                tree_views.adapters({}, {},None,None,m,case,True)

    def test_initialization_includes_all_private_contexts(self):
        self.assertEqual({(x['prior'],x['live']) for x in tree_views.topologies({'mode':'initialize'})},
                         {(0,0),(0,1),(1,0),(1,1)})

    def tearDown(self):
        # Destroy term owners while cvc5 is still loaded. unittest retains
        # the last test object through interpreter shutdown on some hosts.
        import gc
        del self.env,self.off,self.e
        gc.collect()

    def setUp(self):
        e=self.e=MemoryEngine([])
        e._current_path=e.true
        self.off=e.s.mkConst(e.s.mkBitVectorSort(64),'offset')
        self.env={'%slot':Pointer(0,self.off),
                  '__regions__':[dict(bytes=32,attrs=[])],
                  '__memory__':[[e.bv(1,8)]*32],
                  '__initialized__':[[e.true]*32],
                  '__live__':[e.true],
                  '__ptr_slots__':{(0,k):Pointer(aid,e.bv(0)) for k,aid in [(8,None),(16,1),(24,2)]}}

    def test_infeasible_payload_does_not_enter_the_child_pointer_mux(self):
        e=self.e
        e._current_path=e.disjunction([e.t(K.EQUAL,self.off,e.bv(k)) for k in (8,16)])
        loaded,valid=e.instruction('load ptr, ptr %slot, align 8',self.env)
        self.assertEqual({aid for _,aid,_ in loaded.branches},{None,1})
        self.assertTrue(e.s.checkSatAssuming(e.t(K.AND,e._current_path,e.t(K.NOT,valid))).isUnsat())
        for guard,aid,_ in loaded.branches:
            offset=8 if aid is None else 16
            self.assertTrue(e.s.checkSatAssuming(e.t(K.AND,e._current_path,guard,
                                                     e.t(K.DISTINCT,self.off,e.bv(offset)))).isUnsat())

    def test_symbolic_untracked_or_partially_overlapping_load_fails_closed(self):
        e=self.e
        _,valid=e.instruction('load ptr, ptr %slot, align 1',self.env)
        self.assertIn('pointer_slot_coverage',{x[1] for x in e.safety_checks})
        for offset in (0,1,7,9,15,17,23,25,32):
            self.assertTrue(e.s.checkSatAssuming(e.t(K.AND,valid,
                             e.t(K.EQUAL,self.off,e.bv(offset)))).isUnsat())
        for offset in (8,16,24):
            self.assertTrue(e.s.checkSatAssuming(e.t(K.AND,valid,
                             e.t(K.EQUAL,self.off,e.bv(offset)))).isSat())

