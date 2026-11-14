import unittest
from automatch.correspondence import decision,CandidateIndex,identity
from test_matching_v07 import fn

class MatchingDecisions(unittest.TestCase):
    def test_low_score_tie_and_empty_abstain(self):
        for ranked in [[],[{'rust_id':'a','score':.4}],[{'rust_id':'a','score':.8},{'rust_id':'b','score':.78}]]:
            self.assertEqual(decision(ranked)['status'],'ABSTAIN')
        self.assertEqual(decision([{'rust_id':'a','score':.8},{'rust_id':'b','score':.6}])['status'],'PROPOSED')
    def test_method_receiver_counts_in_retrieval_interface(self):
        c=fn('work','',params=('State *','uint32_t'),returns='uint32_t',language='c')
        r=fn('compute','',params=('u32',));r['receiver']={'name':'self','type':'&mut self'}
        found,meta=CandidateIndex([r]).retrieve(c)
        self.assertIn(identity(r),[identity(f) for f in found])
