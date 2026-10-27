import copy
import unittest
from automatch.correspondence import identity,validate_proposal,argument_maps,region,rank

def fn(name='f',file='x.rs',line=1,params=None):
    return {'name':name,'file':file,'line':line,'params':params or [],'body':'return 1','return_type':'u32','callees':[],'source_sha256':'a'}

class CorrespondenceTests(unittest.TestCase):
    def test_identity_preserves_files_and_scope(self):
        a=fn('new');b=fn('new','y.rs');c=fn('new');c['qualified_name']='T::new'
        self.assertEqual(len({identity(a),identity(b),identity(c)}),3)
    def test_argument_permutation(self):
        c=fn(params=[{'name':'high','type':'uint32_t'},{'name':'low','type':'uint32_t'}])
        r=fn(params=[{'name':'low','type':'u32'},{'name':'high','type':'u32'}])
        self.assertEqual(argument_maps(c,r)[0],[{'c_arg':'high','rust_arg':'high'},{'c_arg':'low','rust_arg':'low'}])
    def test_ambiguous_callee_not_merged(self):
        c=fn();c['callees']=['helper'];a=fn('helper','a.rs');b=fn('helper','b.rs')
        self.assertEqual(region(c,[c,a,b])['unresolved_calls'],['helper'])
    def test_forged_and_nonfinite_proposals_rejected(self):
        c=fn();r=fn('g');rid=identity(r)
        valid={'status':'proposed','rust_entry':rid,'rust_region':[rid],'argument_mapping':[],'confidence':.8}
        self.assertEqual(validate_proposal(valid,c,{rid:r},{rid})['status'],'proposed')
        for change in [{'confidence':float('nan')},{'confidence':True},{'rust_entry':'forged'},{'rust_region':['forged']},{'argument_mapping':'text'}]:
            bad=copy.deepcopy(valid);bad.update(change)
            with self.assertRaises(ValueError):validate_proposal(bad,c,{rid:r},{rid})
    def test_proposal_must_cover_both_argument_lists(self):
        c=fn(params=[{'name':'x','type':'u32'}]);r=fn('g',params=[{'name':'y','type':'u32'}]);rid=identity(r)
        with self.assertRaises(ValueError):validate_proposal({'status':'proposed','rust_entry':rid,'rust_region':[rid],'argument_mapping':[]},c,{rid:r},{rid})
    def test_name_change_still_retrieved(self):
        c=fn('alpha');r=fn('beta')
        self.assertEqual(rank(c,[r])[0]['rust_id'],identity(r))
if __name__=='__main__':unittest.main()
