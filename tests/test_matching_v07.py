"""Labelled source-matching fixtures: retrieval recall, never proof coverage.

These labels describe the fixture author's intended correspondences, including
a deliberately buggy translation. They do not measure correspondence accuracy
on real repositories or establish semantic equivalence.
"""
import unittest

from automatch.correspondence import CandidateIndex, RegionIndex, argument_maps, identity, rank, semantic_features


def fn(name, body, *, params=('u32',), returns='u32', language='rust', calls=(), file=None, qualified=None):
    return {'name':name,'body':body,'file':file or name+('.c' if language=='c' else '.rs'),
            'line':1,'language':language,'return_type':returns,'source_sha256':'fixture',
            'params':[{'name':'arg'+str(i),'type':ty} for i,ty in enumerate(params)],
            'callees':list(calls),'qualified_name':qualified or name}


def labelled_fixture():
    """Six explicit labels with renaming, slicing, factoring and one defect."""
    c=[fn('original_mask','return arg0 ^ 0x1253;',params=('uint32_t',),returns='uint32_t',language='c'),
       fn('original_fold','uint32_t v=arg2; for (size_t i=0;i<arg1;i++) v ^= arg0[i]; return v;',params=('const uint8_t *','size_t','uint32_t'),returns='uint32_t',language='c'),
       fn('original_write','for (size_t i=0;i<arg1;i++) arg0[i] += arg2;',params=('uint32_t *','size_t','uint32_t'),returns='void',language='c'),
       fn('original_wrap','return original_helper(arg0);',params=('uint32_t',),returns='uint32_t',language='c',calls=('original_helper',)),
       fn('original_select','switch(arg0) {case 17:return 2003;case 71:return 9011;default:return 8507;}',params=('uint32_t',),returns='uint32_t',language='c'),
       fn('original_defect','return arg0 * 0x9e3779b1;',params=('uint32_t',),returns='uint32_t',language='c')]
    helper=fn('original_helper','return (arg0 ^ 0xabc761) + 901;',params=('uint32_t',),returns='uint32_t',language='c')
    r=[fn('renamed_gate','arg0 ^ 4691'),
       fn('renamed_digest','arg0.iter().fold(arg1, |state, byte| state ^ u32::from(*byte))',params=('&[u8]','u32')),
       fn('renamed_adjust','arg0.iter_mut().for_each(|item| *item = item.wrapping_add(arg1));',params=('&mut [u32]','u32'),returns='()'),
       fn('renamed_dispatch','unrelated_helper(arg0)',calls=('unrelated_helper',)),
       fn('renamed_branch','match arg0 {17=>2003, 71=>9011, _=>8507}'),
       # This fixture deliberately changes the multiplier. Retrieval must retain
       # an identifiable buggy translation for verification to refute later.
       fn('renamed_bug','arg0.wrapping_mul(0x9e3779b3)')]
    rh=fn('unrelated_helper','(arg0 ^ 11257697).wrapping_add(901)')
    # Labelled masks are decimal/hex spelling variants; helper constants too.
    assert int('abc761',16)==11257697
    return c+[helper],r+[rh],[(identity(a),identity(b)) for a,b in zip(c,r)]


class IndependentMatchingV07Tests(unittest.TestCase):
    def test_neighborhood_recovers_renamed_and_refactored_helper(self):
        c=fn('entry_c','return helper_c(arg0);',language='c',calls=('helper_c',),params=('uint32_t',),returns='uint32_t')
        ch=fn('helper_c','return (arg0 ^ 23749) + 31;',language='c',params=('uint32_t',),returns='uint32_t')
        r=fn('fresh_entry','(arg0 ^ 23749).wrapping_add(31)')
        misleading=fn('entry_c','arg0')
        ci=RegionIndex([c,ch]);ri=RegionIndex([r,misleading])
        rows=rank(c,[misleading,r],c_index=ci,rust_index=ri)
        self.assertEqual(rows[0]['rust_id'],identity(r),rows)
        self.assertEqual(rows[0]['signals']['call_neighborhood'],1.0)
        self.assertTrue(rows[0]['hypothesis'])
        self.assertEqual(rows[0]['translation_identity'],'unestablished')

    def test_qualified_resolution_does_not_merge_duplicate_methods(self):
        entry=fn('dispatch','a::helper(arg0)',calls=('a::helper',),file='lib.rs')
        a=fn('helper','arg0 ^ 71',file='lib.rs',qualified='a::helper')
        b=fn('helper','arg0 + 12',file='lib.rs',qualified='b::helper')
        value=RegionIndex([entry,a,b]).region(entry)
        self.assertIn(identity(a),value['members']);self.assertNotIn(identity(b),value['members'])
        self.assertFalse(value['compiler_resolved'])

    def test_call_neighborhood_member_and_depth_caps_are_reported(self):
        entry=fn('entry','',calls=tuple('helper'+str(i) for i in range(30)))
        helpers=[fn('helper'+str(i),'arg0 ^ '+str(i)) for i in range(30)]
        index=RegionIndex([entry,*helpers]);value=index.region(entry,max_members=4)
        self.assertEqual(len(value['members']),4);self.assertTrue(value['member_limit_reached'])
        self.assertEqual(len(value['truncated_calls']),27)
        zero=index.region(entry,depth=0)
        self.assertEqual(len(zero['members']),1);self.assertEqual(len(zero['truncated_calls']),30)

    def test_caller_mutation_does_not_change_cached_members(self):
        entry=fn('entry','',calls=('helper',));helper=fn('helper','arg0')
        index=RegionIndex([entry,helper]);a=index.region(entry);a['members'].clear()
        self.assertEqual(len(index.region(entry)['members']),2)

    def test_return_kind_is_a_signal_and_never_a_proof(self):
        c=fn('origin','return arg0;',language='c',params=('uint32_t',),returns='uint32_t')
        right=fn('alpha','arg0');wrong=fn('zeta','arg0',returns='i64')
        rows=rank(c,[wrong,right]);self.assertEqual(rows[0]['rust_id'],identity(right))
        self.assertEqual(rows[1]['signals']['return_type'],0.0)
        self.assertEqual(rank(c,[wrong])[0]['rust_id'],identity(wrong))

    def test_interface_multiset_preserves_parameter_multiplicity(self):
        c=fn('source','return arg0;',language='c',params=('uint32_t','uint32_t','uint64_t'),returns='uint32_t')
        right=fn('alpha','arg0',params=('u32','u32','u64'))
        wrong=fn('zeta','arg0',params=('u32','u64','u64'))
        rows=rank(c,[wrong,right]);signals={row['rust_id']:row['signals']['interface'] for row in rows}
        self.assertEqual(signals[identity(right)],1.0);self.assertEqual(signals[identity(wrong)],.5)

    def test_full_reversed_argument_map_is_available_without_factorial_search(self):
        c=fn('source','',params=('uint32_t',)*8,language='c',returns='uint32_t')
        r=fn('target','',params=('u32',)*8)
        for i,p in enumerate(c['params']):p['name']='value'+str(i)
        for i,p in enumerate(r['params']):p['name']='value'+str(7-i)
        maps=argument_maps(c,r,6)
        self.assertEqual(len(maps),6)
        self.assertTrue(all(m['c_arg']==m['rust_arg'] for m in maps[0]),maps[0])
        self.assertEqual(argument_maps(c,r,0),[])

    def test_type_compatible_argument_map_is_first_even_when_names_are_misleading(self):
        c=fn('source','',params=('uint32_t','uint64_t'),language='c',returns='uint32_t')
        r=fn('target','',params=('u64','u32'))
        mapping=argument_maps(c,r,2)[0]
        self.assertEqual(mapping,[{'c_arg':'arg0','rust_arg':'arg1'},{'c_arg':'arg1','rust_arg':'arg0'}])

    def test_pointer_slice_arity_difference_does_not_require_transpiler_hints(self):
        c=fn('original','return arg0[0] ^ 8719;',params=('const uint8_t *','size_t'),returns='uint32_t',language='c')
        r=fn('renamed','u32::from(arg0[0]) ^ 8719',params=('&[u8]',))
        rows,info=CandidateIndex([r],4).retrieve(c)
        self.assertEqual([identity(x) for x in rows],[identity(r)])
        self.assertIn(1,info['considered_arities']);self.assertFalse(info['provenance_required'])

    def test_labelled_fixture_recall_under_ten_thousand_distractors(self):
        c,r,labels=labelled_fixture()
        distractors=[fn('noise_'+str(i),'arg0.wrapping_add('+str(10000000+i)+')',params=(('u32',) if i%2 else ('u64',)),returns=('u32' if i%2 else 'u64')) for i in range(10000)]
        rust=r+distractors;ci=RegionIndex(c);ri=RegionIndex(rust)
        index=CandidateIndex(rust,32,source_inventory=c,max_posting_visits=1024)
        byc={identity(x):x for x in c};ranks=[]
        for cid,rid in labels:
            pool,info=index.retrieve(byc[cid]);rows=rank(byc[cid],pool,8,c_index=ci,rust_index=ri)
            ids=[row['rust_id'] for row in rows]
            self.assertIn(rid,ids,(byc[cid]['name'],rows,info))
            ranks.append(ids.index(rid)+1)
            self.assertLessEqual(len(pool),32);self.assertLessEqual(info['posting_visits'],1024)
            self.assertFalse(info['absence_of_match_proved']);self.assertEqual(info['matching_status'],'HYPOTHESES_ONLY')
        # Six authored labels, not a general benchmark claim. A large distractor
        # pool checks budgeted retrieval but cannot establish real-world recall.
        self.assertEqual(len(ranks),6)
        self.assertGreaterEqual(sum(value==1 for value in ranks),4,ranks)

    def test_work_budget_exhaustion_is_explicit(self):
        inventory=[fn('candidate'+str(i),'arg0 ^ '+('78123' if i%2 else '99123')) for i in range(90)]
        rows,info=CandidateIndex(inventory,8,max_posting_visits=1).retrieve(fn('query','arg0 ^ 78123'))
        self.assertEqual(len(rows),8);self.assertEqual(info['posting_visits'],1)
        self.assertTrue(info['retrieval_work_capped']);self.assertTrue(info['capped'])
        self.assertFalse(info['absence_of_match_proved'])

    def test_comment_content_cannot_supply_distinctive_constants(self):
        c=fn('source','return arg0 ^ 98317;',language='c',params=('uint32_t',),returns='uint32_t')
        intended=fn('alpha','arg0 ^ 98317')
        comment=fn('zeta','arg0 /* return arg0 ^ 98317; source */')
        rows=rank(c,[comment,intended]);self.assertEqual(rows[0]['rust_id'],identity(intended))
        self.assertEqual(rows[1]['signals']['constants'],0.0)

    def test_constants_are_normalized_without_digits_from_identifiers(self):
        c=fn('source','uint32_t value89 = 0x1fU; return value89 + 017;',language='c')
        r=fn('target','let result: u32 = 31u32; result + 15_u32')
        left={x for x in semantic_features(c) if x.startswith('constant:')}
        right={x for x in semantic_features(r) if x.startswith('constant:')}
        self.assertEqual(left,{'constant:31','constant:15'});self.assertEqual(left,right)

    def test_integer_operator_hints_cover_division_remainder_and_checked_operations(self):
        value=semantic_features(fn('target','arg0.checked_div(7).unwrap_or(0) + arg0.wrapping_rem(17) - 1'))
        self.assertTrue({'op:divide','op:remainder','op:subtract','op:checked_arithmetic'}<=value)

    def test_provenance_cannot_override_strong_independent_evidence(self):
        c=fn('source','return arg0 ^ 98317;',language='c',params=('uint32_t',),returns='uint32_t')
        intended=fn('alpha','arg0 ^ 98317');hint=fn('zeta','arg0',returns='i64')
        rows=rank(c,[hint,intended],preferred=[identity(hint)])
        self.assertEqual(rows[0]['rust_id'],identity(intended));self.assertTrue(rows[1]['provenance_hint'])


if __name__=='__main__':unittest.main()
