import argparse
import json
from pathlib import Path
import tempfile
import os
import unittest
from unittest.mock import patch
from automatch.pipeline import run,load_provenance,coverage_priorities
from automatch.correspondence import identity
from automatch.extract import Function,Param

class PipelineEvidenceTests(unittest.TestCase):
    def args(self,root):
        return argparse.Namespace(project='test',c_root=root/'c',rust_root=root/'r',out=root/'out',c_flag=[],llm=False,provenance=None,coverage=None,k=2,max_functions=10,max_checks=3,max_agent_calls=0,rounds=1,permutations=1,timeout=1,model='unused')
    def test_budget_prioritizes_supported_signatures_without_hiding_denominator(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);a=self.args(root);a.max_functions=1
            for lang in ['c','r']:(root/lang).mkdir();(root/lang/'source').write_text('source')
            pointer=Function('pointer','source',1,'void',params=[Param('x','void *')],body='{}')
            scalar=Function('scalar','source',2,'uint32_t',params=[Param('x','uint32_t')],body='{return x;}')
            rust=Function('g','source',1,'u32',params=[Param('y','u32')],body='{y}')
            with patch('automatch.pipeline.extract_pair',return_value=([pointer,scalar],[rust])),patch('automatch.verify.verify_pair',return_value={'status':'UNKNOWN','reason':'fixture'}) as check:
                self.assertEqual(run(a),0)
            self.assertEqual(check.call_args.args[0]['name'],'scalar')
            report=json.loads((a.out/'verification-coverage.json').read_text())
            self.assertEqual(report['functions_in_inventory'],2)
            self.assertEqual(report['functions_attempted'],1)
            self.assertEqual(report['unresolved_functions'],2)

    def test_recursive_output_refused_before_creation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);a=self.args(root);a.out=a.c_root/'generated'
            with self.assertRaises(ValueError):run(a)
            self.assertFalse(a.out.exists())
    def test_stale_provenance_is_not_used(self):
        with tempfile.TemporaryDirectory() as tmp:
            c={'name':'f','file':'x.c','line':1,'source_sha256':'good'};r={'name':'g','file':'x.rs','line':1,'source_sha256':'good'}
            p=Path(tmp)/'p.json';p.write_text(json.dumps({'schema_version':1,'regions':[{'c_entry':identity(c),'rust_entries':[identity(r)],'source_sha256':{}}]}))
            hints,rejected=load_provenance(p,[c],[r]);self.assertFalse(hints);self.assertTrue(rejected)
    def test_candidate_difference_does_not_refute_project(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);a=self.args(root)
            for lang in ['c','r']:(root/lang).mkdir();(root/lang/'source').write_text('source')
            c=Function('f','source',1,'uint32_t',params=[Param('x','uint32_t')],body='{return x;}')
            r=Function('g','source',1,'u32',params=[Param('y','u32')],body='{y}')
            with patch('automatch.pipeline.extract_pair',return_value=([c],[r])),patch('automatch.verify.verify_pair',return_value={'status':'DIFFERENT'}):self.assertEqual(run(a),0)
            summary=json.loads((a.out/'summary.json').read_text());self.assertEqual(summary['whole_project_equivalence'],'UNKNOWN');self.assertEqual(summary['region_obligations_discharged'],0)
            rows=json.loads((a.out/'results.json').read_text());self.assertEqual(rows[0]['status'],'CANDIDATE_DIFFERENCES')
    def test_coverage_is_priority_only_and_unmapped_visible(self):
        with tempfile.TemporaryDirectory() as tmp:
            p=Path(tmp)/'c.json';p.write_text(json.dumps([{'file':'x.c','start_line':3,'end_line':4,'count':0},{'file':'missing.c','start_line':1,'end_line':2,'count':0}]))
            c={'name':'f','file':'x.c','line':2,'end_line':5}
            counts,missing=coverage_priorities(p,[c],Path(tmp));self.assertEqual(counts[identity(c)],1);self.assertEqual(len(missing),1)
    def test_feedback_round_widens_retrieval_without_weakening_contract(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);a=self.args(root)
            a.llm=True;a.authorize_source=True;a.api_key_env='TEST_MODEL_KEY';a.base_url='https://example.invalid';a.api_timeout=1;a.rounds=2;a.k=1;a.max_agent_calls=4
            for lang in ['c','r']:(root/lang).mkdir();(root/lang/'source').write_text('source')
            c=Function('f','source',1,'uint32_t',params=[Param('x','uint32_t')],body='{return x;}')
            bad=Function('f','source',1,'u32',params=[Param('y','u32')],body='{y}')
            good=Function('renamed','source',2,'u32',params=[Param('y','u32')],body='{y}')
            mapping=[{'c_arg':'x','rust_arg':'y'}]
            props=[{'status':'proposed','rust_entry':identity(f.to_dict()),'rust_region':[identity(f.to_dict())],'argument_mapping':mapping} for f in [bad,good]]
            def checked(cf,rf,*args,**kwargs):return {'status':'PROVED_SCOPED' if rf['name']=='renamed' else 'DIFFERENT'}
            with patch.dict(os.environ,{'TEST_MODEL_KEY':'test-only'}),patch('automatch.pipeline.extract_pair',return_value=([c],[bad,good])),patch('automatch.pipeline.propose',side_effect=props) as proposer,patch('automatch.verify.verify_pair',side_effect=checked):
                self.assertEqual(run(a),0)
            self.assertEqual(proposer.call_count,2)
            self.assertTrue(proposer.call_args.args[5])
            row=json.loads((a.out/'results.json').read_text())[0]
            self.assertEqual(row['status'],'PROVED_SCOPED_CANDIDATE');self.assertEqual(len(row['expanded_candidate_rounds'][0]),2)
    def test_offline_round_expands_candidates(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp);a=self.args(root);a.k=1;a.rounds=2
            for lang in ['c','r']:(root/lang).mkdir();(root/lang/'source').write_text('source')
            c=Function('f','source',1,'uint32_t',params=[Param('x','uint32_t')],body='{return x;}')
            bad=Function('f','source',1,'u32',params=[Param('y','u32')],body='{y}')
            good=Function('renamed','source',2,'u32',params=[Param('y','u32')],body='{y}')
            def checked(cf,rf,*args,**kwargs):return {'status':'PROVED_SCOPED' if rf['name']=='renamed' else 'UNKNOWN'}
            with patch('automatch.pipeline.extract_pair',return_value=([c],[bad,good])),patch('automatch.verify.verify_pair',side_effect=checked) as check:
                self.assertEqual(run(a),0)
            self.assertEqual(check.call_count,2)
            row=json.loads((a.out/'results.json').read_text())[0]
            self.assertEqual(row['status'],'PROVED_SCOPED_CANDIDATE')
            self.assertEqual(len(row['expanded_candidate_rounds']),1)

if __name__=='__main__':unittest.main()
