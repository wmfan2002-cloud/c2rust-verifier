import argparse,json,tempfile,unittest
from pathlib import Path
from unittest.mock import patch
from automatch.pipeline import run
from automatch.extract import extract_pair
from automatch.correspondence import identity
from automatch.llm import LLMConfig
from automatch.deepseek import Client,Limits
from test_deepseek_v1 import Transport,MODELS,reply

class DeepSeekPipelineTests(unittest.TestCase):
    def fixture(self,root):
        c=root/'c';r=root/'rust';c.mkdir();r.mkdir()
        (c/'input.c').write_text('unsigned int increment(unsigned int x){ return x+1; }')
        (r/'lib.rs').write_text('pub fn shifted(y:u32)->u32 { y.wrapping_add(1) }')
        return argparse.Namespace(project='synthetic',c_root=c,rust_root=r,out=root/'out',c_flag=[],llm=True,
            provenance=None,coverage=None,k=2,max_functions=2,max_checks=4,max_agent_calls=4,rounds=1,
            permutations=1,timeout=30,model='auto',api_key_env='TEST_DEEPSEEK_KEY',base_url='https://api.deepseek.com',api_timeout=10)
    def test_missing_authorization_preserves_offline_proof(self):
        with tempfile.TemporaryDirectory() as d:
            args=self.fixture(Path(d))
            with patch('automatch.pipeline.propose') as proposal:self.assertEqual(run(args),0)
            proposal.assert_not_called()
            self.assertTrue((args.out/'ai-skipped.json').exists())
            rows=json.loads((args.out/'results.json').read_text());self.assertEqual(rows[0]['status'],'PROVED_SCOPED_CANDIDATE')
    def test_mock_api_mapping_reaches_real_solver(self):
        with tempfile.TemporaryDirectory() as d:
            args=self.fixture(Path(d));args.authorize_source=True
            cs,rs=extract_pair(args.c_root,args.rust_root);rid=identity(rs[0].to_dict())
            answer={'status':'proposed','rust_entry':rid,'rust_region':[rid],'argument_mapping':[{'c_arg':'x','rust_arg':'y'}],'confidence':.9,'rationale':'Synthetic correspondence hypothesis'}
            transport=Transport(MODELS,reply(json.dumps(answer)),reply('{"accept":true,"reason":"plausible hypothesis"}'))
            config=LLMConfig(source_authorized=True);config._client=Client('mock',authorized=True,limits=Limits(budget_usd=1),opener=transport)
            with patch.dict('os.environ',{'TEST_DEEPSEEK_KEY':'mock'}),patch('automatch.pipeline.LLMConfig',return_value=config):self.assertEqual(run(args),0)
            rows=json.loads((args.out/'results.json').read_text());self.assertEqual(rows[0]['status'],'PROVED_SCOPED_CANDIDATE')
            self.assertEqual(rows[0]['attempts'][0]['origin'],'agent')
            self.assertEqual(json.loads((args.out/'summary.json').read_text())['whole_project_equivalence'],'UNKNOWN')
