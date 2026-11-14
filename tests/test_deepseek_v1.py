import io,json,unittest,urllib.error
from automatch.deepseek import Client,Limits,DeepSeekError
from automatch.semantic_agent import localized_patch,diagnostic_evidence
MODELS={'data':[{'id':n,'context_window':1048576,'max_output_tokens':393216,'effort':{'supported_levels':['low','high','max']}} for n in ['deepseek-flash','deepseek-v4-pro']]}
def reply(value='{}',**extra):return {'choices':[{'message':{'role':'assistant','content':value,**extra},'finish_reason':'tool_calls' if extra.get('tool_calls') else 'stop'}],'usage':{'prompt_tokens':50,'completion_tokens':10,'prompt_cache_hit_tokens':20}}
class Transport:
    def __init__(self,*responses):self.responses=list(responses);self.payloads=[]
    def __call__(self,request,**kw):
        self.payloads.append(json.loads(request.data) if request.data else None);item=self.responses.pop(0)
        if isinstance(item,Exception):raise item
        return io.BytesIO(json.dumps(item).encode())
def client(t,**kw):return Client('unit-test-key',authorized=True,limits=Limits(budget_usd=1,**kw),opener=t,sleep=lambda s:None)
class DeepSeekTests(unittest.TestCase):
    def test_routing_thinking_usage(self):
        t=Transport(MODELS,reply('{"ok":true}'));c=client(t)
        self.assertTrue(c.json([{'role':'user','content':'JSON please'}],task='repair',effort='max')['ok'])
        self.assertEqual(t.payloads[1]['model'],'deepseek-v4-pro');self.assertEqual(t.payloads[1]['reasoning_effort'],'max')
        self.assertGreater(c.report()['budget_committed_usd'],0);self.assertNotIn('unit-test-key',json.dumps(c.report()))
    def test_no_authorization_or_money(self):
        c=Client('key',opener=Transport())
        with self.assertRaises(DeepSeekError):c.json([])
        c.authorized=True;c.opener=Transport(MODELS)
        with self.assertRaises(DeepSeekError):c.json([])
    def test_rate_limit_retry_and_conservative_reservation(self):
        t=Transport(MODELS,urllib.error.HTTPError('u',429,'rate',{'Retry-After':'0'},None),reply());c=client(t);c.json([])
        self.assertEqual(c.requests,3);self.assertGreater(c.spent,c.events[-1]['estimated_peak_cost_usd'])
    def test_timeout_and_auth_error(self):
        c=client(Transport(MODELS,TimeoutError(),TimeoutError()),retries=1)
        with self.assertRaises(DeepSeekError):c.json([])
        c=client(Transport(MODELS,urllib.error.HTTPError('u',401,'secret body',{},None)))
        with self.assertRaisesRegex(DeepSeekError,'HTTP 401'):c.json([])
        self.assertEqual(c.requests,2)
    def test_malformed_json_and_truncation(self):
        for value in ['bad','[]',' ']:
            with self.assertRaises(DeepSeekError):client(Transport(MODELS,reply(value))).json([])
        r=reply();r['choices'][0]['finish_reason']='length'
        with self.assertRaises(DeepSeekError):client(Transport(MODELS,r)).json([])
    def test_tool_history_preserves_reasoning(self):
        call={'id':'one','type':'function','function':{'name':'evidence','arguments':'{"id":1}'}}
        t=Transport(MODELS,reply(None,tool_calls=[call],reasoning_content='opaque history'),reply('{"done":true}'));c=client(t)
        self.assertTrue(c.tool_loop([], [{'type':'function','function':{'name':'evidence'}}],{'evidence':lambda a:{'id':a['id']}},max_turns=2)['done'])
        self.assertEqual(t.payloads[2]['messages'][0]['reasoning_content'],'opaque history');self.assertNotIn('opaque history',json.dumps(c.report()))
    def test_unknown_tool_rejected(self):
        call={'id':'one','function':{'name':'shell','arguments':'{}'}}
        with self.assertRaises(DeepSeekError):client(Transport(MODELS,reply(None,tool_calls=[call]))).tool_loop([],[],{})
    def test_stream_and_disconnect(self):
        raw=b'data: {"choices":[{"delta":{"content":"{}"},"finish_reason":"stop"}]}\n\ndata: [DONE]\n'
        self.assertEqual(Client._stream(io.BytesIO(raw))['choices'][0]['message']['content'],'{}')
        with self.assertRaises(DeepSeekError):Client._stream(io.BytesIO(raw.split(b'data: [DONE]')[0]))
    def test_capabilities_and_context(self):
        with self.assertRaises(DeepSeekError):client(Transport(MODELS)).select(model='deepseek-chat')
        with self.assertRaises(DeepSeekError):client(Transport(MODELS),max_input_bytes=10).json([])
    def test_concurrent_budget(self):
        c=client(Transport(MODELS,reply()),max_requests=2);results=c.concurrent_json([{'messages':[]}]*4)
        self.assertEqual(sum(r['status']=='PROPOSAL' for r in results),1)
    def test_heldout_projection_and_patch_escape(self):
        self.assertEqual(diagnostic_evidence({'status':'UNKNOWN','heldout':'secret'}),{'status':'UNKNOWN'})
        text='fn f() -> i32 { 1 }';f=dict(line=1,column=1,end_line=1,end_column=len(text)+1)
        self.assertEqual(localized_patch(f,text,'1','2'),'fn f() -> i32 { 2 }')
        with self.assertRaises(ValueError):localized_patch(f,text,'1','} fn evil() {')
        with self.assertRaises(ValueError):localized_patch(f,text,'i32','i64')

    def test_fim_and_documentation_guards(self):
        t=Transport(MODELS,{'choices':[{'text':'x + 1','finish_reason':'stop'}]});c=client(t)
        self.assertEqual(c.fim('fn f(x:u32)->u32 {','}'),'x + 1')
        self.assertNotIn('thinking',t.payloads[1])
        with self.assertRaises(DeepSeekError):c.fim('','',max_tokens=5000)
        with self.assertRaises(DeepSeekError):c.documentation(url='http://localhost/secret',authorized=True)
        with self.assertRaises(DeepSeekError):c.documentation(query='LLVM floats')
        t=Transport({'content':'public documentation'});c=client(t)
        c.documentation(url='https://llvm.org/docs/LangRef.html',authorized=True)
        self.assertAlmostEqual(c.spent,.00075)

    def test_memory_mapping_cannot_discard_checked_contract(self):
        from automatch.correspondence import validate_proposal
        c={'params':[{'name':'a'}]};r={'R':{'params':[{'name':'b'}]}}
        proposal={'status':'proposed','rust_entry':'R','rust_region':['R'],'argument_mapping':[{'c_arg':'a','rust_arg':'b'}]}
        with self.assertRaises(ValueError):validate_proposal(proposal,c,r,{'R'},{'R':[{'kind':'logical_state'}]})

    def test_usage_checkpoint_on_failure(self):
        import tempfile
        from pathlib import Path
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'usage.json'
            c=Client('test-key',authorized=True,limits=Limits(budget_usd=1,retries=0),opener=Transport(MODELS,TimeoutError()),report_path=p)
            with self.assertRaises(DeepSeekError):c.json([])
            report=json.loads(p.read_text());self.assertEqual(report['events'][-1]['status'],'NETWORK_ERROR')
            self.assertGreater(report['budget_committed_usd'],0)
            self.assertNotIn('test-key',p.read_text())

    def test_native_children_do_not_inherit_model_key(self):
        import os,tempfile,sys
        from pathlib import Path
        from unittest.mock import patch
        from automatch.verify import _execute
        from automatch.process_env import register
        register('CUSTOM_MODEL_CREDENTIAL')
        with tempfile.TemporaryDirectory() as d, patch.dict(os.environ,{'DEEPSEEK_API_KEY':'private-value','CUSTOM_MODEL_CREDENTIAL':'private-value'}):
            log=Path(d)/'native.log'
            result=_execute([sys.executable,'-c','import os; assert "DEEPSEEK_API_KEY" not in os.environ; assert "CUSTOM_MODEL_CREDENTIAL" not in os.environ; print("clean")'],10,log)
            self.assertEqual(result['returncode'],0);self.assertEqual(log.read_text().strip(),'clean')
