"""Unit tests for OpenAI-compatible DeepSeek integration, caching, contract generation, and multi-tool calling."""
from __future__ import annotations

import io
import json
import tempfile
import unittest
from pathlib import Path

from automatch.deepseek import Client, DeepSeekError, Limits, _extract_json_object, _join_endpoint
from automatch.llm import LLMConfig, complete
from automatch.semantic_agent import diagnose_with_tools, propose_contract

OPENAI_MODELS = {
    'data': [
        {
            'id': 'DeepSeek-Flash',
            'object': 'model',
            'created': 1626777600,
            'owned_by': 'advanced_custom',
        }
    ],
    'object': 'list',
}


def openai_reply(content='{}', *, tool_calls=None, reasoning='brief thought', cached=12, reasoning_toks=18):
    msg = {'role': 'assistant', 'content': content}
    if tool_calls is not None:
        msg['tool_calls'] = tool_calls
    if reasoning is not None:
        msg['reasoning'] = reasoning
    return {
        'choices': [{'message': msg, 'finish_reason': 'tool_calls' if tool_calls else 'stop'}],
        'usage': {
            'prompt_tokens': 120,
            'completion_tokens': 40,
            'total_tokens': 160,
            'prompt_tokens_details': {'cached_tokens': cached},
            'completion_tokens_details': {'reasoning_tokens': reasoning_toks},
        },
    }


class MockOpenAITransport:
    def __init__(self, *responses):
        self.responses = list(responses)
        self.urls = []
        self.payloads = []

    def __call__(self, request, **kw):
        self.urls.append(request.full_url)
        self.payloads.append(json.loads(request.data) if request.data else None)
        item = self.responses.pop(0)
        if isinstance(item, Exception):
            raise item
        return io.BytesIO(json.dumps(item).encode('utf-8'))


class TestOpenAICompatDeepSeek(unittest.TestCase):
    def test_endpoint_joining_and_https_required(self):
        self.assertEqual(_join_endpoint('https://gateway.example.invalid:3443/v1', '/models'), 'https://gateway.example.invalid:3443/v1/models')
        self.assertEqual(_join_endpoint('https://gateway.example.invalid:3443/v1', '/v1/chat/completions'), 'https://gateway.example.invalid:3443/v1/chat/completions')
        self.assertEqual(_join_endpoint('https://api.deepseek.com', '/chat/completions'), 'https://api.deepseek.com/chat/completions')
        with self.assertRaises(DeepSeekError):
            Client('k', base_url='http://gateway.example.invalid:3443/v1')

    def test_openai_compat_discovery_usage_and_response_cache(self):
        with tempfile.TemporaryDirectory() as td:
            tr = MockOpenAITransport(OPENAI_MODELS, openai_reply('```json\n{"ok": true}\n```'))
            c = Client(
                'secret-test-key',
                base_url='https://gateway.example.invalid:3443/v1',
                authorized=True,
                limits=Limits(budget_usd=1.0),
                opener=tr,
                cache_dir=Path(td) / 'api-cache',
            )
            r1 = c.json([{'role': 'user', 'content': 'return json'}], model='DeepSeek-Flash')
            self.assertEqual(r1, {'ok': True})
            self.assertEqual(tr.urls[0], 'https://gateway.example.invalid:3443/v1/models')
            self.assertEqual(tr.urls[1], 'https://gateway.example.invalid:3443/v1/chat/completions')
            # Proprietary DeepSeek fields must NOT be sent on generic OpenAI-compat model metadata
            self.assertNotIn('thinking', tr.payloads[1])
            self.assertNotIn('reasoning_effort', tr.payloads[1])
            # Exact token usage accounting
            u = c.usage_summary()
            self.assertEqual(u['prompt_tokens'], 120)
            self.assertEqual(u['completion_tokens'], 40)
            self.assertEqual(u['cached_prompt_tokens'], 12)
            self.assertEqual(u['reasoning_tokens'], 18)

            # Second identical call hits disk/memory cache with ZERO extra network calls
            r2 = c.json([{'role': 'user', 'content': 'return json'}], model='DeepSeek-Flash')
            self.assertEqual(r2, {'ok': True})
            self.assertEqual(len(tr.urls), 2)
            self.assertEqual(c.usage_summary()['cache_hits'], 1)
            self.assertNotIn('secret-test-key', json.dumps(c.report()))

    def test_stream_preserves_openai_reasoning_field(self):
        raw = (
            b'data: {"choices":[{"delta":{"reasoning":"step1 "},"finish_reason":null}]}\n\n'
            b'data: {"choices":[{"delta":{"content":"{\\"v\\":1}"},"finish_reason":"stop"}]}\n\n'
            b'data: [DONE]\n'
        )
        out = Client._stream(io.BytesIO(raw))
        msg = out['choices'][0]['message']
        self.assertEqual(msg['content'], '{"v":1}')
        self.assertEqual(msg['reasoning'], 'step1 ')

    def test_multi_tool_diagnosis_and_allowlist(self):
        tc1 = [{'id': 'call_1', 'type': 'function', 'function': {'name': 'get_verification_evidence', 'arguments': '{"section":"summary"}'}}]
        tc2 = [{'id': 'call_2', 'type': 'function', 'function': {'name': 'get_source_snippets', 'arguments': '{"language":"rust"}'}}]
        final = json.dumps({'category': 'semantic', 'explanation': 'Off-by-one return', 'next_action': 'Replace +2 with +1'})
        tr = MockOpenAITransport(OPENAI_MODELS, openai_reply(None, tool_calls=tc1), openai_reply(None, tool_calls=tc2), openai_reply(final))
        cfg = LLMConfig(base_url='https://gateway.example.invalid:3443/v1', model='DeepSeek-Flash', api_key='unit-test-secret-key', source_authorized=True, budget_usd=1.0)
        cfg._client = Client('unit-test-secret-key', base_url=cfg.base_url, authorized=True, limits=Limits(budget_usd=1.0), opener=tr)
        diag = diagnose_with_tools(
            {'status': 'DIFFERENT', 'reason': 'return mismatch', 'heldout_secret': 'DO_NOT_EXPOSE'},
            {'name': 'inc', 'file': 'a.c', 'params': [{'name': 'x', 'type': 'int'}], 'return_type': 'int', 'body': '{ return x + 1; }'},
            {'name': 'inc', 'file': 'lib.rs', 'params': [{'name': 'x', 'type': 'i32'}], 'return_type': 'i32', 'body': '{ x + 2 }'},
            cfg,
        )
        self.assertEqual(diag['category'], 'semantic')
        self.assertEqual(diag['evidence_status'], 'UNVERIFIED_SUGGESTION')
        self.assertFalse(diag['changes_verdict'])
        self.assertEqual(len(diag['tools_called']), 2)
        self.assertNotIn('DO_NOT_EXPOSE', json.dumps(tr.payloads))

    def test_contract_generation_validates_and_filters_unsafe_ranges(self):
        # Model proposes one invalid out-of-range i8 contract, one inverted range, and one valid i32 range
        model_json = json.dumps({
            'contracts': [
                {'ranges': [{'arg_index': 0, 'min': -500, 'max': 500}], 'rationale': 'exceeds i8'},
                {'ranges': [{'arg_index': 1, 'min': 10, 'max': 5}], 'rationale': 'inverted'},
                {'ranges': [{'arg_index': 0, 'min': -10, 'max': 10}, {'arg_index': 1, 'min': 1, 'max': 100}], 'rationale': 'no overflow or div0'},
            ]
        })
        tr = MockOpenAITransport(OPENAI_MODELS, openai_reply(model_json))
        cfg = LLMConfig(base_url='https://gateway.example.invalid:3443/v1', model='DeepSeek-Flash', api_key='unit-test-secret-key', source_authorized=True, budget_usd=1.0)
        cfg._client = Client('unit-test-secret-key', base_url=cfg.base_url, authorized=True, limits=Limits(budget_usd=1.0), opener=tr)
        c_fn = {'name': 'f', 'file': 'a.c', 'params': [{'name': 'a', 'type': 'int8_t'}, {'name': 'b', 'type': 'int'}], 'return_type': 'int', 'body': '{ return a / b; }'}
        r_fn = {'name': 'f', 'file': 'lib.rs', 'params': [{'name': 'a', 'type': 'i8'}, {'name': 'b', 'type': 'i32'}], 'return_type': 'i32', 'body': '{ (a as i32) / b }'}
        props = propose_contract(c_fn, r_fn, {'status': 'UNKNOWN', 'reason': 'division by zero'}, cfg, loop_bound=16)
        self.assertEqual(len(props), 1)
        self.assertEqual(props[0]['contract']['inputs']['ranges'], [{'arg_index': 0, 'min': -10, 'max': 10}, {'arg_index': 1, 'min': 1, 'max': 100}])
        self.assertEqual(props[0]['evidence_status'], 'UNVERIFIED_PROPOSAL')
        self.assertTrue(props[0]['requires_independent_smt_proof'])

    def test_extract_json_rejects_malformed_and_non_dict(self):
        self.assertEqual(_extract_json_object('```json\n{"a": 1}\n```'), {'a': 1})
        for bad in ('bad', '[]', ' ', '123', '```json\n[]\n```'):
            with self.assertRaises(ValueError):
                _extract_json_object(bad)

    def test_concurrent_checkpoint_writes_are_race_free(self):
        import concurrent.futures
        with tempfile.TemporaryDirectory() as td:
            rpt = Path(td) / 'shared-usage.json'
            clients = [
                Client(
                    'unit-test-secret-key',
                    base_url='https://gateway.example.invalid:3443/v1',
                    authorized=True,
                    limits=Limits(budget_usd=1.0),
                    opener=MockOpenAITransport(OPENAI_MODELS, openai_reply('{"ok":true}')),
                    report_path=rpt,
                )
                for _ in range(4)
            ]
            with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
                out = list(pool.map(lambda c: c.json([{'role': 'user', 'content': 'hi'}], model='DeepSeek-Flash'), clients))
            self.assertTrue(all(x == {'ok': True} for x in out))
            self.assertTrue(rpt.is_file())
            parsed = json.loads(rpt.read_text(encoding='utf-8'))
            self.assertEqual(parsed['schema'], 'deepseek.usage.v1')
            self.assertNotIn('unit-test-secret-key', rpt.read_text(encoding='utf-8'))


if __name__ == '__main__':
    unittest.main()
