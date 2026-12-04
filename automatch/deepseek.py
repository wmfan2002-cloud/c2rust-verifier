"""Bounded OpenAI-compatible DeepSeek transport with caching and strict token accounting.

Model output is never formal verification evidence. Credentials are never written
to logs, reports, caches, or child compiler/replay processes.
"""
from __future__ import annotations

import concurrent.futures
import hashlib
import http.client
import io
import json
import os
from pathlib import Path
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass

# Conservative peak USD / million tokens (miss_in, cache_hit_in, out). Not an invoice.
PRICES = {
    'deepseek-flash': (0.30, 0.006, 1.20),
    'deepseek-v4-pro': (1.32, 0.044, 3.96),
    'deepseek-chat': (0.27, 0.07, 1.10),
    'deepseek-reasoner': (0.55, 0.14, 2.19),
}
OFFICIAL_BASE_URL = 'https://api.deepseek.com'
DEFAULT_OPENAI_COMPAT_PRICE = (0.30, 0.006, 1.20)
DEFAULT_CONTEXT_WINDOW = 131072
DEFAULT_MAX_OUTPUT_TOKENS = 16384
_CHECKPOINT_LOCK = threading.Lock()


class DeepSeekError(RuntimeError):
    pass


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise DeepSeekError('API redirect refused')


def _normalize_base_url(base_url: str) -> str:
    url = str(base_url or OFFICIAL_BASE_URL).strip().rstrip('/')
    parts = urllib.parse.urlsplit(url)
    if parts.scheme != 'https' or not parts.hostname or parts.username or parts.password or parts.query or parts.fragment:
        raise DeepSeekError('Model endpoint requires a clean HTTPS base URL')
    return url


def _join_endpoint(base_url: str, path: str) -> str:
    """Join OpenAI-compatible endpoint path without duplicating /v1."""
    clean_base = base_url.rstrip('/')
    clean_path = '/' + path.lstrip('/')
    if clean_base.endswith('/v1') and clean_path.startswith('/v1/'):
        clean_path = clean_path[3:]
    return clean_base + clean_path


def _extract_json_object(text: str) -> dict:
    """Parse a strict JSON object, cleanly unwrapping optional markdown ```json fences."""
    if not isinstance(text, str):
        raise ValueError('Non-string content')
    raw = text.strip()
    if raw.startswith('```'):
        lines = raw.splitlines()
        if len(lines) >= 3 and lines[-1].strip() == '```':
            inner = '\n'.join(lines[1:-1]).strip()
            if inner:
                raw = inner
    parsed = json.loads(raw)
    if not isinstance(parsed, dict):
        raise ValueError('Expected JSON object')
    return parsed


class _KeepAliveResponse:
    """File-like context manager wrapping an http.client.HTTPResponse."""

    def __init__(self, conn: http.client.HTTPSConnection, resp: http.client.HTTPResponse):
        self._conn = conn
        self._resp = resp

    def read(self, amt: int | None = None) -> bytes:
        return self._resp.read(amt) if amt is not None else self._resp.read()

    def __iter__(self):
        while True:
            line = self._resp.readline()
            if not line:
                break
            yield line

    def close(self) -> None:
        try:
            self._resp.close()
        finally:
            self._conn.close()

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc, tb):
        self.close()
        return False


class _HTTPSKeepAliveOpener:
    """Verified-TLS HTTPS opener using http.client directly without Connection: close.

    Standard urllib.request injects `Connection: close` on every request, which
    causes nginx/new-api OpenAI-compatible proxies to prematurely drop connections
    (`RemoteDisconnected`). This opener preserves verified TLS and refuses redirects
    without requiring external HTTP dependencies.
    """

    def __init__(self, ssl_context):
        self._ssl_context = ssl_context

    def __call__(self, request: urllib.request.Request, timeout: float = 120):
        parts = urllib.parse.urlsplit(request.full_url)
        if parts.scheme != 'https' or not parts.hostname:
            raise DeepSeekError('Only HTTPS endpoints are permitted')
        port = parts.port or 443
        target = parts.path or '/'
        if parts.query:
            target += '?' + parts.query
        headers = {k: v for k, v in request.header_items()}
        headers.setdefault('Accept', 'application/json')
        headers.setdefault('User-Agent', 'c2rust-verifier/1.7')
        body = request.data
        method = request.get_method()
        conn = http.client.HTTPSConnection(parts.hostname, port, timeout=timeout, context=self._ssl_context)
        try:
            conn.request(method, target, body=body, headers=headers)
            resp = conn.getresponse()
        except Exception:
            conn.close()
            raise
        if 300 <= resp.status < 400:
            resp.close()
            conn.close()
            raise DeepSeekError('API redirect refused')
        if resp.status >= 400:
            err_body = resp.read(65536)
            hdrs = resp.headers
            status = resp.status
            reason = resp.reason
            resp.close()
            conn.close()
            raise urllib.error.HTTPError(request.full_url, status, reason, hdrs, io.BytesIO(err_body))
        return _KeepAliveResponse(conn, resp)


@dataclass
class Limits:
    max_requests: int = 12
    retries: int = 2
    concurrency: int = 2
    max_tokens: int = 4096
    max_input_bytes: int = 100000
    timeout: float = 120
    budget_usd: float = 0.0

    def __post_init__(self):
        if any(type(x) != int or x < 1 for x in (self.max_requests, self.concurrency, self.max_tokens, self.max_input_bytes)):
            raise ValueError('positive integer limits required')
        if not 0 <= self.retries <= 8 or not 0 < self.timeout <= 600 or not 0 <= self.budget_usd <= 1000:
            raise ValueError('invalid API resource limits')


class Client:
    def __init__(
        self,
        key,
        *,
        base_url: str = OFFICIAL_BASE_URL,
        limits=None,
        authorized=False,
        opener=None,
        sleep=time.sleep,
        report_path=None,
        cache_dir=None,
        enable_cache: bool | None = None,
    ):
        from .llm import _ssl_context
        self.key = key
        self.base_url = _normalize_base_url(base_url)
        self.is_official = self.base_url.rstrip('/') == OFFICIAL_BASE_URL
        self.limits = limits or Limits()
        self.authorized = authorized
        self.opener = opener or _HTTPSKeepAliveOpener(_ssl_context())
        self.sleep = sleep
        self.lock = threading.RLock()
        self.slots = threading.BoundedSemaphore(self.limits.concurrency)
        self.models = None
        self.events = []
        self.spent = 0.0
        self.requests = 0
        self.report_path = report_path
        self.cache_dir = Path(cache_dir).resolve() if cache_dir else None
        self.enable_cache = (self.cache_dir is not None) if enable_cache is None else bool(enable_cache)
        if self.cache_dir is not None and self.enable_cache:
            self.cache_dir.mkdir(parents=True, exist_ok=True)
        self._mem_cache: dict[str, dict] = {}
        self.cache_hits = 0
        self.prompt_tokens = 0
        self.completion_tokens = 0
        self.total_tokens = 0
        self.cached_prompt_tokens = 0
        self.reasoning_tokens = 0
        self.total_elapsed_s = 0.0

    def _price_tuple(self, model: str) -> tuple[float, float, float] | None:
        key = str(model or '').strip().lower()
        if key in PRICES:
            if self.is_official and model not in {'deepseek-flash', 'deepseek-v4-pro'}:
                return None
            return PRICES[key]
        if not self.is_official:
            return DEFAULT_OPENAI_COMPAT_PRICE
        return None

    def usage_summary(self) -> dict:
        with self.lock:
            return {
                'requests': self.requests,
                'cache_hits': self.cache_hits,
                'prompt_tokens': self.prompt_tokens,
                'completion_tokens': self.completion_tokens,
                'total_tokens': self.total_tokens,
                'cached_prompt_tokens': self.cached_prompt_tokens,
                'reasoning_tokens': self.reasoning_tokens,
                'total_elapsed_s': round(self.total_elapsed_s, 4),
                'budget_committed_usd': round(self.spent, 6),
                'budget_limit_usd': self.limits.budget_usd,
            }

    @property
    def usage(self) -> dict:
        return self.usage_summary()

    def report(self):
        with self.lock:
            return {
                'schema': 'deepseek.usage.v1',
                'base_url': self.base_url,
                'requests': self.requests,
                'cache_hits': self.cache_hits,
                'usage_totals': self.usage_summary(),
                'budget_committed_usd': self.spent,
                'budget_limit_usd': self.limits.budget_usd,
                'pricing': 'peak upper estimate, 2026-11-11; not invoice',
                'events': list(self.events),
                'models': self.models,
                'repository_equivalence': 'UNKNOWN',
            }

    def checkpoint(self):
        if self.report_path:
            payload = json.dumps(self.report(), indent=2)
            with _CHECKPOINT_LOCK:
                path = Path(self.report_path)
                path.parent.mkdir(parents=True, exist_ok=True)
                temporary = path.with_suffix(f'.tmp.{os.getpid()}.{threading.get_ident()}')
                temporary.write_text(payload, encoding='utf-8')
                temporary.replace(path)

    def _cache_key(self, payload: dict) -> str:
        canonical = json.dumps({'base_url': self.base_url, 'payload': payload}, sort_keys=True, separators=(',', ':'), ensure_ascii=False)
        return hashlib.sha256(canonical.encode('utf-8')).hexdigest()

    def _cache_get(self, key: str) -> dict | None:
        if not self.enable_cache:
            return None
        with self.lock:
            if key in self._mem_cache:
                return json.loads(json.dumps(self._mem_cache[key]))
        if self.cache_dir is not None:
            fp = self.cache_dir / key[:2] / f'{key}.json'
            if fp.is_file():
                try:
                    blob = json.loads(fp.read_text(encoding='utf-8'))
                    if isinstance(blob, dict) and blob.get('key') == key and isinstance(blob.get('message'), dict):
                        with self.lock:
                            self._mem_cache[key] = blob['message']
                        return json.loads(json.dumps(blob['message']))
                except Exception:
                    return None
        return None

    def _cache_put(self, key: str, message: dict) -> None:
        if not self.enable_cache or not isinstance(message, dict):
            return
        # Never persist credential strings
        serialized = json.dumps(message, ensure_ascii=False)
        if self.key and self.key in serialized:
            return
        clean_msg = json.loads(serialized)
        with self.lock:
            self._mem_cache[key] = clean_msg
        if self.cache_dir is not None:
            fp = self.cache_dir / key[:2] / f'{key}.json'
            fp.parent.mkdir(parents=True, exist_ok=True)
            tmp = fp.with_suffix(f'.tmp.{os.getpid()}.{threading.get_ident()}')
            tmp.write_text(json.dumps({'key': key, 'message': clean_msg}, indent=2) + '\n', encoding='utf-8')
            tmp.replace(fp)

    def _record_usage(self, event: dict, usage: dict, model: str | None, reserve: float) -> None:
        prompt = usage.get('prompt_tokens')
        output = usage.get('completion_tokens')
        if not (type(prompt) is int and prompt >= 0 and type(output) is int and output >= 0):
            return
        hit = usage.get('prompt_cache_hit_tokens')
        if not (type(hit) is int and 0 <= hit <= prompt):
            details = usage.get('prompt_tokens_details') or {}
            c_tok = details.get('cached_tokens', 0) if isinstance(details, dict) else 0
            hit = c_tok if (type(c_tok) is int and 0 <= c_tok <= prompt) else 0
        c_details = usage.get('completion_tokens_details') or {}
        r_tok = c_details.get('reasoning_tokens', 0) if isinstance(c_details, dict) else 0
        if not (type(r_tok) is int and r_tok >= 0):
            r_tok = 0
        tot = usage.get('total_tokens')
        if not (type(tot) is int and tot >= prompt + output):
            tot = prompt + output

        prices = self._price_tuple(model) if model else None
        cost = None
        if prices is not None:
            miss_rate, hit_rate, out_rate = prices
            cost = ((prompt - hit) * miss_rate + hit * hit_rate + output * out_rate) / 1e6

        with self.lock:
            self.prompt_tokens += prompt
            self.completion_tokens += output
            self.total_tokens += tot
            self.cached_prompt_tokens += hit
            self.reasoning_tokens += r_tok
            if cost is not None:
                self.spent += cost - reserve
        event['usage'] = usage
        if cost is not None:
            event['estimated_peak_cost_usd'] = cost

    def _request(self, path, payload=None, *, reserve=0.0, model=None, stream=False):
        if not self.key:
            raise DeepSeekError('No API key configured')
        body = None if payload is None else json.dumps(payload, ensure_ascii=False).encode('utf-8')
        if body is not None and self.key.encode('utf-8') in body:
            raise DeepSeekError('Credential detected in request content')
        url = _join_endpoint(self.base_url, path)
        for attempt in range(self.limits.retries + 1):
            with self.slots:
                with self.lock:
                    if self.requests >= self.limits.max_requests:
                        raise DeepSeekError('API request budget exhausted')
                    if self.spent + reserve > self.limits.budget_usd:
                        raise DeepSeekError('API spending budget exhausted')
                    self.requests += 1
                    self.spent += reserve
                    event = {
                        'request': self.requests,
                        'endpoint': path,
                        'model': model,
                        'attempt': attempt,
                        'reserved_usd': reserve,
                        'request_sha256': hashlib.sha256(body or b'').hexdigest(),
                    }
                    self.events.append(event)
                    self.checkpoint()
                start = time.monotonic()
                request = urllib.request.Request(
                    url,
                    data=body,
                    headers={
                        'Authorization': 'Bearer ' + self.key,
                        'Content-Type': 'application/json',
                        'Accept': 'application/json',
                        'User-Agent': 'c2rust-verifier/1.7',
                    },
                )
                try:
                    with self.opener(request, timeout=self.limits.timeout) as response:
                        data = self._stream(response) if stream else json.loads(response.read(8000000))
                    if not isinstance(data, dict):
                        raise DeepSeekError('Unexpected API response shape')
                    usage = data.get('usage')
                    if isinstance(usage, dict):
                        self._record_usage(event, usage, model, reserve)
                    event['status'] = 'OK'
                    return data
                except urllib.error.HTTPError as exc:
                    event['status'] = 'HTTP_' + str(exc.code)
                    retry = exc.code in {429, 500, 502, 503, 504}
                    delay_hdr = exc.headers.get('Retry-After', '') if exc.headers else ''
                    delay = min(float(delay_hdr), 30.0) if delay_hdr.replace('.', '', 1).isdigit() else min(2 ** attempt, 16)
                    if not retry or attempt == self.limits.retries:
                        raise DeepSeekError('API HTTP ' + str(exc.code)) from None
                except (urllib.error.URLError, http.client.HTTPException, TimeoutError, OSError):
                    event['status'] = 'NETWORK_ERROR'
                    delay = min(2 ** attempt, 16)
                    if attempt == self.limits.retries:
                        raise DeepSeekError('API network/timeout failure') from None
                except (ValueError, KeyError, TypeError):
                    event['status'] = 'MALFORMED_RESPONSE'
                    raise DeepSeekError('Malformed API response') from None
                finally:
                    elapsed = round(time.monotonic() - start, 4)
                    event['elapsed_s'] = elapsed
                    with self.lock:
                        self.total_elapsed_s += elapsed
                    self.checkpoint()
            # Failed attempts retain the reservation because billing is unknown.
            self.sleep(delay)
        raise DeepSeekError('Retry limit reached')

    @staticmethod
    def _stream(response):
        message = {'role': 'assistant', 'content': '', 'reasoning_content': ''}
        reasoning_alt = ''
        calls = {}
        usage = None
        finish = None
        size = 0
        done = False
        for line in response:
            size += len(line)
            if size > 8000000:
                raise DeepSeekError('Stream exceeds response limit')
            if not line.startswith(b'data:'):
                continue
            raw = line[5:].strip()
            if raw == b'[DONE]':
                done = True
                break
            chunk = json.loads(raw)
            usage = chunk.get('usage') or usage
            for choice in chunk.get('choices', []):
                delta = choice.get('delta', {})
                finish = choice.get('finish_reason') or finish
                for key in ('content', 'reasoning_content'):
                    message[key] += delta.get(key) or ''
                if delta.get('reasoning'):
                    reasoning_alt += delta.get('reasoning') or ''
                for item in delta.get('tool_calls', []):
                    call = calls.setdefault(item['index'], {'id': '', 'type': 'function', 'function': {'name': '', 'arguments': ''}})
                    if item.get('id'):
                        call['id'] = item['id']
                    for key in ('name', 'arguments'):
                        call['function'][key] += item.get('function', {}).get(key, '')
        if not done:
            raise DeepSeekError('Incomplete API stream')
        if reasoning_alt:
            message['reasoning'] = reasoning_alt
        if calls:
            message['tool_calls'] = [calls[k] for k in sorted(calls)]
        return {'choices': [{'message': message, 'finish_reason': finish}], 'usage': usage}

    def discover(self):
        with self.lock:
            if self.models is None:
                rows = self._request('/models').get('data')
                if not isinstance(rows, list) or any(not isinstance(r, dict) or not isinstance(r.get('id'), str) for r in rows):
                    raise DeepSeekError('Malformed model inventory')
                self.models = {r['id']: r for r in rows}
            return self.models

    def select(self, task='matching', model='auto', effort='high'):
        models = self.discover()
        if model == 'auto':
            if self.is_official:
                selected = 'deepseek-v4-pro' if task in {'repair', 'diagnosis', 'difficult', 'contract'} else 'deepseek-flash'
            else:
                # Prefer DeepSeek-Flash (case-insensitive) if present, else first discovered model
                by_lower = {mid.lower(): mid for mid in models}
                selected = by_lower.get('deepseek-flash') or next(iter(models.keys()), '')
        else:
            if model in models:
                selected = model
            else:
                by_lower = {mid.lower(): mid for mid in models}
                selected = by_lower.get(model.lower(), model)

        prices = self._price_tuple(selected)
        if selected not in models or prices is None:
            raise DeepSeekError('Requested model unavailable or pricing not configured')

        meta = models[selected]
        if self.is_official or 'effort' in meta:
            if effort != 'none' and effort not in meta.get('effort', {}).get('supported_levels', []):
                raise DeepSeekError('Reasoning capability not established by model metadata')
        max_out = meta.get('max_output_tokens')
        if max_out is not None and self.limits.max_tokens > max_out:
            raise DeepSeekError('Output limit exceeds discovered capacity')
        return selected

    def chat(self, messages, *, task='matching', model='auto', effort='high', tools=None, stream=False, json_mode=True, use_cache=True):
        if not self.authorized:
            raise DeepSeekError('Source transmission not authorized')
        selected = self.select(task, model, effort)
        meta = self.models[selected]
        payload = {
            'model': selected,
            'messages': messages,
            'max_tokens': self.limits.max_tokens,
            'stream': stream,
        }
        # Only include DeepSeek-proprietary reasoning/thinking fields when on official
        # endpoint or explicitly advertised by model metadata.
        if self.is_official or 'effort' in meta:
            payload['reasoning_effort'] = effort
            payload['thinking'] = {'type': 'disabled' if effort == 'none' else 'enabled'}
        if tools:
            payload['tools'] = tools
            if not self.is_official:
                payload['tool_choice'] = 'auto'
        # OpenAI-compatible vLLM/new-api gateways work best when response_format is omitted
        # on turns where tools may be invoked, and enforced on final JSON-only turns.
        if json_mode and (self.is_official or not tools):
            payload['response_format'] = {'type': 'json_object'}
        if stream:
            payload['stream_options'] = {'include_usage': True}

        size = len(json.dumps(payload, ensure_ascii=False).encode('utf-8'))
        if size > self.limits.max_input_bytes:
            raise DeepSeekError('Input budget exceeded; no silent truncation')
        # UTF-8 bytes plus generous framing reserve. Deliberately conservative.
        upper = size + 4096
        ctx_window = meta.get('context_window')
        if ctx_window is None:
            ctx_window = 0 if self.is_official else DEFAULT_CONTEXT_WINDOW
        if upper + self.limits.max_tokens > ctx_window:
            raise DeepSeekError('Context limit exceeded')

        cache_key = None
        if use_cache and self.enable_cache and not stream:
            cache_key = self._cache_key(payload)
            cached = self._cache_get(cache_key)
            if cached is not None:
                with self.lock:
                    self.cache_hits += 1
                    self.events.append({
                        'request': self.requests,
                        'endpoint': '/chat/completions',
                        'model': selected,
                        'status': 'CACHE_HIT',
                        'cache_key': cache_key[:16],
                    })
                    self.checkpoint()
                return cached

        prices = self._price_tuple(selected)
        reserve = (upper * prices[0] + self.limits.max_tokens * prices[2]) / 1e6
        result = self._request('/chat/completions', payload, reserve=reserve, model=selected, stream=stream)
        try:
            choice = result['choices'][0]
            message = choice['message']
            if choice['finish_reason'] not in {'stop', 'tool_calls'}:
                raise DeepSeekError('Incomplete model output')
            if not isinstance(message, dict):
                raise DeepSeekError('Malformed assistant message')
            if cache_key is not None:
                self._cache_put(cache_key, message)
            return message
        except (KeyError, IndexError, TypeError):
            raise DeepSeekError('Malformed completion') from None

    def json(self, messages, **kwargs):
        msg = self.chat(messages, **kwargs)
        if msg.get('tool_calls'):
            raise DeepSeekError('Unexpected tool call')
        try:
            return _extract_json_object(msg['content'])
        except (ValueError, KeyError, TypeError):
            raise DeepSeekError('Invalid JSON output') from None

    def tool_loop(self, messages, tools, handlers, *, max_turns=4, **kwargs):
        history = list(messages)
        for turn in range(max_turns):
            turn_kwargs = dict(kwargs)
            # Only force json_mode if no tools remain or on official endpoint
            if not self.is_official and tools:
                turn_kwargs.setdefault('json_mode', False)
            msg = self.chat(history, tools=tools, **turn_kwargs)
            # Keep assistant message cleanly formatted for OpenAI/DeepSeek multi-turn tool history
            hist_msg = {'role': 'assistant', 'content': msg.get('content')}
            if msg.get('tool_calls'):
                hist_msg['tool_calls'] = msg['tool_calls']
            if msg.get('reasoning_content') is not None:
                hist_msg['reasoning_content'] = msg['reasoning_content']
            if msg.get('reasoning') is not None:
                hist_msg['reasoning'] = msg['reasoning']
            history.append(hist_msg)

            calls = msg.get('tool_calls')
            if not calls:
                try:
                    return _extract_json_object(msg['content'])
                except (ValueError, KeyError, TypeError):
                    raise DeepSeekError('Invalid final tool-loop JSON') from None
            if not isinstance(calls, list) or len(calls) > 8:
                raise DeepSeekError('Invalid tool-call batch')
            seen = set()
            for call in calls:
                try:
                    name = call['function']['name']
                    cid = call['id']
                    raw_args = call['function'].get('arguments', '{}')
                    args = json.loads(raw_args) if isinstance(raw_args, str) and raw_args.strip() else ({} if not raw_args else raw_args)
                    if name not in handlers or not isinstance(args, dict) or not isinstance(cid, str) or not cid or cid in seen:
                        raise ValueError()
                    seen.add(cid)
                    value = handlers[name](args)
                except (ValueError, KeyError, TypeError):
                    raise DeepSeekError('Tool call rejected by allowlist/schema') from None
                history.append({'role': 'tool', 'tool_call_id': cid, 'content': json.dumps(value, ensure_ascii=False)})
        raise DeepSeekError('Tool turn budget exhausted')

    def concurrent_json(self, jobs):
        def run(job):
            try:
                return {'status': 'PROPOSAL', 'value': self.json(**job)}
            except DeepSeekError as exc:
                return {'status': 'SKIPPED', 'reason': str(exc)}
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.limits.concurrency) as pool:
            return list(pool.map(run, jobs))

    def fim(self, prefix, suffix, *, model='deepseek-flash', max_tokens=512):
        if not self.authorized:
            raise DeepSeekError('Source transmission not authorized')
        selected = self.select('repair', model, 'none')
        if not 1 <= max_tokens <= min(4096, self.limits.max_tokens):
            raise DeepSeekError('FIM output limit must be 1..4096')
        if not isinstance(prefix, str) or not isinstance(suffix, str):
            raise DeepSeekError('FIM requires strings')
        size = len((prefix + suffix).encode('utf-8')) + 4096
        if size > self.limits.max_input_bytes:
            raise DeepSeekError('FIM input budget exceeded')
        prices = self._price_tuple(selected)
        reserve = (size * prices[0] + max_tokens * prices[2]) / 1e6
        data = self._request('/beta/completions', {'model': selected, 'prompt': prefix, 'suffix': suffix, 'max_tokens': max_tokens}, reserve=reserve, model=selected)
        try:
            choice = data['choices'][0]
            if choice['finish_reason'] != 'stop' or not isinstance(choice['text'], str):
                raise DeepSeekError('Incomplete FIM output')
            return choice['text']
        except (KeyError, IndexError, TypeError):
            raise DeepSeekError('Malformed FIM output') from None

    def documentation(self, *, query=None, url=None, authorized=False):
        from urllib.parse import urlsplit
        if not authorized:
            raise DeepSeekError('Documentation request authorization required')
        if (query is None) == (url is None):
            raise DeepSeekError('Supply one documentation query or URL')
        domains = {'doc.rust-lang.org', 'llvm.org', 'api-docs.deepseek.com', 'cvc5.github.io'}
        if url is not None:
            part = urlsplit(url)
            if part.scheme != 'https' or part.hostname not in domains or part.username or part.password or part.query or part.fragment:
                raise DeepSeekError('Documentation URL outside allowlist')
            path = '/v1/tools/fetch'
            body = {'url': url}
        else:
            if not isinstance(query, str) or not 1 <= len(query) <= 80 or any(c in query for c in '\n{};'):
                raise DeepSeekError('Invalid public documentation query')
            path = '/v1/tools/search'
            body = {'query': query + ' site:doc.rust-lang.org OR site:llvm.org', 'count': 3, 'need_content': True}
        return self._request(path, body, reserve=0.00075)
