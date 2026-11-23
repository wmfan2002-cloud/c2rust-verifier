"""Bounded official DeepSeek transport. Model output is never verification evidence."""
from __future__ import annotations
import concurrent.futures
import hashlib
import json
import threading
import time
import urllib.error
import urllib.request
from dataclasses import dataclass, field

# Conservative peak USD / million tokens, verified 2026-11-11. Not an invoice.
PRICES={'deepseek-flash':(0.30,0.006,1.20),'deepseek-v4-pro':(1.32,0.044,3.96)}

class DeepSeekError(RuntimeError): pass

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *args, **kwargs):
        raise DeepSeekError('API redirect refused')

@dataclass
class Limits:
    max_requests:int=12
    retries:int=2
    concurrency:int=2
    max_tokens:int=4096
    max_input_bytes:int=100000
    timeout:float=120
    budget_usd:float=0.0
    def __post_init__(self):
        if any(type(x)!=int or x<1 for x in (self.max_requests,self.concurrency,self.max_tokens,self.max_input_bytes)):
            raise ValueError('positive integer limits required')
        if not 0<=self.retries<=8 or not 0<self.timeout<=600 or not 0<=self.budget_usd<=1000:
            raise ValueError('invalid API resource limits')

class Client:
    def __init__(self,key,*,limits=None,authorized=False,opener=None,sleep=time.sleep,report_path=None):
        from .llm import _ssl_context
        self.key=key;self.limits=limits or Limits();self.authorized=authorized
        self.opener=opener or urllib.request.build_opener(NoRedirect(),urllib.request.HTTPSHandler(context=_ssl_context())).open
        self.sleep=sleep;self.lock=threading.RLock();self.slots=threading.BoundedSemaphore(self.limits.concurrency)
        self.models=None;self.events=[];self.spent=0.;self.requests=0;self.report_path=report_path

    def report(self):
        with self.lock:
            return {'schema':'deepseek.usage.v1','requests':self.requests,'budget_committed_usd':self.spent,
                    'budget_limit_usd':self.limits.budget_usd,'pricing':'peak upper estimate, 2026-11-11; not invoice',
                    'events':list(self.events),'models':self.models,'repository_equivalence':'UNKNOWN'}

    def checkpoint(self):
        if self.report_path:
            from pathlib import Path
            with self.lock:
                path=Path(self.report_path);path.parent.mkdir(parents=True,exist_ok=True)
                temporary=path.with_suffix('.tmp');temporary.write_text(json.dumps(self.report(),indent=2));temporary.replace(path)

    def _request(self,path,payload=None,*,reserve=0.,model=None,stream=False):
        if not self.key:raise DeepSeekError('No API key configured')
        body=None if payload is None else json.dumps(payload,ensure_ascii=False).encode()
        if body is not None and self.key.encode() in body:raise DeepSeekError('Credential detected in request content')
        for attempt in range(self.limits.retries+1):
            with self.slots:
                with self.lock:
                    if self.requests>=self.limits.max_requests:raise DeepSeekError('API request budget exhausted')
                    if self.spent+reserve>self.limits.budget_usd:raise DeepSeekError('API spending budget exhausted')
                    self.requests+=1;self.spent+=reserve
                    event={'request':self.requests,'endpoint':path,'model':model,'attempt':attempt,
                           'reserved_usd':reserve,'request_sha256':hashlib.sha256(body or b'').hexdigest()}
                    self.events.append(event)
                    self.checkpoint()
                start=time.monotonic()
                request=urllib.request.Request('https://api.deepseek.com'+path,data=body,
                      headers={'Authorization':'Bearer '+self.key,'Content-Type':'application/json'})
                try:
                    with self.opener(request,timeout=self.limits.timeout) as response:
                        data=self._stream(response) if stream else json.loads(response.read(8000000))
                    if not isinstance(data,dict):raise DeepSeekError('Unexpected API response shape')
                    usage=data.get('usage')
                    if model and isinstance(usage,dict):
                        prompt=usage.get('prompt_tokens');output=usage.get('completion_tokens');hit=usage.get('prompt_cache_hit_tokens',0)
                        if all(type(v)==int and v>=0 for v in (prompt,output,hit)) and hit<=prompt:
                            miss_rate,hit_rate,out_rate=PRICES[model]
                            cost=((prompt-hit)*miss_rate+hit*hit_rate+output*out_rate)/1e6
                            with self.lock:self.spent+=cost-reserve
                            event.update(usage=usage,estimated_peak_cost_usd=cost)
                    event['status']='OK'
                    return data
                except urllib.error.HTTPError as exc:
                    event['status']='HTTP_'+str(exc.code)
                    retry=exc.code in {429,500,502,503,504}
                    delay=exc.headers.get('Retry-After','') if exc.headers else ''
                    delay=min(float(delay),30.) if delay.replace('.','',1).isdigit() else min(2**attempt,16)
                    if not retry or attempt==self.limits.retries:raise DeepSeekError('API HTTP '+str(exc.code)) from None
                except (urllib.error.URLError,TimeoutError,OSError):
                    event['status']='NETWORK_ERROR';delay=min(2**attempt,16)
                    if attempt==self.limits.retries:raise DeepSeekError('API network/timeout failure') from None
                except (ValueError,KeyError,TypeError):
                    event['status']='MALFORMED_RESPONSE';raise DeepSeekError('Malformed API response') from None
                finally:
                    event['elapsed_s']=round(time.monotonic()-start,4)
                    self.checkpoint()
            # Failed attempts retain the reservation because billing is unknown.
            self.sleep(delay)
        raise DeepSeekError('Retry limit reached')

    @staticmethod
    def _stream(response):
        message={'role':'assistant','content':'','reasoning_content':''};calls={};usage=None;finish=None;size=0;done=False
        for line in response:
            size+=len(line)
            if size>8000000:raise DeepSeekError('Stream exceeds response limit')
            if not line.startswith(b'data:'):continue
            raw=line[5:].strip()
            if raw==b'[DONE]':done=True;break
            chunk=json.loads(raw);usage=chunk.get('usage') or usage
            for choice in chunk.get('choices',[]):
                delta=choice.get('delta',{});finish=choice.get('finish_reason') or finish
                for key in ('content','reasoning_content'):message[key]+=delta.get(key) or ''
                for item in delta.get('tool_calls',[]):
                    call=calls.setdefault(item['index'],{'id':'','type':'function','function':{'name':'','arguments':''}})
                    if item.get('id'):call['id']=item['id']
                    for key in ('name','arguments'):call['function'][key]+=item.get('function',{}).get(key,'')
        if not done:raise DeepSeekError('Incomplete API stream')
        if calls:message['tool_calls']=[calls[k] for k in sorted(calls)]
        return {'choices':[{'message':message,'finish_reason':finish}],'usage':usage}

    def discover(self):
        with self.lock:
            if self.models is None:
                rows=self._request('/models').get('data')
                if not isinstance(rows,list) or any(not isinstance(r,dict) or not isinstance(r.get('id'),str) for r in rows):
                    raise DeepSeekError('Malformed model inventory')
                self.models={r['id']:r for r in rows}
            return self.models

    def select(self,task='matching',model='auto',effort='high'):
        models=self.discover()
        selected=('deepseek-v4-pro' if task in {'repair','diagnosis','difficult','contract'} else 'deepseek-flash') if model=='auto' else model
        if selected not in models or selected not in PRICES:raise DeepSeekError('Requested model unavailable or pricing not configured')
        if effort!='none' and effort not in models[selected].get('effort',{}).get('supported_levels',[]):
            raise DeepSeekError('Reasoning capability not established by model metadata')
        if self.limits.max_tokens>models[selected].get('max_output_tokens',0):raise DeepSeekError('Output limit exceeds discovered capacity')
        return selected

    def chat(self,messages,*,task='matching',model='auto',effort='high',tools=None,stream=False,json_mode=True):
        if not self.authorized:raise DeepSeekError('Source transmission not authorized')
        selected=self.select(task,model,effort)
        payload={'model':selected,'messages':messages,'reasoning_effort':effort,
                 'thinking':{'type':'disabled' if effort=='none' else 'enabled'},'max_tokens':self.limits.max_tokens,'stream':stream}
        if tools:payload['tools']=tools
        if json_mode:payload['response_format']={'type':'json_object'}
        if stream:payload['stream_options']={'include_usage':True}
        size=len(json.dumps(payload,ensure_ascii=False).encode())
        if size>self.limits.max_input_bytes:raise DeepSeekError('Input budget exceeded; no silent truncation')
        # UTF-8 bytes plus generous framing reserve. Deliberately conservative.
        upper=size+4096
        if upper+self.limits.max_tokens>self.models[selected].get('context_window',0):raise DeepSeekError('Context limit exceeded')
        reserve=(upper*PRICES[selected][0]+self.limits.max_tokens*PRICES[selected][2])/1e6
        result=self._request('/chat/completions',payload,reserve=reserve,model=selected,stream=stream)
        try:
            choice=result['choices'][0];message=choice['message']
            if choice['finish_reason'] not in {'stop','tool_calls'}:raise DeepSeekError('Incomplete model output')
            if not isinstance(message,dict):raise DeepSeekError('Malformed assistant message')
            return message
        except (KeyError,IndexError,TypeError):raise DeepSeekError('Malformed completion') from None

    def json(self,messages,**kwargs):
        msg=self.chat(messages,**kwargs)
        if msg.get('tool_calls'):raise DeepSeekError('Unexpected tool call')
        try:result=json.loads(msg['content'])
        except (ValueError,KeyError,TypeError):raise DeepSeekError('Invalid JSON output') from None
        if not isinstance(result,dict):raise DeepSeekError('Expected JSON object')
        return result

    def tool_loop(self,messages,tools,handlers,*,max_turns=4,**kwargs):
        history=list(messages)
        for _ in range(max_turns):
            msg=self.chat(history,tools=tools,**kwargs);history.append(msg)
            calls=msg.get('tool_calls')
            if not calls:
                try:result=json.loads(msg['content'])
                except (ValueError,KeyError,TypeError):raise DeepSeekError('Invalid final tool-loop JSON') from None
                if not isinstance(result,dict):raise DeepSeekError('Expected final JSON object')
                return result
            if not isinstance(calls,list) or len(calls)>8:raise DeepSeekError('Invalid tool-call batch')
            seen=set()
            for call in calls:
                try:
                    name=call['function']['name'];cid=call['id'];args=json.loads(call['function']['arguments'])
                    if name not in handlers or not isinstance(args,dict) or not isinstance(cid,str) or not cid or cid in seen:raise ValueError()
                    seen.add(cid);value=handlers[name](args)
                except (ValueError,KeyError,TypeError):raise DeepSeekError('Tool call rejected by allowlist/schema') from None
                # Original assistant reasoning_content stays in in-memory history.
                history.append({'role':'tool','tool_call_id':cid,'content':json.dumps(value)})
        raise DeepSeekError('Tool turn budget exhausted')

    def concurrent_json(self,jobs):
        def run(job):
            try:return {'status':'PROPOSAL','value':self.json(**job)}
            except DeepSeekError as exc:return {'status':'SKIPPED','reason':str(exc)}
        with concurrent.futures.ThreadPoolExecutor(max_workers=self.limits.concurrency) as pool:return list(pool.map(run,jobs))

    def fim(self,prefix,suffix,*,model='deepseek-flash',max_tokens=512):
        if not self.authorized:raise DeepSeekError('Source transmission not authorized')
        selected=self.select('repair',model,'none')
        if not 1<=max_tokens<=min(4096,self.limits.max_tokens):raise DeepSeekError('FIM output limit must be 1..4096')
        if not isinstance(prefix,str) or not isinstance(suffix,str):raise DeepSeekError('FIM requires strings')
        size=len((prefix+suffix).encode())+4096
        if size>self.limits.max_input_bytes:raise DeepSeekError('FIM input budget exceeded')
        reserve=(size*PRICES[selected][0]+max_tokens*PRICES[selected][2])/1e6
        data=self._request('/beta/completions',{'model':selected,'prompt':prefix,'suffix':suffix,'max_tokens':max_tokens},reserve=reserve,model=selected)
        try:
            choice=data['choices'][0]
            if choice['finish_reason']!='stop' or not isinstance(choice['text'],str):raise DeepSeekError('Incomplete FIM output')
            return choice['text']
        except (KeyError,IndexError,TypeError):raise DeepSeekError('Malformed FIM output') from None

    def documentation(self,*,query=None,url=None,authorized=False):
        from urllib.parse import urlsplit
        if not authorized:raise DeepSeekError('Documentation request authorization required')
        if (query is None)==(url is None):raise DeepSeekError('Supply one documentation query or URL')
        domains={'doc.rust-lang.org','llvm.org','api-docs.deepseek.com','cvc5.github.io'}
        if url is not None:
            part=urlsplit(url)
            if part.scheme!='https' or part.hostname not in domains or part.username or part.password or part.query or part.fragment:
                raise DeepSeekError('Documentation URL outside allowlist')
            path='/v1/tools/fetch';body={'url':url}
        else:
            if not isinstance(query,str) or not 1<=len(query)<=80 or any(c in query for c in '\n{};'):
                raise DeepSeekError('Invalid public documentation query')
            path='/v1/tools/search';body={'query':query+' site:doc.rust-lang.org OR site:llvm.org','count':3,'need_content':True}
        return self._request(path,body,reserve=.00075)
