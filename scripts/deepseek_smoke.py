"""Credential-free artifact smoke test. Key is read from environment or hidden terminal input."""
import argparse,getpass,json,os,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from automatch.deepseek import Client,Limits,DeepSeekError
p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);p.add_argument('--budget',type=float,default=0);p.add_argument('--prompt-key',action='store_true');a=p.parse_args()
key=os.environ.get('DEEPSEEK_API_KEY') or (getpass.getpass('DeepSeek key (hidden): ') if a.prompt_key else '')
c=Client(key,authorized=True,limits=Limits(max_requests=6,max_tokens=256,budget_usd=a.budget,retries=0))
result={}
try:
 result['models']=c.discover()
 if a.budget:
  for model in ('deepseek-flash','deepseek-v4-pro'):
   result[model]=c.json([{'role':'user','content':'Return JSON exactly {"smoke_test":"ok"}. No source code is involved.'}],model=model,effort='low')
except DeepSeekError as exc:result['error']=str(exc)
finally:
 result['usage']=c.report();a.out.parent.mkdir(parents=True,exist_ok=True);a.out.write_text(json.dumps(result,indent=2));print(json.dumps({'models':list(c.models or {}),'error':result.get('error'),'requests':c.requests,'budget_committed_usd':c.spent}))
