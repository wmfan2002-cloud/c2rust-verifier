"""Development-set live trial. Existing witness chosen for reproduction, not blind evaluation."""
import argparse,getpass,json,os,sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from automatch.llm import LLMConfig,get_client
from automatch.extract import extract_c,extract_rust
from automatch.correspondence import identity,rank,propose,RegionIndex,CandidateIndex
from automatch.state_records import proposals
from automatch.verify import verify_pair
from automatch.repair import repair
p=argparse.ArgumentParser()
for k in ['c-root','rust-root','check','out']:p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--budget',type=float,default=0);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
key=os.environ.get('DEEPSEEK_API_KEY') or getpass.getpass('DeepSeek key (hidden): ')
config=LLMConfig(api_key=key,source_authorized=True,budget_usd=a.budget,max_requests=12,max_tokens=16384,timeout=120,retries=0)
client=get_client(config);start=time.monotonic();summary={'scope':'KD3 development witness reproduction, not held-out evaluation','repository_equivalence':'UNKNOWN'}
try:
 original=json.loads((a.check/'result.json').read_text());cf=original['candidate']['c']
 cs=[f.to_dict() for f in extract_c(a.c_root)];rs=[f.to_dict() for f in extract_rust(a.rust_root)]
 pool,retrieval=CandidateIndex(rs,256,source_inventory=cs).retrieve(cf,[])
 candidates=rank(cf,pool,6,c_index=RegionIndex(cs),rust_index=RegionIndex(rs));lookup={identity(f):f for f in rs}
 relations={r['rust_id']:proposals(cf,lookup[r['rust_id']],a.c_root,a.rust_root,limit=2) for r in candidates}
 summary['candidates']=candidates;summary['retrieval']=retrieval
 proposal=propose(cf,cs,rs,candidates,config,relation_hypotheses=relations)
 summary['proposal']=proposal
 if proposal['status']=='proposed':
  proof=verify_pair(cf,lookup[proposal['rust_entry']],proposal['argument_mapping'],a.c_root,a.rust_root,a.out/'assisted-check',timeout_s=60)
  summary['assisted_status']=proof['status']
 # Repair starting from the retained native-confirmed witness tests a separate component.
 summary['repair']=repair(a.check,a.c_root,a.rust_root,a.out/'repair',max_patches=3,timeout=90,test_timeout=180,llm_config=config)
except Exception as exc:summary['error']={'type':type(exc).__name__,'message':str(exc) if type(exc).__name__ in ['LLMError','DeepSeekError','ValueError'] else 'See component evidence'}
finally:
 summary['usage']=client.report();summary['elapsed_s']=time.monotonic()-start
 (a.out/'trial.json').write_text(json.dumps(summary,indent=2));print(json.dumps({'assisted_status':summary.get('assisted_status'),'repair_status':summary.get('repair',{}).get('status'),'error':summary.get('error'),'usd':client.spent}))
