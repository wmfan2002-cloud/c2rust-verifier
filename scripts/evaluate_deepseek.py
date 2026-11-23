"""Paired development-set comparison with an explicit live-request spending ceiling.
No held-out accuracy is inferred. Separate process outputs retain proof evidence.
"""
import argparse,concurrent.futures,getpass,hashlib,json,os,sys,time,zipfile,shutil
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from scripts.compare_verifier_coverage import run_command,manifest
p=argparse.ArgumentParser()
for k in ['samples','baseline-zip','v07-source','out']:p.add_argument('--'+k,type=Path,required=True)
p.add_argument('--budget',type=float,default=0);p.add_argument('--project',action='append');a=p.parse_args()
a.out=a.out.resolve();a.out.mkdir(parents=True,exist_ok=False)
projects=a.project or ['chtrie','kd3','lib2bit'];baseline=a.out/'baseline-source'
with zipfile.ZipFile(a.baseline_zip) as z:
 for n in z.namelist():
  if Path(n).is_absolute() or '..' in Path(n).parts:raise ValueError('Unsafe baseline archive')
 z.extractall(baseline)
key=os.environ.get('DEEPSEEK_API_KEY') or getpass.getpass('DeepSeek key (hidden): ')
current=a.out/'candidate-source'
shutil.copytree(Path(__file__).resolve().parents[1],current,ignore=shutil.ignore_patterns('__pycache__','target','.git'))
(a.out/'candidate-source-hashes.json').write_text(json.dumps(manifest(current),indent=2))
per_run=a.budget/(len(projects)*2)
settings=['--k','3','--rounds','1','--permutations','2','--max-functions','30','--max-checks','24','--timeout','20','--memory-max-elements','1']
rows=[];start=time.monotonic()
def one(project,arm):
 src=(a.samples/project).resolve();dest=a.out/arm/project;dest.parent.mkdir(parents=True,exist_ok=True)
 before={k:manifest(src/k) for k in ['c','rust']}
 runtime=a.v07_source.resolve() if arm=='v07' else baseline if arm=='A' else current
 cmd=[sys.executable,'-m','automatch.pipeline','--project',project,'--c-root',str(src/'c'),'--rust-root',str(src/'rust'),'--out',str(dest),*settings]
 env=dict(os.environ,PYTHONPATH=str(runtime),AUTOMATCH_SOLVER_PYTHON=sys.executable)
 # The exec wrapper sets cwd without relying on the caller's current package path.
 cmd=[sys.executable,'-c','import os,sys;os.chdir(sys.argv[1]);os.execv(sys.executable,[sys.executable,*sys.argv[2:]])',str(runtime),*cmd[1:]]
 if arm in {'B','C'}:
  env['DEEPSEEK_API_KEY']=key;cmd+=['--llm','--authorize-source','--api-budget-usd',str(per_run),'--max-agent-calls','8','--api-retries','0','--api-timeout','90']
 if arm=='C':cmd+=['--repair','--repair-max-patches','3','--repair-max-functions','1']
 execution=run_command(cmd,a.out/(arm+'-'+project+'.log'),600,env)
 row={'arm':arm,'project':project,'execution':execution,'sources_unchanged':before=={k:manifest(src/k) for k in before},'input_hashes':before}
 for file in ['summary','verification-coverage','repair-summary','deepseek-usage']:
  path=dest/(file+'.json')
  if path.exists():
   data=json.loads(path.read_text());data.pop('functions',None);row[file]=data
 row['matching_accuracy']=None;row['heldout_translation_quality']=None
 return row
jobs=[(p,arm) for p in projects for arm in ['v07','A','B','C']]
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
 futures={pool.submit(one,*job):job for job in jobs}
 for future in concurrent.futures.as_completed(futures):
  try:row=future.result()
  except Exception as exc:row={'project':futures[future][0],'arm':futures[future][1],'error':type(exc).__name__}
  rows.append(row);print(row['project'],row['arm'],row.get('summary',{}).get('statuses'),flush=True)
  (a.out/'comparison.json').write_text(json.dumps({'scope':'Development-set comparison; no independent correspondence labels or unseen repositories','settings':settings,'api_budget_ceiling_usd':a.budget,'rows':rows,'complete':False},indent=2))
report={'scope':'Development-set comparison only','rows':rows,'settings':settings,'api_budget_ceiling_usd':a.budget,'elapsed_s':time.monotonic()-start,'complete':True,'repository_equivalence':'UNKNOWN','heldout_matching_accuracy':None}
(a.out/'comparison.json').write_text(json.dumps(report,indent=2))
