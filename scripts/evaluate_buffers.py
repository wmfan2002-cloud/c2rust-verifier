"""Reproduce a signature-selected buffer trial without supplying function pairs."""
import argparse
import json
from pathlib import Path
import shutil
from automatch.buffer import c_shape,proposals
from automatch.correspondence import CandidateIndex,rank,identity
from automatch.extract import extract_pair
from automatch.pipeline import hashes,write
from automatch.verify import verify_pair

def main():
 p=argparse.ArgumentParser(description=__doc__)
 p.add_argument('--c-root',type=Path,required=True);p.add_argument('--rust-root',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
 p.add_argument('--max-functions',type=int,default=4);p.add_argument('--k',type=int,default=3);p.add_argument('--buffer-max-length',type=int,choices=range(1,9),default=3)
 p.add_argument('--timeout',type=int,default=60);p.add_argument('--c-flag',action='append',default=[])
 a=p.parse_args();out=a.out.resolve();original=[a.c_root.resolve(),a.rust_root.resolve()]
 if min(a.max_functions,a.k,a.timeout)<1:p.error('budgets must be positive')
 if any(out==r or out.is_relative_to(r) for r in original):p.error('output must be outside source roots')
 if out.exists() and any(out.iterdir()):p.error('output must be fresh')
 initial=[hashes(r) for r in original];out.mkdir(parents=True,exist_ok=True);roots=[]
 for name,path in zip(['c','rust'],original):
  dest=out/'sources'/name;shutil.copytree(path,dest,ignore=shutil.ignore_patterns('target','.git','__pycache__'));roots.append(dest)
 if initial!=[hashes(r) for r in roots]:raise RuntimeError('source changed while snapshotting')
 diagnostics=[];cs,rs=extract_pair(*roots,c_flags=a.c_flag,diagnostics=diagnostics)
 c=[x.to_dict() for x in cs];r=[x.to_dict() for x in rs];rust={identity(x):x for x in r};index=CandidateIndex(r)
 eligible=sorted([f for f in c if c_shape(f)],key=lambda f:(f['file'],f['line']))
 report={'selection':'supported C buffer signature, source order, bounded ranked Rust hypotheses','inventory_c':len(c),'inventory_rust':len(r),'eligible_functions':len(eligible),
         'c_flags':a.c_flag,'buffer_max_length':a.buffer_max_length,'repository_equivalence':'UNKNOWN','results':[]}
 write(out/'inventory-c.json',c);write(out/'inventory-rust.json',r);write(out/'extraction-diagnostics.json',diagnostics);write(out/'source-manifest.json',initial)
 checks=0
 for cf in eligible[:a.max_functions]:
  pool,_=index.retrieve(cf,extra_arities=[len(cf['params'])-1]);attempts=[]
  for candidate in rank(cf,pool,a.k):
   rf=rust[candidate['rust_id']]
   for mapping in proposals(cf,rf,a.buffer_max_length,limit=1):
    checks+=1
    v=verify_pair(cf,rf,mapping,*roots,out/f'check-{checks}',a.timeout,c_flags=a.c_flag)
    attempts.append({'rust_name':rf['name'],'mapping':mapping,'verification':v,'artifact_directory':f'check-{checks}'})
  report['results'].append({'c_name':cf['name'],'c_file':cf['file'],'attempts':attempts})
  write(out/'results.json',report)
 report['source_integrity']=initial==[hashes(r) for r in original]==[hashes(r) for r in roots]
 if not report['source_integrity']:
  for row in report['results']:
   for attempt in row['attempts']:attempt['verification'].update(status='UNKNOWN',reason='run source integrity failed')
 report['candidate_checks']=checks
 report['functions_with_bounded_proof']=sum(any(a['verification']['status']=='PROVED_SCOPED' for a in r['attempts']) for r in report['results'])
 write(out/'results.json',report)
 print(json.dumps({k:report[k] for k in ['inventory_c','eligible_functions','candidate_checks','functions_with_bounded_proof','source_integrity']}))
 return 0 if report['source_integrity'] else 2
if __name__=='__main__':raise SystemExit(main())
