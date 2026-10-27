"""Reproduce release validation without manual correspondence hints.

Labels are read only after the automatic run to score intended correspondence.
Repository corpus results remain a separate dataset and never inherit labels.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from automatch.correspondence import CandidateIndex,identity,rank


def main():
    p=argparse.ArgumentParser();p.add_argument('--out',type=Path,required=True);p.add_argument('--dataset-root',type=Path);a=p.parse_args()
    if a.out.exists() and any(a.out.iterdir()):raise ValueError('fresh output directory required')
    a.out.mkdir(parents=True,exist_ok=True);root=Path(__file__).resolve().parents[1];rows=[]
    def run(project,c,r,extra=(),max_functions=30,max_checks=160,k=3,rounds=3,timeout=45):
        dest=a.out/project
        cmd=[sys.executable,'-m','automatch.pipeline','--project',project,'--c-root',str(c),'--rust-root',str(r),'--out',str(dest),'--max-functions',str(max_functions),'--max-checks',str(max_checks),'--k',str(k),'--rounds',str(rounds),'--timeout',str(timeout),*extra]
        with (a.out/(project+'.log')).open('w') as log:exit_code=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT).returncode
        row={'project':project,'exit_code':exit_code,'summary':json.loads((dest/'summary.json').read_text()),'coverage':json.loads((dest/'verification-coverage.json').read_text())}
        rows.append(row);(a.out/'results.json').write_text(json.dumps(rows,indent=2)+'\n');print(project,exit_code,row['summary']['statuses'],flush=True)
        return dest
    fixture=root/'examples/memory-context'
    dest=run('memory-suite',fixture/'c',fixture/'rust',['--memory-max-elements','2','--permutations','3'])
    labels=json.loads((fixture/'labels.json').read_text());cs=json.loads((dest/'inventory-c.json').read_text());rs=json.loads((dest/'inventory-rust.json').read_text());by_name={f['name']:f for f in rs};index=CandidateIndex(rs)
    results={r['c_name']:r for r in json.loads((dest/'results.json').read_text())};matching=[]
    for c in cs:
        intended=identity(by_name[labels['pairs'][c['name']]])
        pool,info=index.retrieve(c,extra_arities=list(range(max(0,len(c['params'])-2),len(c['params'])+3)))
        ranked=rank(c,pool,len(pool));position=next((i+1 for i,row in enumerate(ranked) if row['rust_id']==intended),None)
        attempts=results[c['name']]['attempts']
        matching.append({'c_name':c['name'],'label':labels['pairs'][c['name']],'rank':position,'retrieval':info,'intended_candidate_proved':any(a['rust_entry']==intended and a['verification']['status']=='PROVED_SCOPED' for a in attempts),'supported_expected':c['name'] in labels['supported_expected']})
    (a.out/'labelled-matching.json').write_text(json.dumps({'dataset':labels['kind'],'labels_used_during_matching':False,'entries':matching,'recall_at_1':sum(x['rank']==1 for x in matching)/len(matching),'recall_at_3':sum(x['rank'] is not None and x['rank']<=3 for x in matching)/len(matching),'intended_proof_count':sum(x['intended_candidate_proved'] for x in matching)},indent=2)+'\n')
    run('memory-mutant',fixture/'c',fixture/'rust',['--memory-max-elements','1','--permutations','2','--cargo-feature','changed'],max_checks=140)
    if a.dataset_root:
        for collection in ['chorus-c2rust-samples','rust-ortho_samples']:
            for project in sorted((a.dataset_root/collection).iterdir()):
                if not (project/'c').is_dir() or not (project/'rust').is_dir():continue
                extra=['--c-flag=-DRECT_PACK_H_IMPL'] if project.name=='rect_pack_h' else []
                run(project.name,project/'c',project/'rust',extra,max_functions=10,max_checks=60,rounds=2,timeout=30)

if __name__=='__main__':main()
