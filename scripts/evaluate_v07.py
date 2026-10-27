"""Reproduce v0.7 standalone integration checks and optional corpus evaluation.

No correspondence pairs are supplied to the verifier. Fixture names below are
used solely for assertions after each run has completed.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


def main():
    p=argparse.ArgumentParser();p.add_argument('--verifier',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--dataset-root',type=Path);a=p.parse_args()
    root=Path(__file__).resolve().parents[1];out=a.out.resolve()
    if out.exists() and any(out.iterdir()):raise ValueError('fresh evidence output required')
    out.mkdir(parents=True,exist_ok=True);executable=a.verifier.resolve();sha=hashlib.sha256(executable.read_bytes()).hexdigest();records=[]
    def run(name,c,r,extra=(),max_functions=30,max_checks=160,k=4,rounds=3,timeout=45):
        dest=out/name;cmd=[sys.executable,str(executable),'--project',name,'--c-root',str(c),'--rust-root',str(r),'--out',str(dest),'--max-functions',str(max_functions),'--max-checks',str(max_checks),'--k',str(k),'--rounds',str(rounds),'--timeout',str(timeout),'--memory-max-elements','2',*extra]
        with (out/(name+'.log')).open('w') as log:exit_code=subprocess.run(cmd,stdout=log,stderr=subprocess.STDOUT).returncode
        release=json.loads((dest/'results.json').read_text());summary=json.loads((dest/'verification/summary.json').read_text());coverage=json.loads((dest/'verification/verification-coverage.json').read_text())
        assert exit_code==0 and release['verifier_sha256']==sha and summary['source_integrity'],(name,release)
        rows=json.loads((dest/'verification/results.json').read_text())
        record={'project':name,'exit_code':exit_code,'executable_sha256':sha,'summary':summary,'coverage':coverage}
        records.append(record);(out/'results.json').write_text(json.dumps(records,indent=2)+'\n')
        print(name,summary['statuses'],coverage.get('functions_with_record_state_proof'),flush=True)
        return rows,coverage
    for fixture in ['memory','record','linked']:
        base=root/'examples'/ (fixture+'-context');extra=[]
        if fixture=='linked':extra=['--compile-commands',str(base/'c/compile_commands.json')]
        for mutant in [False,True]:
            rows,cov=run(fixture+('-mutant' if mutant else '-suite'),base/'c',base/'rust',extra+(['--cargo-feature','changed'] if mutant else []))
            if fixture=='record':
                assert cov['functions_with_record_state_proof']==(2 if mutant else 3),cov
                if mutant:
                    target=next(r for r in rows if r['c_name']=='reset_record')
                    assert any(a['verification'].get('counterexample',{}).get('difference_kind')=='memory' for a in target['attempts'])
            if fixture=='memory':assert cov['functions_with_scoped_candidate_proof']==(12 if mutant else 13),cov
            if fixture=='linked':
                target=next(r for r in rows if r['c_name']=='calculate')
                assert target['status']==('CANDIDATE_DIFFERENCES' if mutant else 'PROVED_SCOPED_CANDIDATE'),target
    if a.dataset_root:
        for collection in ['chorus-c2rust-samples','rust-ortho_samples']:
            for project in sorted((a.dataset_root/collection).iterdir()):
                if not (project/'c').is_dir() or not (project/'rust').is_dir():continue
                extra=['--c-flag=-DRECT_PACK_H_IMPL'] if project.name=='rect_pack_h' else []
                run(project.name,project/'c',project/'rust',extra,max_functions=10,max_checks=60,k=3,rounds=2,timeout=30)

if __name__=='__main__':main()
