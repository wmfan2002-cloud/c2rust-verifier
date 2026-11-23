#!/usr/bin/env python3
"""Reproducible, bounded multi-repository evaluation with isolated processes."""
import argparse
from concurrent.futures import ThreadPoolExecutor,as_completed
from collections import Counter
import hashlib
import json
from pathlib import Path
import platform
import shutil
import sys
import time
from compare_verifier_coverage import PROJECTS,locate_project,manifest,run_command,tool_versions


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dataset-root',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--project',action='append',metavar='NAME');p.add_argument('--jobs',type=int,default=2)
    p.add_argument('--timeout',type=int,default=60);p.add_argument('--max-checks',type=int,default=120);p.add_argument('--project-timeout',type=int,default=1800)
    p.add_argument('--dataset-role',choices=['development','external-first-use'],required=True)
    p.add_argument('--build-config',type=Path)
    a=p.parse_args();out=a.out.resolve()
    if out.exists():p.error('fresh output directory required')
    if not 1<=a.jobs<=4 or min(a.timeout,a.max_checks,a.project_timeout)<1:p.error('invalid resource limits')
    out.mkdir(parents=True);source=Path(__file__).resolve().parents[1];runtime=out/'runtime';runtime.mkdir()
    shutil.copytree(source/'automatch',runtime/'automatch',ignore=shutil.ignore_patterns('__pycache__'))
    source_hashes={str(f.relative_to(runtime)):hashlib.sha256(f.read_bytes()).hexdigest() for f in runtime.rglob('*.py')}
    selected=a.project or list(PROJECTS);data={'schema_version':1,'version':'1.1.0-dev','dataset_role':a.dataset_role,'independent_matching_labels_available':False,'platform':tool_versions(),
        'source_sha256':source_hashes,'projects':[],'budgets':{'jobs':a.jobs,'check_timeout':a.timeout,'project_timeout':a.project_timeout,'max_checks':a.max_checks,'max_functions':100,'k':3,'permutations':2,'memory_max_elements':1},
        'llm_used':False,'manual_function_mappings':False,'test_coverage':None,'repository_equivalence':'UNKNOWN','run_status':'RUNNING'}
    build_config=json.loads(a.build_config.read_text()) if a.build_config else {}
    frozen_inputs={name:{lang:manifest(locate_project(a.dataset_root.resolve(),name)/lang) for lang in ['c','rust']} for name in selected}
    data['frozen_inputs']=frozen_inputs
    data['build_config']=build_config
    (out/'evaluation.json').write_text(json.dumps(data,indent=2))
    started=time.monotonic()
    def one(name):
        root=locate_project(a.dataset_root.resolve(),name);before=frozen_inputs[name]
        if before!={lang:manifest(root/lang) for lang in ['c','rust']}:raise ValueError('source changed after freeze: '+name)
        dest=out/name;cmd=[sys.executable,'-c','import os,sys;os.chdir(sys.argv[1]);os.execv(sys.executable,[sys.executable,*sys.argv[2:]])',str(runtime),'-m','automatch.pipeline','--project',name,'--c-root',str(root/'c'),'--rust-root',str(root/'rust'),'--out',str(dest),
            '--timeout',str(a.timeout),'--max-functions','100','--max-checks',str(a.max_checks),'--k','3','--rounds','1','--permutations','2','--memory-max-elements','1']
        if name=='rect_pack_h':cmd+=['--c-flag=-DRECT_PACK_H_IMPL']
        if build_config.get(name,{}).get('prepare_build'):cmd+=['--prepare-build']
        for flag in build_config.get(name,{}).get('c_flags',[]):cmd+=['--c-flag='+flag]
        # PYTHONPATH locates the frozen implementation; subprocesses isolate native and solver state.
        import os
        env=os.environ.copy();env['PYTHONPATH']=str(runtime);env['AUTOMATCH_SOLVER_PYTHON']=sys.executable
        record=run_command(cmd,out/(name+'.log'),a.project_timeout,env)
        row={'project':name,'execution':record,'sources_unchanged':before=={lang:manifest(root/lang) for lang in before},'input_manifest':before}
        if (dest/'verification-coverage.json').exists() and (dest/'summary.json').exists():
            coverage=json.loads((dest/'verification-coverage.json').read_text());summary=json.loads((dest/'summary.json').read_text())
            row.update(summary=summary,coverage={k:v for k,v in coverage.items() if k!='functions'})
        row['valid']=record['exit_code']==0 and row['sources_unchanged'] and row.get('summary',{}).get('source_integrity') is True
        return row
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        pending={pool.submit(one,name):name for name in selected}
        for future in as_completed(pending):
            try:row=future.result()
            except Exception as exc:row={'project':pending[future],'valid':False,'error':str(exc)}
            data['projects'].append(row);data['projects'].sort(key=lambda r:selected.index(r['project']))
            print(row['project'],row.get('summary',{}).get('statuses',row.get('error')),flush=True)
            (out/'evaluation.json').write_text(json.dumps(data,indent=2))
    valid=[r for r in data['projects'] if r['valid']];counts=Counter()
    for r in valid:counts.update(r['coverage']['diagnosis_counts'])
    inventory=sum(r['coverage']['functions_in_inventory'] for r in valid);proofs=sum(r['coverage']['functions_with_scoped_candidate_proof'] for r in valid)
    attempts=sum(counts.values());build=counts['build_or_configuration']
    data.update(run_status='COMPLETED' if len(valid)==len(selected) else 'INCOMPLETE',wall_seconds=round(time.monotonic()-started,3),
        aggregate={'valid_projects':len(valid),'requested_projects':len(selected),'functions_in_inventory':inventory,'scoped_candidate_proofs':proofs,
        'scoped_candidate_coverage':proofs/inventory if inventory else None,
        'candidate_checks_attempted':sum(r['coverage'].get('candidate_checks_attempted',r['summary'].get('checks_attempted',0)) for r in valid),
        'candidate_checks_proved':sum(r['coverage'].get('candidate_checks_proved',r['summary'].get('verified_candidate_attempts',0)) for r in valid),
        'aggregate_scope':'completed valid projects only; inspect excluded_projects and denominator_complete',
        'denominator_complete':len(valid)==len(selected),'excluded_projects':[r['project'] for r in data['projects'] if not r['valid']],'projects_with_scoped_proofs':sum(r['coverage']['functions_with_scoped_candidate_proof']>0 for r in valid),
        'verification_attempts':attempts,'build_failures':build,'build_failure_rate':build/attempts if attempts else None,'diagnoses':dict(counts),
        'confirmed_translation_defects':None,'accepted_repairs':None,'translation_quality_improvement_established':False})
    (out/'evaluation.json').write_text(json.dumps(data,indent=2));print(json.dumps(data['aggregate'],indent=2))
    return 0 if data['run_status']=='COMPLETED' else 1

if __name__=='__main__':raise SystemExit(main())
