#!/usr/bin/env python3
"""Frozen, paired repair evaluation. Source exposure and independent tests are explicit.

freeze accepts a JSON case list. Each case specifies id, check, c_root,
rust_root, exposure (development or unseen), provenance, and regression_checks.
run executes one arm; compare refuses different cases, budgets or gate settings.
No API request is made without --authorize-source, a key and a positive cap.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import sys
import time

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from compare_verifier_coverage import manifest,run_command,tool_versions,write_json

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def case_hashes(case):
    return {k:manifest(case[k]) for k in ['check','c_root','rust_root']} | {
        'regression_checks':[manifest(p) for p in case.get('regression_checks',[])]}

def freeze(cases,out):
    if out.exists():raise ValueError('freeze output already exists')
    rows=json.loads(cases.read_text());ids=[]
    for row in rows:
        if row['id'] in ids or not row['id'].replace('-','').replace('_','').isalnum():raise ValueError('invalid or repeated case ID')
        ids.append(row['id'])
        if row['exposure'] not in {'development','unseen'} or not row.get('provenance'):raise ValueError('case provenance and exposure declaration required')
        for key in ['check','c_root','rust_root']:row[key]=str(Path(row[key]).resolve())
        row['regression_checks']=[str(Path(p).resolve()) for p in row.get('regression_checks',[])]
        original=json.loads((Path(row['check'])/'result.json').read_text())
        if original.get('status')!='DIFFERENT' or not original.get('counterexample',{}).get('confirmed'):raise ValueError('every case needs a replayed difference before repair')
        row['frozen_hashes']=case_hashes(row)
        row['independent_correspondence_label']=row.get('independent_correspondence_label',False)
    if not rows:raise ValueError('empty case set')
    write_json(out,{'schema_version':1,'cases':rows,'exposure_is_curator_declaration':True,
        'independence_limit':'A new random test seed or a frozen old defect does not make a case previously unseen.'})

def worker(config_path):
    from automatch.repair import repair
    from automatch.llm import LLMConfig
    config=json.loads(config_path.read_text());case=config['case'];budget=config['budget'];out=Path(config['out']);arm=config['arm']
    llm=None
    if arm=='deepseek':
        llm=LLMConfig(source_authorized=True,budget_usd=config['api_budget_usd'],max_requests=6,
                      max_tokens=2048,retries=0,timeout=min(60,budget['wall_seconds']),
                      usage_path=str(out/'deepseek-usage.json'))
    started=time.monotonic()
    result=repair(case['check'],case['c_root'],case['rust_root'],out/'repair',
                  max_patches=budget['max_patches'],timeout=budget['proof_seconds'],test_timeout=budget['test_seconds'],
                  regression_checks=case.get('regression_checks',[]),llm_config=llm)
    usage=json.loads((out/'deepseek-usage.json').read_text()) if (out/'deepseek-usage.json').exists() else None
    write_json(out/'outcome.json',{'result':result,'wall_seconds':time.monotonic()-started,'usage':usage})

def run(args):
    frozen=json.loads(args.manifest.read_text());cases=frozen['cases']
    if args.out.exists():raise ValueError('fresh output directory required')
    if not args.allow_development and any(c['exposure']!='unseen' for c in cases):raise ValueError('development data refused; explicitly label a pilot with --allow-development')
    if not math.isfinite(args.api_budget_usd) or args.api_budget_usd<0:raise ValueError('finite nonnegative API cap required')
    if args.arm=='deepseek' and (not args.authorize_source or args.api_budget_usd<=0 or not os.getenv('DEEPSEEK_API_KEY')):
        raise ValueError('DeepSeek arm requires authorized source, positive total cap and locally configured DEEPSEEK_API_KEY')
    budget={'max_patches':args.max_patches,'proof_seconds':args.proof_seconds,'test_seconds':args.test_seconds,'wall_seconds':args.wall_seconds}
    if any(type(x)!=int or x<=0 for x in budget.values()) or budget['max_patches']>32:raise ValueError('invalid budget')
    for c in cases:
        if case_hashes(c)!=c['frozen_hashes']:raise ValueError('frozen input/evidence/test hash mismatch: '+c['id'])
    args.out.mkdir(parents=True)
    source=Path(__file__).resolve().parents[1]
    runtime_hashes={str(p.relative_to(source)):sha(p) for p in (source/'automatch').rglob('*.py')}
    runtime_hashes['scripts/paired_repair_v11.py']=sha(__file__)
    result={'schema_version':1,'manifest_sha256':sha(args.manifest),'runtime_sha256':runtime_hashes,
            'arm':args.arm,'budget':budget,'acceptance_gates':['unchanged_contract_proof','native_C_oracle','complete_original_Cargo_tests','prior_proofs','source_integrity'],
            'platform':tool_versions(),'cases':[],'total_api_cap_usd':args.api_budget_usd if args.arm=='deepseek' else 0,
            'run_status':'RUNNING','independent_evaluation':all(c['exposure']=='unseen' and c['independent_correspondence_label'] for c in cases)}
    for c in cases:
        dest=args.out/c['id'];dest.mkdir()
        config={'case':c,'budget':budget,'arm':args.arm,'out':str(dest.resolve()),'api_budget_usd':args.api_budget_usd/len(cases)}
        write_json(dest/'worker.json',config)
        execution=run_command([sys.executable,str(Path(__file__).resolve()),'_worker',str(dest/'worker.json')],dest/'worker.log',budget['wall_seconds'])
        row={'id':c['id'],'execution':execution,'accepted':False,'exposure':c['exposure'],'sources_unchanged':case_hashes(c)==c['frozen_hashes']}
        if (dest/'outcome.json').exists():
            outcome=json.loads((dest/'outcome.json').read_text());row['outcome']=outcome
            row['accepted']=execution['exit_code']==0 and row['sources_unchanged'] and outcome['result'].get('accepted',False)
        else:row['unresolved_reason']='worker time budget or execution failure; not an accepted repair'
        result['cases'].append(row);write_json(args.out/'evaluation.json',result)
    result['run_status']='COMPLETED' if all(c['execution']['exit_code']==0 and c['sources_unchanged'] for c in result['cases']) else 'INCOMPLETE'
    result['accepted_repairs']=sum(c['accepted'] for c in result['cases']);write_json(args.out/'evaluation.json',result)
    return result

def compare(offline,assisted):
    a=json.loads(offline.read_text());b=json.loads(assisted.read_text())
    if a['arm']!='offline' or b['arm']!='deepseek':raise ValueError('expected offline and deepseek arms')
    for key in ['manifest_sha256','budget','acceptance_gates','runtime_sha256']:
        if a[key]!=b[key]:raise ValueError('unpaired experiment: '+key)
    if [c['id'] for c in a['cases']]!=[c['id'] for c in b['cases']]:raise ValueError('case sets differ')
    rows=[]
    for x,y in zip(a['cases'],b['cases']):
        rows.append({'id':x['id'],'offline_accepted':x['accepted'],'assisted_accepted':y['accepted'],
                     'offline_wall_seconds':x['execution']['wall_seconds'],'assisted_wall_seconds':y['execution']['wall_seconds'],
                     'assisted_usage':y.get('outcome',{}).get('usage'),
                     'assisted_cost_upper_estimate_usd':(y.get('outcome',{}).get('usage') or {}).get('budget_committed_usd'),
                     'offline_observed_regression_rejections':regressions(x),
                     'assisted_observed_regression_rejections':regressions(y),
                     'assisted_patch_kinds':[p.get('edit',{}).get('kind') for p in y.get('outcome',{}).get('result',{}).get('patches',[]) if p.get('status')=='ACCEPTED_CANDIDATE_PATCH']})
    complete=a['run_status']==b['run_status']=='COMPLETED'
    return {'paired':True,'complete':complete,'cases':rows,'offline_accepted':sum(x['offline_accepted'] for x in rows),
            'assisted_accepted':sum(x['assisted_accepted'] for x in rows),'independent_evaluation':a['independent_evaluation'] and b['independent_evaluation'],
            'conclusion':'Report paired counts, unresolved runs and patch provenance; do not infer an independent DeepSeek benefit from development data or deterministic fallback.',
            'regression_scope':'Frozen native oracle, original Cargo tests and supplied prior proofs only; absence of untested regressions is not established.'}

def regressions(case):
    """Count observed failing gates, never equate an unrun gate with a pass."""
    patches=case.get('outcome',{}).get('result',{}).get('patches',[])
    tested=[p for p in patches if 'regression' in p]
    return {'patches_with_regression_gate':len(tested),
            'failed_Cargo_gates':sum(not p['regression'].get('complete_pass',False) for p in tested),
            'failed_native_gates':sum(p.get('heldout',{}).get('passed')!=p.get('heldout',{}).get('cases') for p in tested),
            'failed_prior_proof_gates':sum(any(q.get('status')!='PROVED_SCOPED' or not q.get('contract_unchanged') for q in p.get('previous_proofs',[])) for p in tested)}

def main():
    p=argparse.ArgumentParser(description=__doc__);s=p.add_subparsers(dest='command',required=True)
    f=s.add_parser('freeze');f.add_argument('--cases',type=Path,required=True);f.add_argument('--out',type=Path,required=True)
    r=s.add_parser('run');r.add_argument('--manifest',type=Path,required=True);r.add_argument('--out',type=Path,required=True);r.add_argument('--arm',choices=['offline','deepseek'],required=True)
    for name,default in [('max-patches',6),('proof-seconds',30),('test-seconds',120),('wall-seconds',600)]:r.add_argument('--'+name,type=int,default=default)
    r.add_argument('--api-budget-usd',type=float,default=0);r.add_argument('--authorize-source',action='store_true');r.add_argument('--allow-development',action='store_true')
    c=s.add_parser('compare');c.add_argument('--offline',type=Path,required=True);c.add_argument('--assisted',type=Path,required=True);c.add_argument('--out',type=Path,required=True)
    w=s.add_parser('_worker');w.add_argument('config',type=Path)
    a=p.parse_args()
    if a.command=='freeze':freeze(a.cases,a.out)
    elif a.command=='run':run(a)
    elif a.command=='compare':write_json(a.out,compare(a.offline,a.assisted))
    else:worker(a.config)
if __name__=='__main__':main()
