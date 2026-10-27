"""Automatic inventory -> region hypotheses -> typed adapters -> verified results.

Run: python -m automatch.pipeline --project NAME --c-root C --rust-root R --out OUT
Optional --llm uses the provider key from an environment variable. No model
output is executed. Unhandled representations remain explicit UNKNOWN entries.
"""
from __future__ import annotations
import argparse
import collections
import hashlib
import json
import os
from pathlib import Path
import shutil
import signal
import sys
import time
from .extract import extract_pair
from .correspondence import identity,rank,region,argument_maps,propose,CandidateIndex,RegionIndex
from .llm import LLMConfig


def write(p,value):
    p.parent.mkdir(parents=True,exist_ok=True)
    t=p.with_suffix(p.suffix+'.tmp');t.write_text(json.dumps(value,indent=2,allow_nan=False)+'\n');t.replace(p)


def hashes(root):
    return {str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(root.rglob('*')) if p.is_file() and not any(x in p.parts for x in ['target','.git','__pycache__'])}


def load_provenance(path,c,r):
    if not path:return {},[]
    value=json.loads(path.read_text()); hints={};rejected=[]
    if not isinstance(value,dict) or value.get('schema_version')!=1:raise ValueError('provenance requires schema_version 1')
    cm={identity(x):x for x in c};rm={identity(x):x for x in r}
    for record in value.get('regions',[]):
        cid=record.get('c_entry');rids=record.get('rust_entries',[])
        if cid not in cm or not isinstance(rids,list) or any(x not in rm for x in rids):rejected.append('unknown identity');continue
        sources={cid:cm[cid].get('source_sha256'),**{rid:rm[rid].get('source_sha256') for rid in rids}}
        if record.get('source_sha256')!=sources:rejected.append('stale or missing source hashes');continue
        hints[cid]=rids
    return hints,rejected


def coverage_priorities(path,c,root):
    """Simple transpiler hook format: [{file,start_line,end_line,count}]."""
    if not path:return {},[]
    records=json.loads(path.read_text());scores=collections.Counter();unmapped=[]
    if not isinstance(records,list):raise ValueError('coverage input must be a region-record list')
    for rec in records:
        if rec.get('count')!=0:continue
        file=rec.get('file','');a=rec.get('start_line');b=rec.get('end_line')
        if not isinstance(a,int) or not isinstance(b,int) or a<1 or b<a:raise ValueError('invalid coverage span')
        hits=[f for f in c if f['file']==file and a<=f.get('end_line',f['line']) and b>=f['line']]
        if not hits:unmapped.append(rec)
        for f in hits:scores[identity(f)]+=1
    return dict(scores),unmapped


def run(args):
    started=time.monotonic();out=args.out.resolve()
    if any(out==root.resolve() or out.is_relative_to(root.resolve()) for root in [args.c_root,args.rust_root]):
        raise ValueError('Output must be outside both source roots')
    if out.exists() and any(out.iterdir()):raise ValueError('Output directory must be empty; stale evidence is refused')
    out.mkdir(parents=True,exist_ok=True)
    original={'c':args.c_root.resolve(),'rust':args.rust_root.resolve()};initial={k:hashes(p) for k,p in original.items()}
    if not all(initial.values()):raise ValueError('Both source trees must contain files')
    roots={}
    for lang,path in original.items():
        roots[lang]=out/'sources'/lang
        shutil.copytree(path,roots[lang],ignore=shutil.ignore_patterns('target','.git','__pycache__'))
        if hashes(roots[lang])!=initial[lang]:raise ValueError('Source changed while snapshotting')
    write(out/'source-manifest.json',initial)
    diagnostics=[]
    cbuild=None
    if getattr(args,'compile_commands',None):
        from .cbuild import load as load_cbuild
        cbuild=load_cbuild(args.compile_commands,original['c'],roots['c'])
        write(out/'c-build-context.json',cbuild)
        diagnostics.extend({'language':'c','kind':'compile_configuration_rejected',**r} for r in cbuild['rejected'])
    cs,rs=extract_pair(roots['c'],roots['rust'],diagnostics=diagnostics,c_flags=args.c_flag,compile_config=cbuild['entries'] if cbuild else None)
    c=[f.to_dict() for f in cs];r=[f.to_dict() for f in rs]
    link_mode=getattr(args,'c_link_mode','auto')
    if link_mode=='all' or (link_mode=='auto' and cbuild):
        if cbuild and cbuild['rejected']:raise ValueError('Cannot link an incomplete/ambiguous compilation database; use an explicit single-unit scope to diagnose it')
        if cbuild:units=[{'file':name,'flags':flags} for name,flags in cbuild['entries'].items() if name.endswith('.c')]
        else:
            from .extract import _excluded_file
            units=[{'file':p.relative_to(roots['c']).as_posix(),'flags':[]} for p in sorted(roots['c'].rglob('*.c')) if not _excluded_file(p,roots['c'])]
        if not units:raise ValueError('No C translation units selected for linked build')
        for f in c:f['link_units']=units
    for language,items in [('c',c),('rust',r)]:
        if not items:
            diagnostics.append({'language':language,'kind':'empty_inventory','reason':'No definitions extracted under the supplied build configuration; coverage is not established'})
    for f in c+r:f['id']=identity(f)
    write(out/'inventory-c.json',c);write(out/'inventory-rust.json',r);write(out/'extraction-diagnostics.json',diagnostics)
    hints,rejected=load_provenance(args.provenance,c,r)
    priorities,unmapped=coverage_priorities(args.coverage,c,roots['c'])
    from .verify import scalar_input_support
    support={identity(f):scalar_input_support(f) for f in c}
    for value in support.values():value['scheduling_rank']=0 if value['eligible'] else 2
    from .buffer import c_shape,proposals as buffer_proposals
    from .memory import c_shape as memory_shape,proposals as memory_proposals
    from .records import c_shape as record_shape,proposals as record_proposals
    records_enabled=getattr(args,'records',True) and not getattr(args,'contract',None)
    memory_bound=getattr(args,'memory_max_elements',3) if not getattr(args,'contract',None) else 0
    loop_bound=getattr(args,'loop_bound',16)
    buffer_bound=getattr(args,'buffer_max_length',0) if not getattr(args,'contract',None) else 0
    if buffer_bound:
        for f in c:
            if c_shape(f):support[identity(f)]={'eligible':True,'scheduling_rank':1,'scope':'possible bounded buffer relation; signature/behavior unestablished'}
    if memory_bound:
        for f in c:
            if memory_shape(f):support[identity(f)]={'eligible':True,'scheduling_rank':1,'scope':'possible typed memory relation; extent/aliasing hypotheses require checking'}
    if records_enabled:
        for f in c:
            if record_shape(f):support[identity(f)]={'eligible':True,'scheduling_rank':1,'scope':'possible logical record relation; field/state hypotheses require checking'}
    ordered=sorted(c,key=lambda f:(-priorities.get(identity(f),0),support[identity(f)]['scheduling_rank'],f['file'],f['line']))
    rust={identity(f):f for f in r};results=[];checks=0;agent_calls=0;verified_candidates=0
    ci=RegionIndex(c);ri=RegionIndex(r)
    indexer=CandidateIndex(r,getattr(args,"candidate_pool",256),source_inventory=c)
    config=None
    if args.llm:
        key=os.environ.get(args.api_key_env,'')
        if not key:raise ValueError('Missing configured API-key environment variable; no credential was saved')
        config=LLMConfig(base_url=args.base_url,model=args.model,api_key=key,timeout=args.api_timeout)
    contract = json.loads(args.contract.read_text()) if getattr(args,'contract',None) else None
    crate_config = None
    if (roots['rust']/'Cargo.toml').is_file() or getattr(args,'cargo_manifest',None):
        crate_config={'manifest':getattr(args,'cargo_manifest',None) or 'Cargo.toml', 'package':getattr(args,'cargo_package',None), 'profile':getattr(args,'cargo_profile','release'), 'features':getattr(args,'cargo_feature',[]), 'no_default_features':getattr(args,'no_default_features',False)}
    from .verify import verify_pair
    # Never store credentials or arbitrary environment variables in run config.
    write(out/'run-config.json',{'project':args.project,'llm_requested':args.llm,'model':args.model if args.llm else None,'k':args.k,'max_functions':args.max_functions,'max_checks':args.max_checks,'max_agent_calls':args.max_agent_calls,'rounds':args.rounds,'permutations':args.permutations,'c_flags':args.c_flag,'c_link_mode':link_mode,'record_contract_inference':records_enabled,'compile_commands_sha256':cbuild['sha256'] if cbuild else None,'timeout_s':args.timeout,'cargo':crate_config,'contract':contract,'candidate_pool':getattr(args,'candidate_pool',256),'buffer_max_length':buffer_bound,'memory_max_elements':memory_bound,'loop_bound':loop_bound,'correspondence_source':'independent inventories and indexed structural/interface retrieval; provenance optional','scheduling':'uncovered-region priority, then scalar signatures, then bounded-buffer signatures, then other signatures; source order within groups'})
    for index,cf in enumerate(ordered):
        row={'c_entry':identity(cf),'c_name':cf['name'],'c_region':ci.region(cf),'coverage_priority':priorities.get(identity(cf),0),'signature_preflight':support[identity(cf)],'status':'UNKNOWN','correspondence':'HYPOTHESIS','attempts':[],'agent_proposals':[]}
        results.append(row)
        if index>=args.max_functions or checks>=args.max_checks:
            row['reason']='Explicit verification budget exhausted';continue
        pool,retrieval=indexer.retrieve(cf,hints.get(identity(cf),[]),list(range(max(0,len(cf['params'])-4),len(cf['params'])+5)) if memory_bound and memory_shape(cf) else ([len(cf['params'])-1] if buffer_bound and c_shape(cf) else []));row['retrieval']=retrieval
        candidates=rank(cf,pool,args.k,hints.get(identity(cf),[]),c_index=ci,rust_index=ri);row['candidates']=candidates
        done=set();feedback=[];proved=[]
        for iteration in range(args.rounds):
            if iteration:
                candidates=rank(cf,pool,min(len(pool),args.k*(iteration+1)),hints.get(identity(cf),[]),c_index=ci,rust_index=ri)
                row.setdefault('expanded_candidate_rounds',[]).append(candidates)
            trials=[]
            if config and agent_calls+2<=args.max_agent_calls:
                try:
                    agent_calls+=2
                    proposal=propose(cf,c,r,candidates,config,feedback,memory_bound=memory_bound,loop_bound=loop_bound)
                    row['agent_proposals'].append(proposal)
                    if proposal['status']=='proposed':trials.append((proposal['rust_entry'],proposal['argument_mapping'],'agent',proposal['rust_region']))
                except Exception as exc:
                    # Do not log provider HTTP bodies, keys, or arbitrary model text.
                    row['agent_proposals'].append({'status':'uncertain','reason':type(exc).__name__+' during proposal/review'})
            for cand in candidates:
                rf=rust[cand['rust_id']]
                mappings=memory_proposals(cf,rf,memory_bound,args.permutations,loop_bound) if memory_bound else []
                if not mappings and records_enabled:mappings=record_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag)
                if not mappings:mappings=buffer_proposals(cf,rf,buffer_bound,args.permutations) if buffer_bound else []
                for mapping in mappings or argument_maps(cf,rf,args.permutations):trials.append((identity(rf),mapping,'bounded-search',ri.region(rf)['members']))
            for rid,mapping,origin,members in trials:
                signature=json.dumps([rid,mapping],sort_keys=True)
                if signature in done:continue
                if checks>=args.max_checks:break
                done.add(signature)
                try:
                    if isinstance(mapping,list):
                        from .verify import _signature
                        _signature(cf,rust[rid],mapping,crate_context=crate_config is not None)
                    elif mapping.get('kind')=='bounded_memory':
                        from .memory import plan as preflight
                        preflight(cf,rust[rid],mapping,crate_config is not None)
                    elif mapping.get('kind')=='flat_record':
                        from .records import plan as preflight
                        preflight(cf,rust[rid],mapping,crate_config is not None)
                except (ValueError,TypeError,KeyError) as exc:
                    row.setdefault('rejected_relations',[]).append({'rust_entry':rid,'argument_mapping':mapping,'status':'UNKNOWN','reason':str(exc),'stage':'typed_relation_preflight'})
                    continue
                checks+=1
                attempt={'rust_entry':rid,'rust_region':members,'argument_mapping':mapping,'origin':origin,'artifact_directory':f'checks/{checks:05d}'}
                row['attempts'].append(attempt)
                try:
                    outcome=verify_pair(cf,rust[rid],mapping,roots['c'],roots['rust'],out/attempt['artifact_directory'],timeout_s=args.timeout,c_flags=args.c_flag,crate_config=crate_config,contract=contract,scalar_loop_bound=loop_bound)
                except Exception as exc:outcome={'status':'UNKNOWN','reason':type(exc).__name__+' in verification backend'}
                attempt['verification']=outcome
                status=outcome.get('status','UNKNOWN')
                feedback.append({'rust_entry':rid,'argument_mapping':mapping,'status':status,'reason':outcome.get('reason'),'counterexample':outcome.get('counterexample')})
                if status=='PROVED_SCOPED':proved.append(attempt);verified_candidates+=1
            if proved or checks>=args.max_checks:break
        if proved:
            row['status']='PROVED_SCOPED_CANDIDATE'
            row['correspondence']='AMBIGUOUS_VERIFIED_CANDIDATES' if len(proved)>1 else 'ONE_VERIFIED_CANDIDATE_WITHIN_BUDGET'
            row['proved_candidates']=[{'rust_entry':a['rust_entry'],'argument_mapping':a['argument_mapping'],'artifact_directory':a['artifact_directory']} for a in proved]
        elif any(a['verification'].get('status')=='DIFFERENT' for a in row['attempts']):
            row['status']='CANDIDATE_DIFFERENCES';row['reason']='Differences may mean a translation defect, wrong correspondence, or wrong argument relation; no automatic project refutation'
        else:row['reason']='No supported verified candidate within the search/build budgets'
        write(out/'results.json',results)
        print(f"{cf['file']}:{cf['line']} {cf['name']}: {row['status']}",flush=True)
    integrity=all(hashes(original[k])==initial[k] and hashes(roots[k])==initial[k] for k in roots)
    if not integrity:
        for row in results:
            row['status']='UNKNOWN';row['reason']='Source integrity failed';row.pop('proved_candidates',None)
            for attempt in row['attempts']:
                attempt['verification']['valid_for_run']=False
                attempt['verification']['status']='UNKNOWN'
                attempt['verification']['reason']='Run source integrity failed; retained check artifacts are invalidated'
    from .diagnostics import coverage
    verification_coverage=coverage(results,diagnostics)
    write(out/'verification-coverage.json',verification_coverage)
    import csv
    with (out/'function-coverage.csv').open('w',newline='') as stream:
        writer=csv.writer(stream);writer.writerow(['c_entry','function','status','attempted','proof_contract_hashes','unresolved_reason'])
        for row in verification_coverage['functions']:
            writer.writerow([row['c_entry'],row['name'],row['status'],row['attempted'],';'.join(c.get('sha256','') for c in row['contracts'] if c),row.get('unresolved_reason','')])
    write(out/'diagnoses.json',{'counts':verification_coverage['diagnosis_counts'],'details':verification_coverage['diagnosis_detail_counts'], 'classification':'Candidate differences cannot uniquely distinguish wrong matches from translation bugs.'})
    write(out/'results.json',results)
    counts=dict(collections.Counter(x['status'] for x in results))
    summary={'schema_version':2,'project':args.project,'c_functions':len(c),'rust_functions':len(r),'statuses':counts,'checks_attempted':checks,'verified_candidate_attempts':verified_candidates if integrity else 0,'agent_call_budget_debits':agent_calls,'source_integrity':integrity,'extraction_diagnostics':len(diagnostics),'rejected_provenance':rejected,'unmapped_coverage_regions':unmapped,'region_obligations_discharged':0,'whole_project_equivalence':'UNKNOWN','seconds':round(time.monotonic()-started,2),'scope':'Candidate scalar and bounded typed memory-state checking on the compiled target; disjoint initialized regions and checked termination; no arbitrary heap or whole-repository proof','toolchain_scope':'Recorded in per-check artifacts; original source trees snapshotted','llm_live_requested':args.llm}
    write(out/'summary.json',summary)
    lines=['# Automatic region matching and verification','',f"Project: {args.project}",f"Inventory: {len(c)} C functions; {len(r)} Rust functions.",f"Results: {json.dumps(counts)}",f"Verification attempts: {checks}. Source integrity: {integrity}.",'','A scalar proof applies to the recorded candidate and argument relation. Correspondence confidence is not proof of intended translation identity. Different candidates can be mathematically equivalent. Candidate differences are not automatically translation defects.','', 'Helper closures describe structural regions; the verifier compiles complete original source and lets the optimizer handle helper restructuring. Arbitrary state relations and receiver/heap interfaces remain UNKNOWN.','', 'No uncovered caller region or whole project is marked verified. Source/build/agent failures and budget exclusions remain explicit.','', 'See results.json, extraction-diagnostics.json, source-manifest.json and checks/ for inspectable evidence.']
    (out/'REPORT.md').write_text('\n'.join(lines)+'\n')
    return 0 if integrity and c and r else 2


def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--project',required=True);p.add_argument('--c-root',type=Path,required=True);p.add_argument('--rust-root',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--llm',action='store_true');p.add_argument('--model',default='deepseek-chat');p.add_argument('--base-url',default='https://api.deepseek.com');p.add_argument('--api-key-env',default='DEEPSEEK_API_KEY');p.add_argument('--api-timeout',type=int,default=60)
    p.add_argument('--k',type=int,default=6);p.add_argument('--max-functions',type=int,default=20);p.add_argument('--max-checks',type=int,default=80);p.add_argument('--max-agent-calls',type=int,default=12);p.add_argument('--rounds',type=int,default=2);p.add_argument('--permutations',type=int,default=6);p.add_argument('--timeout',type=int,default=20)
    p.add_argument('--candidate-pool',type=int,default=256)
    p.add_argument('--buffer-max-length',type=int,choices=range(0,9),default=3,help='Infer read-only byte-buffer contracts up to this length; 0 disables')
    p.add_argument('--memory-max-elements',type=int,choices=range(0,17),default=3,help='Infer typed disjoint memory contracts; 0 disables')
    p.add_argument('--loop-bound',type=int,choices=range(1,65),default=16)
    p.add_argument('--compile-commands',type=Path)
    p.add_argument('--c-link-mode',choices=['auto','single','all'],default='auto')
    p.add_argument('--no-records',dest='records',action='store_false',default=True)
    p.add_argument('--contract',type=Path)
    p.add_argument('--cargo-manifest');p.add_argument('--cargo-package');p.add_argument('--cargo-profile',default='release')
    p.add_argument('--cargo-feature',action='append',default=[]);p.add_argument('--no-default-features',action='store_true')
    p.add_argument('--provenance',type=Path);p.add_argument('--coverage',type=Path);p.add_argument('--c-flag',action='append',default=[])
    args=p.parse_args(argv)
    if any(getattr(args,k)<1 for k in ['candidate_pool','k','max_functions','max_checks','rounds','permutations','timeout','api_timeout']) or args.max_agent_calls<0:p.error('Budgets must be positive (agent calls may be zero)')
    if args.llm and not args.base_url.startswith('https://'):p.error('Model endpoint requires HTTPS')
    previous=signal.getsignal(signal.SIGTERM)
    def cancelled(signum,frame):
        # Unwind the backend's BaseException cleanup so its separate compiler/
        # worker sessions are killed and reaped before the parent exits.
        raise KeyboardInterrupt('verification cancelled')
    signal.signal(signal.SIGTERM,cancelled)
    try:return run(args)
    except KeyboardInterrupt:print('Pipeline cancelled; incomplete evidence is not accepted.',file=sys.stderr);return 130
    except Exception as exc:print('Pipeline failed:',type(exc).__name__,str(exc),file=sys.stderr);return 2
    finally:signal.signal(signal.SIGTERM,previous)

if __name__=='__main__':raise SystemExit(main())
