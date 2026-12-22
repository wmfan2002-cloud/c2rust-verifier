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
    from .process_env import register
    register(getattr(args,'api_key_env','DEEPSEEK_API_KEY'))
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
    preparation={}
    from .prepare import missing_local_headers
    missing_headers=missing_local_headers(roots['c']) if getattr(args,'auto_prepare',True) else []
    if getattr(args,'prepare_build',False) or missing_headers:
        from .prepare import prepare_c
        from .verify import _execute
        preparation['c']=prepare_c(roots['c'],out/'build-preparation/c',_execute,time.monotonic()+getattr(args,'prepare_timeout',120))
        preparation['c']['trigger']='explicit_request' if getattr(args,'prepare_build',False) else 'missing_quoted_headers_with_original_make_rules'
        preparation['c']['missing_headers_before']=missing_headers
    if getattr(args,'fetch_dependencies',False):
        from .prepare import cargo_dependencies
        from .verify import _execute
        preparation['rust']=cargo_dependencies(roots['rust'],out/'build-preparation/rust',_execute,time.monotonic()+getattr(args,'prepare_timeout',120),True,getattr(args,'cargo_manifest',None) or 'Cargo.toml')
    prepared={k:hashes(p) for k,p in roots.items()}
    write(out/'prepared-source-manifest.json',prepared)
    write(out/'build-preparation.json',preparation)
    diagnostics=[]
    cbuild=None
    if preparation.get('c',{}).get('compiler_records') and not getattr(args,'compile_commands',None):
        from .cbuild import load as load_cbuild
        cbuild=load_cbuild(Path(preparation['c']['compilation_database']),roots['c'],roots['c'])
        write(out/'c-build-context.json',cbuild)
        diagnostics.extend({'language':'c','kind':'compile_configuration_rejected',**r} for r in cbuild['rejected'])

    if getattr(args,'compile_commands',None):
        from .cbuild import load as load_cbuild
        cbuild=load_cbuild(args.compile_commands,original['c'],roots['c'])
        write(out/'c-build-context.json',cbuild)
        diagnostics.extend({'language':'c','kind':'compile_configuration_rejected',**r} for r in cbuild['rejected'])
    cs,rs=extract_pair(roots['c'],roots['rust'],diagnostics=diagnostics,c_flags=args.c_flag,compile_config=cbuild['entries'] if cbuild else None)
    c=[f.to_dict() for f in cs];r=[f.to_dict() for f in rs]
    link_mode=getattr(args,'c_link_mode','auto')
    if link_mode=='all':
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
    for f in c:
        f['auto_link']=link_mode!='single'
        f['build_cache']=str(out/'build-cache/c-providers')
        f['project_compile_flags']=cbuild['entries'] if cbuild else {}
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
    from .state_records import c_shape as state_shape,proposals as state_proposals
    from .record_returns import c_shape as record_return_shape,proposals as record_return_proposals
    from .borrowed_heap import proposals as footprint_proposals
    from .heap_graph import c_shape as heap_graph_shape,proposals as heap_graph_proposals
    from .string_contracts import c_shape as string_shape,proposals as string_proposals
    from .char_contracts import c_shape as char_shape,proposals as char_proposals
    from .finite_contracts import proposals as finite_proposals
    records_enabled=getattr(args,'records',True) and not getattr(args,'contract',None)
    char_enabled=not getattr(args,'contract',None)
    memory_bound=getattr(args,'memory_max_elements',3) if not getattr(args,'contract',None) else 0
    loop_bound=getattr(args,'loop_bound',16)
    buffer_bound=getattr(args,'buffer_max_length',0) if not getattr(args,'contract',None) else 0
    if buffer_bound:
        for f in c:
            if c_shape(f):support[identity(f)]={'eligible':True,'scheduling_rank':1,'scope':'possible bounded buffer relation; signature/behavior unestablished'}
    if memory_bound:
        for f in c:
            if memory_shape(f):support[identity(f)]={'eligible':True,'scheduling_rank':1,'scope':'possible typed memory relation; extent/aliasing hypotheses require checking'}
    compositional_enabled=getattr(args,'compositional',True)
    advanced_memory_enabled=getattr(args,'advanced_memory',True)
    if records_enabled:
        for f in c:
            if record_shape(f) or state_shape(f):support[identity(f)]={'eligible':True,'scheduling_rank':1,'scope':'possible logical record relation; field/state hypotheses require checking'}
    if records_enabled:
        for f in c:
            if record_return_shape(f,advanced_memory=advanced_memory_enabled):support[identity(f)]={'eligible':True,'scheduling_rank':1,'scope':'possible by-value or heap logical record-return relation; declarations and every returned field require checking'}
    if records_enabled and advanced_memory_enabled:
        for f in c:
            if not support[identity(f)]['eligible'] and heap_graph_shape(f):
                support[identity(f)]={'eligible':True,'scheduling_rank':1,'scope':'possible bounded heap-graph relation; recursive pointer topologies require checking'}
    string_bound=min(4, max(3, buffer_bound)) if (not getattr(args,'contract',None) and advanced_memory_enabled) else 0
    if string_bound:
        for f in c:
            if not support[identity(f)]['eligible'] and string_shape(f):
                support[identity(f)]={'eligible':True,'scheduling_rank':1,'scope':'possible bounded C-string/byte-slice relation; NUL/ASCII/nullability preconditions require checking'}
    if char_enabled:
        for f in c:
            if char_shape(f):support[identity(f)]={'eligible':True,'scheduling_rank':0,'scope':'possible plain-C-char byte-pattern relation; signedness behavior checked in the actual compilation'}
    if char_enabled:
        for f in c:
            if any(p["type"] in f.get("enum_types",{}) for p in f["params"]):support[identity(f)]={"eligible":True,"scheduling_rank":0,"scope":"possible explicit enum domain; caller satisfaction unproved"}
    from .compositional import build_call_graphs,SummaryStore,build_function_summary
    c_graph,r_graph=build_call_graphs(c,r)
    write(out/'call-graphs.json',{'c':c_graph.to_dict(),'rust':r_graph.to_dict()})
    from .adaptive import transitive_users,namespace_ties
    demand=transitive_users(c_graph) if compositional_enabled else {}
    summary_store=SummaryStore()
    if compositional_enabled:
        ordered=sorted(c,key=lambda f:(-priorities.get(identity(f),0),support[identity(f)]['scheduling_rank'],-demand.get(identity(f),0),c_graph.topo_depth.get(identity(f),0),f['file'],f['line']))
    else:
        ordered=sorted(c,key=lambda f:(-priorities.get(identity(f),0),support[identity(f)]['scheduling_rank'],f['file'],f['line']))
    rust={identity(f):f for f in r};results=[];checks=0;agent_calls=0;verified_candidates=0
    ci=RegionIndex(c);ri=RegionIndex(r)
    indexer=CandidateIndex(r,getattr(args,"candidate_pool",256),source_inventory=c)
    config=None
    if args.llm:
        key=os.environ.get(args.api_key_env,'')
        if not key or not getattr(args,'authorize_source',False):
            write(out/'ai-skipped.json',{'reason':'missing credential or source authorization','deterministic_mode_preserved':True})
        else:
            config=LLMConfig(base_url=args.base_url,model=args.model,api_key=key,timeout=args.api_timeout,
                usage_path=str(out/'deepseek-usage.json'),source_authorized=True,reasoning_effort=getattr(args,'reasoning_effort','high'),
                budget_usd=getattr(args,'api_budget_usd',0),max_requests=getattr(args,'max_agent_calls',12),
                concurrency=getattr(args,'api_concurrency',2),stream=getattr(args,'api_stream',False),max_tokens=getattr(args,'api_max_tokens',4096),retries=getattr(args,'api_retries',2),
                cache_dir=str(getattr(args,'api_cache_dir')) if getattr(args,'api_cache_dir',None) else None)
            from .llm import get_client as _init_llm_client
            _init_llm_client(config)
    contract = json.loads(args.contract.read_text()) if getattr(args,'contract',None) else None
    crate_config = None
    if (roots['rust']/'Cargo.toml').is_file() or getattr(args,'cargo_manifest',None):
        crate_config={'manifest':getattr(args,'cargo_manifest',None) or 'Cargo.toml', 'package':getattr(args,'cargo_package',None), 'profile':getattr(args,'cargo_profile','release'), 'features':getattr(args,'cargo_feature',[]), 'no_default_features':getattr(args,'no_default_features',False), 'shared_target_dir': str((out / '_shared_cargo_target').resolve())}
    from .verify import verify_pair,_CALLEE_SUMMARIES_CTX,_ADVANCED_MEMORY_CTX,_PBT_PREFILTER_CTX,_UNBOUNDED_INDUCTION_CTX,_EXPORT_VERUS_CTX,_JOBS_CTX,_ADAPTIVE_TIMEOUT_CTX
    from .ownership_contracts import detect_relation as detect_ownership_relation
    from .io_contracts import detect_relation as detect_io_relation
    from .composite_contracts import proposals as composite_proposals, composite_shape, relational_proposals
    from .proof_cache import ProofCache, compute_tree_fingerprint
    from .parallel import compute_dag_levels, run_parallel_map
    import threading
    pbt_prefilter_enabled=getattr(args,'pbt_prefilter',True)
    unbounded_induction_enabled=getattr(args,'unbounded_induction',True)
    export_verus_enabled=getattr(args,'export_verus',True)
    adaptive_timeout_enabled=getattr(args,'adaptive_timeout',True)
    jobs=max(1,int(getattr(args,'jobs',1) or 1))
    proof_cache_dir=getattr(args,'proof_cache_dir',None)
    proof_cache_enabled=bool(getattr(args,'proof_cache',False) or proof_cache_dir is not None)
    proof_cache=ProofCache(cache_dir=proof_cache_dir,enabled=proof_cache_enabled)
    c_tree_fp=compute_tree_fingerprint(roots['c'],('.c','.h','.inc')) if proof_cache_enabled else ''
    r_tree_fp=compute_tree_fingerprint(roots['rust'],('.rs',),('Cargo.toml','Cargo.lock')) if proof_cache_enabled else ''
    # Optional v1.5 fuzzing-first repository-level differential fuzzing stage
    diff_fuzz_report=None
    fuzz_harness_dir=getattr(args,'fuzz_harness',None)
    if fuzz_harness_dir is not None:
        from .diff_fuzz import generate_heldout_corpus, evaluate_differential_fuzz
        hdir=Path(fuzz_harness_dir).resolve()
        hspec=json.loads((hdir/'harness.json').read_text(encoding='utf-8'))
        fuzz_out=out/'differential-fuzz'
        fuzz_corpus=getattr(args,'fuzz_corpus',None)
        cov_info=None
        if fuzz_corpus is None:
            gen=generate_heldout_corpus(hspec,roots['c'],hdir,fuzz_out/'corpus',iters=int(getattr(args,'fuzz_iters',hspec.get('fuzz_iters',4000))),max_len=int(hspec.get('max_len',1024)),max_corpus=int(hspec.get('max_corpus',400)))
            fuzz_corpus=Path(gen['frozen_corpus_dir'])
            cov_info=gen['coverage']
        diff_fuzz_report=evaluate_differential_fuzz(hspec,roots['c'],roots['rust'],hdir,Path(fuzz_corpus),fuzz_out/'eval',shared_target_dir=(out/'_shared_fuzz_target'),coverage_info=cov_info)
        write(out/'differential-fuzz.json',diff_fuzz_report)
    # Never store credentials or arbitrary environment variables in run config.
    write(out/'run-config.json',{'project':args.project,'llm_requested':args.llm,'model':args.model if args.llm else None,'k':args.k,'max_functions':args.max_functions,'max_checks':args.max_checks,'max_agent_calls':args.max_agent_calls,'rounds':args.rounds,'permutations':args.permutations,'c_flags':args.c_flag,'c_link_mode':link_mode,'record_contract_inference':records_enabled,'record_return_contract_inference':records_enabled,'plain_char_bitpattern_inference':char_enabled,'compositional_verification':compositional_enabled,'advanced_memory_verification':advanced_memory_enabled,'pbt_prefilter':pbt_prefilter_enabled,'unbounded_induction':unbounded_induction_enabled,'export_verus':export_verus_enabled,'adaptive_timeout':adaptive_timeout_enabled,'jobs':jobs,'proof_cache_enabled':proof_cache_enabled,'fuzz_first':bool(fuzz_harness_dir),'string_slice_max_length':string_bound,'compile_commands_sha256':cbuild['sha256'] if cbuild else None,'timeout_s':args.timeout,'cargo':crate_config,'contract':contract,'candidate_pool':getattr(args,'candidate_pool',256),'buffer_max_length':buffer_bound,'memory_max_elements':memory_bound,'loop_bound':loop_bound,'correspondence_source':'independent inventories and indexed structural/interface retrieval; provenance optional','scheduling':'uncovered priority and signature tier, transitive demand, then dependency-ready waves' if compositional_enabled else 'uncovered-region priority, then scalar signatures, then bounded-buffer signatures, then other signatures; source order within groups'})
    state_lock=threading.Lock()
    results_by_idx=[None]*len(ordered)
    max_fns = len(ordered) if args.max_functions == 0 else args.max_functions
    for index,cf in enumerate(ordered):
        results_by_idx[index]={'c_entry':identity(cf),'c_name':cf['name'],'c_region':ci.region(cf),'coverage_priority':priorities.get(identity(cf),0),'signature_preflight':support[identity(cf)],'status':'UNKNOWN','correspondence':'HYPOTHESIS','attempts':[],'agent_proposals':[]}
        if index>=max_fns:
            results_by_idx[index]['reason']='Explicit verification budget exhausted'

    def _process_function(item):
        nonlocal checks, agent_calls, verified_candidates
        index, cf = item
        row = results_by_idx[index]
        with state_lock:
            if checks>=args.max_checks:
                row['reason']='Explicit verification budget exhausted'
                return row, []
        has_stream_shape = len(cf['params']) in (3, 5) and any('*' in p.get('type','') for p in cf['params'])
        widen = (memory_bound and memory_shape(cf)) or (string_bound and string_shape(cf)) or (records_enabled and state_shape(cf)) or composite_shape(cf) or has_stream_shape
        pool,retrieval=indexer.retrieve(cf,hints.get(identity(cf),[]),list(range(max(0,len(cf['params'])-4),len(cf['params'])+5)) if widen else ([len(cf['params'])-1] if buffer_bound and c_shape(cf) else []));row['retrieval']=retrieval
        ties=namespace_ties(cf,pool,c_graph,r_graph) if compositional_enabled else {}
        row['caller_tie_evidence']=ties
        row['reachable_callers']=demand.get(identity(cf),0)
        ranked=rank(cf,pool,len(pool),hints.get(identity(cf),[]),c_index=ci,rust_index=ri,caller_ties=ties)
        candidates=ranked[:args.k];row['candidates']=candidates
        family_trials=[]
        if advanced_memory_enabled and records_enabled and crate_config and not getattr(args,'contract',None):
            from .families import routes
            from importlib.util import find_spec
            if all(find_spec(n) is not None for n in ('tree_sitter','tree_sitter_rust','tree_sitter_c','z3')):
                family_trials=routes(cf,[rust[x['rust_id']] for x in ranked],ties)
                row['family_routes']=[dict(rust_entry=rid,form=m['form'],hypothesis=True) for rid,m in family_trials[:args.k*args.rounds]]
        from .correspondence import decision
        row['matching_decision']=decision(candidates)
        done=set();feedback=[];proved=[];proved_rids=set();new_summaries=[]
        for iteration in range(args.rounds):
            if iteration:
                candidates=ranked[:args.k*(iteration+1)]
                row.setdefault('expanded_candidate_rounds',[]).append(candidates)
            trials=[]
            llm_only_unresolved=bool(getattr(args,'llm_only_unresolved',False))
            should_run_llm_match=bool(config) and (not llm_only_unresolved or iteration>0 or row['matching_decision']['status']=='ABSTAIN')
            if should_run_llm_match:
                can_call=False
                with state_lock:
                    if agent_calls+2<=args.max_agent_calls:
                        agent_calls+=2;can_call=True
                if can_call:
                    try:
                        import copy as _copy
                        from .llm import get_client as _get_client
                        _get_client(config)
                        task_cfg=_copy.copy(config)
                        task_cfg.task='difficult' if row['matching_decision']['status']=='ABSTAIN' else 'matching'
                        relations={}
                        for candidate in candidates:
                            rid=candidate['rust_id'];rf=rust[rid]
                            options=[]
                            if advanced_memory_enabled:
                                own_rel=detect_ownership_relation(cf,rf)
                                if own_rel is not None:options.append(own_rel)
                                io_rel=detect_io_relation(cf,rf)
                                if io_rel is not None:options.append(io_rel)
                            if records_enabled:
                                options+=record_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag)
                                options+=state_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag,advanced_memory=advanced_memory_enabled)
                                options+=record_return_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag,advanced_memory=advanced_memory_enabled)
                                if advanced_memory_enabled:
                                    options+=heap_graph_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag)
                            if string_bound:
                                options+=string_proposals(cf,rf,string_bound,args.permutations,loop_bound)
                            if advanced_memory_enabled:
                                options+=composite_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag,advanced_memory=advanced_memory_enabled)
                            if options:relations[rid]=options
                        proposal=propose(cf,c,r,candidates,task_cfg,feedback,memory_bound=memory_bound,loop_bound=loop_bound,relation_hypotheses=relations)
                        row['agent_proposals'].append(proposal)
                        if proposal['status']=='proposed':trials.append((proposal['rust_entry'],proposal['argument_mapping'],'agent',proposal['rust_region']))
                    except Exception as exc:
                        row['agent_proposals'].append({'status':'uncertain','reason':type(exc).__name__+' during proposal/review'})
            limit=args.k*(iteration+1)
            routes_now=family_trials[:limit]
            trials.extend((rid,m,'source-induction',ri.region(rust[rid])['members']) for rid,m in routes_now)
            scheduled={rid for rid,m in routes_now}
            for cand in candidates:
                if cand['rust_id'] not in scheduled and len(scheduled)>=limit:continue
                scheduled.add(cand['rust_id'])
                rf=rust[cand['rust_id']]
                mappings=footprint_proposals(cf,rf) if advanced_memory_enabled and records_enabled else []
                if not mappings and advanced_memory_enabled and crate_config and not getattr(args,'contract',None):
                    mappings=relational_proposals(cf,rf,roots['c'],roots['rust'],loop_bound,args.c_flag)[:args.permutations]
                if not mappings and advanced_memory_enabled:
                    own_rel=detect_ownership_relation(cf,rf)
                    if own_rel is not None:mappings=[own_rel]
                if not mappings and advanced_memory_enabled:
                    io_rel=detect_io_relation(cf,rf)
                    if io_rel is not None:mappings=[io_rel]
                if not mappings and memory_bound:mappings=memory_proposals(cf,rf,memory_bound,args.permutations,loop_bound,advanced_memory=advanced_memory_enabled)
                if not mappings and records_enabled:mappings=record_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag)
                if not mappings and records_enabled:
                    relation_diagnostics=[]
                    mappings=state_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag,diagnostics=relation_diagnostics,advanced_memory=advanced_memory_enabled)
                    if relation_diagnostics:
                        row.setdefault('relation_generation_diagnostics',[]).append({'rust_entry':identity(rf),'family':'logical_state','evidence':relation_diagnostics})
                if not mappings and records_enabled:mappings=record_return_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag,advanced_memory=advanced_memory_enabled)
                if not mappings and records_enabled and advanced_memory_enabled:mappings=heap_graph_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag)
                if not mappings and string_bound:mappings=string_proposals(cf,rf,string_bound,args.permutations,loop_bound)
                if not mappings and advanced_memory_enabled:mappings=composite_proposals(cf,rf,roots['c'],roots['rust'],args.permutations,loop_bound,c_flags=args.c_flag,advanced_memory=advanced_memory_enabled)
                if not mappings and char_enabled:mappings=char_proposals(cf,rf,args.permutations,loop_bound,crate_context=crate_config is not None)
                if not mappings and char_enabled:mappings=finite_proposals(cf,rf,roots['c'],roots['rust'],limit=args.permutations,loop_bound=loop_bound)
                if not mappings:mappings=buffer_proposals(cf,rf,buffer_bound,args.permutations) if buffer_bound else []
                generated=mappings or argument_maps(cf,rf,args.permutations)
                if not generated:
                    row.setdefault('relation_generation_diagnostics',[]).append({'rust_entry':identity(rf),'family':'all_enabled','evidence':[{'stage':'relation_generation','reason':'No relation emitted by enabled bounded generators; this is not evidence that no correspondence exists'}]})
                for mapping in generated:
                    origin='source-induction' if isinstance(mapping,dict) and mapping.get('kind')=='relational_family' else 'bounded-search'
                    trials.append((identity(rf),mapping,origin,ri.region(rf)['members']))
            budget_hit=False
            from .adaptive import role_conflict
            for rid,mapping,origin,members in trials:
                conflict=role_conflict(cf['name'],rust[rid]['name'])
                if conflict and not getattr(args,'contract',None):
                    row.setdefault('role_abstentions',{})[rid]=conflict
                    continue
                signature=json.dumps([rid,mapping],sort_keys=True)
                if signature in done or rid in proved_rids:continue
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
                    elif mapping.get('kind')=='record_return':
                        from .record_returns import plan as preflight
                        preflight(cf,rust[rid],mapping,crate_config is not None)
                    elif mapping.get('kind')=='bounded_heap_graph':
                        from .heap_graph import plan as preflight
                        preflight(cf,rust[rid],mapping,crate_config is not None)
                    elif mapping.get('kind')=='bounded_c_string_slice':
                        from .string_contracts import plan as preflight
                        preflight(cf,rust[rid],mapping,crate_config is not None)
                    elif mapping.get('kind')=='composite_contract':
                        from .composite_contracts import plan as preflight
                        preflight(cf,rust[rid],mapping,crate_config is not None)
                    elif mapping.get('kind')=='bounded_ownership':
                        from .ownership_contracts import plan as preflight
                        preflight(cf,rust[rid],mapping,crate_config is not None)
                    elif mapping.get('kind')=='bounded_stream_io':
                        from .io_contracts import plan as preflight
                        preflight(cf,rust[rid],mapping,crate_config is not None)
                    elif mapping.get('kind')=='plain_char_bits':
                        from .char_contracts import plan as preflight
                        preflight(cf,rust[rid],mapping,crate_config is not None)
                except (ValueError,TypeError,KeyError) as exc:
                    row.setdefault('rejected_relations',[]).append({'rust_entry':rid,'argument_mapping':mapping,'status':'UNKNOWN','reason':str(exc),'stage':'typed_relation_preflight'})
                    continue
                with state_lock:
                    if checks>=args.max_checks:
                        budget_hit=True
                        break
                    checks+=1
                    chk_id=checks
                attempt={'rust_entry':rid,'rust_region':members,'argument_mapping':mapping,'origin':origin,'artifact_directory':f'checks/{chk_id:05d}'}
                row['attempts'].append(attempt)
                with state_lock:
                    dep_info=summary_store.resolve_caller_dependencies(cf,rust[rid],c_graph,r_graph) if compositional_enabled else None
                active_summaries=dep_info['verified_callee_summaries'] if dep_info else None
                cache_key=None
                outcome=None
                cached_summary=None
                was_cache_miss=False
                chk_elapsed=0.0
                if proof_cache_enabled:
                    cache_crate={k:v for k,v in (crate_config or {}).items() if k!='shared_target_dir'}
                    cache_key=proof_cache.make_key(
                        c_fingerprint=c_tree_fp,
                        rust_fingerprint=r_tree_fp,
                        entry={'c_entry':identity(cf),'rust_entry':rid,'mapping':mapping,'contract':contract},
                        c_build_cfg={'c_flags':args.c_flag,'link_mode':link_mode,'unit_flags':cf.get('compile_flags'),
                                     'project_flags':cf.get('project_compile_flags'),'units':cf.get('link_units')},
                        rust_build_cfg=cache_crate,
                        callee_summaries=active_summaries,
                        extra={'timeout_s':args.timeout,'loop_bound':loop_bound,'advanced_memory':advanced_memory_enabled,'pbt_prefilter':pbt_prefilter_enabled,'unbounded_induction':unbounded_induction_enabled},
                    )
                    outcome,cached_summary=proof_cache.get_entry(cache_key)
                    if outcome is not None and outcome.get('status')=='PROVED_SCOPED' and not (
                        outcome.get('proof_cache',{}).get('evidence_files') and
                        outcome.get('query_replay',{}).get('matches') and outcome.get('source_inputs_unchanged')):
                        outcome,cached_summary=None,None
                    if outcome is not None:
                        chk_dir=out/attempt['artifact_directory']
                        chk_dir.mkdir(parents=True,exist_ok=True)
                        outcome['artifacts']={'directory':str(chk_dir),'result':str(chk_dir/'result.json')}
                        write(chk_dir/'result.json',outcome)
                if outcome is None:
                    was_cache_miss=True
                    token=_CALLEE_SUMMARIES_CTX.set(active_summaries)
                    mem_token=_ADVANCED_MEMORY_CTX.set(advanced_memory_enabled)
                    pbt_token=_PBT_PREFILTER_CTX.set(pbt_prefilter_enabled)
                    ind_token=_UNBOUNDED_INDUCTION_CTX.set(unbounded_induction_enabled)
                    verus_token=_EXPORT_VERUS_CTX.set(export_verus_enabled)
                    jobs_token=_JOBS_CTX.set(1 if jobs>1 else 1)
                    adapt_token=_ADAPTIVE_TIMEOUT_CTX.set(adaptive_timeout_enabled)
                    t_chk0=time.monotonic()
                    try:
                        outcome=verify_pair(cf,rust[rid],mapping,roots['c'],roots['rust'],out/attempt['artifact_directory'],timeout_s=args.timeout,c_flags=args.c_flag,crate_config=crate_config,contract=contract,scalar_loop_bound=loop_bound)
                    except Exception as exc:outcome={'status':'UNKNOWN','reason':type(exc).__name__+' in verification backend'}
                    finally:
                        chk_elapsed=time.monotonic()-t_chk0
                        _ADAPTIVE_TIMEOUT_CTX.reset(adapt_token)
                        _JOBS_CTX.reset(jobs_token)
                        _EXPORT_VERUS_CTX.reset(verus_token)
                        _UNBOUNDED_INDUCTION_CTX.reset(ind_token)
                        _PBT_PREFILTER_CTX.reset(pbt_token)
                        _ADVANCED_MEMORY_CTX.reset(mem_token)
                        _CALLEE_SUMMARIES_CTX.reset(token)
                attempt['verification']=outcome
                status=outcome.get('status','UNKNOWN')
                summary_obj=None
                if dep_info is not None:
                    ir_reuses=outcome.get('solver',{}).get('summary_reuses',[])
                    ir_reuses=list(ir_reuses)
                    for extent in (outcome.get('extent_results') or outcome.get('topologies') or []):
                        if isinstance(extent,dict):ir_reuses.extend(extent.get('summary_reuses',[]))
                    attempt['compositional']={
                        'c_topo_depth':c_graph.topo_depth.get(identity(cf),0),
                        'c_internal_callees':dep_info['c_internal_callees'],
                        'rust_internal_callees':dep_info['rust_internal_callees'],
                        'supplied_summaries':[s['summary_id'] for s in dep_info['verified_callee_summaries']],
                        'unverified_c_callees':dep_info['unverified_c_callees'],
                        'ir_summary_reuses':ir_reuses,
                    }
                    if status=='PROVED_SCOPED':
                        consumed={rec.get('summary_id') for rec in ir_reuses}
                        used_list=[s for s in dep_info['verified_callee_summaries'] if s['summary_id'] in consumed]
                        attempt['compositional']['used_summaries']=[s['summary_id'] for s in used_list]
                        attempt['compositional']['composition_depth']=0 if not used_list else 1+max(int(s.get('composition_depth',0)) for s in used_list)
                        if not was_cache_miss and cached_summary is not None:
                            summary_obj=dict(cached_summary)
                            summary_obj['artifact_directory']=str(out/attempt['artifact_directory'])
                            new_summaries.append(summary_obj)
                            attempt['compositional']['generated_summary_id']=summary_obj['summary_id']
                        else:
                            try:
                                summary_obj=build_function_summary(cf,rust[rid],mapping,outcome,out/attempt['artifact_directory'],used_summaries=used_list)
                                new_summaries.append(summary_obj)
                                attempt['compositional']['generated_summary_id']=summary_obj['summary_id']
                            except ValueError:
                                pass
                    elif status=='UNKNOWN':
                        reason_text=str(outcome.get('reason',''))
                        if 'unverified callee dependency' in reason_text or dep_info['unverified_c_callees']:
                            attempt['compositional']['composition_failure']='unverified_callee_dependency'
                        elif dep_info['verified_callee_summaries'] and 'safety' in reason_text:
                            attempt['compositional']['composition_failure']='callee_precondition_or_safety_unestablished'
                        elif dep_info['verified_callee_summaries']:
                            attempt['compositional']['composition_failure']='caller_verification_failed_with_valid_summaries'
                if was_cache_miss and proof_cache_enabled and cache_key is not None:
                    proof_cache.put(cache_key,outcome,chk_elapsed,summary=summary_obj,evidence_dir=out/attempt['artifact_directory'])
                feedback.append({'rust_entry':rid,'argument_mapping':mapping,'status':status,'reason':outcome.get('reason'),'counterexample':outcome.get('counterexample')})
                if status=='PROVED_SCOPED':
                    proved.append(attempt);proved_rids.add(rid)
                    with state_lock:
                        verified_candidates+=1
            if proved or budget_hit:break
        if config and getattr(args,'llm_contract_gen',False) and not proved and not contract and row['attempts']:
            scalar_fail=next((a for a in row['attempts'] if isinstance(a.get('argument_mapping'),list) and a.get('verification',{}).get('status') in {'UNKNOWN','DIFFERENT'}),None)
            if scalar_fail is not None:
                can_contract_call=False
                with state_lock:
                    if agent_calls+1<=args.max_agent_calls:
                        agent_calls+=1;can_contract_call=True
                if can_contract_call:
                    from .semantic_agent import propose_contract
                    rid=scalar_fail['rust_entry'];mapping=scalar_fail['argument_mapping']
                    try:
                        c_props=propose_contract(cf,rust[rid],scalar_fail['verification'],config,loop_bound=loop_bound,max_proposals=2)
                    except Exception as exc:
                        c_props=[];row.setdefault('agent_contract_proposals',[]).append({'status':'SKIPPED','reason':f'{type(exc).__name__}: {exc}'})
                    for cp in c_props:
                        with state_lock:
                            if checks>=args.max_checks:break
                            checks+=1;chk_id=checks
                        c_attempt={'rust_entry':rid,'rust_region':scalar_fail.get('rust_region',[]),'argument_mapping':mapping,'origin':'agent-scoped-contract','proposed_contract':cp['contract'],'proposal_rationale':cp['rationale'],'artifact_directory':f'checks/{chk_id:05d}'}
                        try:
                            c_out=verify_pair(cf,rust[rid],mapping,roots['c'],roots['rust'],out/c_attempt['artifact_directory'],timeout_s=args.timeout,c_flags=args.c_flag,crate_config=crate_config,contract=cp['contract'],scalar_loop_bound=loop_bound)
                        except Exception as exc:
                            c_out={'status':'UNKNOWN','reason':type(exc).__name__+' in contract verification backend'}
                        c_attempt['verification']=c_out
                        row['attempts'].append(c_attempt)
                        row.setdefault('agent_contract_proposals',[]).append({'contract_sha256':cp['validated_sha256'],'rationale':cp['rationale'],'verified_status':c_out.get('status')})
                        if c_out.get('status')=='PROVED_SCOPED':
                            # Retain the conditional theorem, but never let a proposed
                            # post-hoc restriction discharge the original obligation.
                            c_attempt['conditional_evidence']=c_out
                            c_attempt['verification']={'status':'UNKNOWN',
                                'reason':'Only an agent-proposed restricted contract was proved'}
                            break
        if proved:
            row['status']='PROVED_SCOPED_CANDIDATE'
            row['correspondence']='AMBIGUOUS_VERIFIED_CANDIDATES' if len(proved)>1 else 'ONE_VERIFIED_CANDIDATE_WITHIN_BUDGET'
            row['proved_candidates']=[{'rust_entry':a['rust_entry'],'argument_mapping':a['argument_mapping'],'artifact_directory':a['artifact_directory']} for a in proved]
        elif any(a['verification'].get('status')=='DIFFERENT' for a in row['attempts']):
            row['status']='CANDIDATE_DIFFERENCES';row['reason']='Differences may mean a translation defect, wrong correspondence, or wrong argument relation; no automatic project refutation'
        else:row['reason']='No supported verified candidate within the search/build budgets'
        print(f"{cf['file']}:{cf['line']} {cf['name']}: {row['status']}",flush=True)
        return row, new_summaries

    active_items=[(i,cf) for i,cf in enumerate(ordered) if i<max_fns]
    if (jobs>1 or compositional_enabled) and len(active_items)>1:
        waves=compute_dag_levels(
            active_items,
            key_fn=lambda it: identity(it[1]),
            deps_fn=lambda it: c_graph.edges.get(identity(it[1]), ()) if compositional_enabled else (),
        )
        from .adaptive import schedule_wave
        for step,wave in enumerate(waves):
            if compositional_enabled:
                wave=schedule_wave(wave,c_graph,summary_store.by_c_entry,priorities,demand)
                for rank_in_wave,(idx,_) in enumerate(wave):
                    results_by_idx[idx]['schedule']=dict(wave=step,rank=rank_in_wave+1)
            wave_out=run_parallel_map(wave,_process_function,max_workers=jobs)
            for _row, sums in wave_out:
                for sobj in sums:
                    summary_store.register(sobj)
            write(out/'results.json',results_by_idx)
    else:
        for item in active_items:
            _row, sums = _process_function(item)
            for sobj in sums:
                summary_store.register(sobj)
            write(out/'results.json',results_by_idx)
    results=results_by_idx
    integrity=all(hashes(original[k])==initial[k] and hashes(roots[k])==prepared[k] for k in roots)
    if not integrity:
        for row in results:
            row['status']='UNKNOWN';row['reason']='Source integrity failed';row.pop('proved_candidates',None)
            for attempt in row['attempts']:
                attempt['verification']['valid_for_run']=False
                attempt['verification']['status']='UNKNOWN'
                attempt['verification']['reason']='Run source integrity failed; retained check artifacts are invalidated'
    from .diagnostics import coverage
    write(out/'function-summaries.json',summary_store.to_dict())
    from .adaptive import route
    for cf,row in zip(ordered,results):
        row['triage']=route(cf,row)
    verification_coverage=coverage(results,diagnostics,summary_store=summary_store,compositional_enabled=compositional_enabled,advanced_memory_enabled=advanced_memory_enabled)
    write(out/'verification-coverage.json',verification_coverage)
    import csv
    with (out/'function-coverage.csv').open('w',newline='') as stream:
        writer=csv.writer(stream);writer.writerow(['c_entry','function','status','attempted','proof_contract_hashes','unresolved_reason'])
        for row in verification_coverage['functions']:
            writer.writerow([row['c_entry'],row['name'],row['status'],row['attempted'],';'.join(c.get('sha256','') for c in row['contracts'] if c),row.get('unresolved_reason','')])
    write(out/'diagnoses.json',{'counts':verification_coverage['diagnosis_counts'],'details':verification_coverage['diagnosis_detail_counts'], 'classification':'Candidate differences cannot uniquely distinguish wrong matches from translation bugs.'})
    write(out/'results.json',results)
    from .feedback import build as build_feedback
    write(out/'transpiler-feedback.json',build_feedback(results,args.project))
    counts=dict(collections.Counter(x['status'] for x in results))
    summary={'schema_version':2,'project':args.project,'c_functions':len(c),'rust_functions':len(r),'statuses':counts,'checks_attempted':checks,'verified_candidate_attempts':verified_candidates if integrity else 0,'agent_call_budget_debits':agent_calls,'source_integrity':integrity,'extraction_diagnostics':len(diagnostics),'rejected_provenance':rejected,'unmapped_coverage_regions':unmapped,'region_obligations_discharged':0,'whole_project_equivalence':'UNKNOWN','seconds':round(time.monotonic()-started,2),'performance':{'jobs':jobs,'adaptive_timeout':adaptive_timeout_enabled,'proof_cache':proof_cache.stats()},'differential_fuzz':({k:v for k,v in diff_fuzz_report.items() if k!='failures'} if diff_fuzz_report is not None else None),'scope':'Candidate scalar and bounded typed memory-state checking on the compiled target; disjoint initialized regions and checked termination; no arbitrary heap or whole-repository proof','toolchain_scope':'Recorded in per-check artifacts; original source trees snapshotted','llm_live_requested':args.llm}
    write(out/'summary.json',summary)
    lines=['# Automatic region matching and verification','',f"Project: {args.project}",f"Inventory: {len(c)} C functions; {len(r)} Rust functions.",f"Results: {json.dumps(counts)}",f"Verification attempts: {checks}. Source integrity: {integrity}.",'','A scalar proof applies to the recorded candidate and argument relation. Correspondence confidence is not proof of intended translation identity. Different candidates can be mathematically equivalent. Candidate differences are not automatically translation defects.','', 'Helper closures describe structural regions; the verifier compiles complete original source and lets the optimizer handle helper restructuring. Arbitrary state relations and receiver/heap interfaces remain UNKNOWN.','', 'No uncovered caller region or whole project is marked verified. Source/build/agent failures and budget exclusions remain explicit.','', 'See results.json, extraction-diagnostics.json, source-manifest.json and checks/ for inspectable evidence.']
    (out/'REPORT.md').write_text('\n'.join(lines)+'\n')
    if getattr(args,'repair',False) and integrity:
        from .repair import repair as attempt_repair
        import copy
        repair_rows=[]
        def repair_priority(row):
            return (not any(a['verification'].get('counterexample',{}).get('diagnosis_hint','').startswith('NaN-sensitive') for a in row['attempts']), row['c_entry'])
        for row in sorted(results,key=repair_priority):
            # A verified alternative relation makes this row ambiguous; do not
            # repair rejected permutations of a demonstrably matching candidate.
            if row['status']=='PROVED_SCOPED_CANDIDATE':continue
            seen_rust_targets=set()
            for attempt in sorted(row['attempts'],key=lambda a:(not a['verification'].get('counterexample',{}).get('diagnosis_hint','').startswith('NaN-sensitive'),row['attempts'].index(a))):
                if len(repair_rows)>=getattr(args,'repair_max_functions',1):break
                if attempt['verification'].get('status')!='DIFFERENT':continue
                if attempt['rust_entry'] in seen_rust_targets:continue
                path=out/attempt['artifact_directory']
                if not ((path/'worker-input.json').exists() or any(path.glob('*/worker-input.json'))):continue
                seen_rust_targets.add(attempt['rust_entry'])
                destination=out/'repairs'/str(len(repair_rows))
                fixed=attempt_repair(path,roots['c'],roots['rust'],destination,max_patches=getattr(args,'repair_max_patches',6),timeout=args.timeout,test_timeout=getattr(args,'repair_test_timeout',180),llm_config=config,max_rounds=getattr(args,'repair_rounds',3))
                if fixed['accepted']:
                    next_args=copy.copy(args);next_args.llm=False;next_args.repair=False;next_args.prepare_build=False;next_args.fetch_dependencies=False
                    next_args.c_root=roots['c'];next_args.rust_root=Path(fixed['repaired_rust_root']);next_args.out=destination/'repository-recheck'
                    code=run(next_args)
                    def proof_keys(rows):
                        keys=set()
                        for r in rows:
                            for a in r['attempts']:
                                if a['verification'].get('status')=='PROVED_SCOPED':
                                    rf=a['verification'].get('candidate',{}).get('rust',{})
                                    rid=(rf.get('file'),rf.get('qualified_name') or rf.get('name')) if rf else a['rust_entry']
                                    keys.add(json.dumps([r['c_entry'],rid,a['argument_mapping'],a['verification'].get('observation_contract')],sort_keys=True))
                        return keys
                    new=json.loads((next_args.out/'results.json').read_text()) if code==0 else []
                    preserved=proof_keys(results)<=proof_keys(new)
                    fixed['repository_recheck']={'exit_code':code,'prior_proofs_preserved':preserved,'directory':str(next_args.out)}
                    if code or not preserved:fixed.update(accepted=False,status='REJECTED_REPOSITORY_REGRESSION')
                    write(destination/'repair-result.json',fixed)
                repair_rows.append({'c_entry':row['c_entry'],'rust_entry':attempt['rust_entry'],**fixed})
                if fixed['accepted']:break
        write(out/'repair-summary.json',{'attempted':len(repair_rows),'accepted_candidate_repairs':sum(x['accepted'] for x in repair_rows),'confirmed_translation_defects':0,'results':repair_rows,'original_sources_modified':False})
    if config and getattr(args,'diagnose_unknown',False) and integrity:
        from .semantic_agent import diagnose
        from .llm import LLMError
        suggestions=[]
        for row in results:
            unknown=next((a for a in row['attempts'] if a['verification'].get('status')=='UNKNOWN'),None)
            if unknown is None:continue
            try:
                suggestion=diagnose(unknown['verification'],config)
                suggestions.append({'c_entry':row['c_entry'],'rust_entry':unknown['rust_entry'],'suggestion':suggestion})
            except (LLMError,ValueError) as exc:
                suggestions.append({'c_entry':row['c_entry'],'status':'SKIPPED','reason':str(exc)})
                break
            if len(suggestions)>=getattr(args,'max_diagnoses',2):break
        write(out/'agent-diagnoses.json',{'suggestions':suggestions,'changes_verdict':False})
    if config and config._client:write(out/'deepseek-usage.json',config._client.report())
    return 0 if integrity and c and r else 2


def main(argv=None):
    from . import __version__
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--version",action="version",version=__version__)
    p.add_argument('--project',required=True);p.add_argument('--c-root',type=Path,required=True);p.add_argument('--rust-root',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    p.add_argument('--llm',action='store_true');p.add_argument('--model',default='auto');p.add_argument('--base-url',default='https://api.deepseek.com');p.add_argument('--api-key-env',default='DEEPSEEK_API_KEY');p.add_argument('--api-timeout',type=int,default=60)
    p.add_argument('--authorize-source',action='store_true',help='Authorize minimized source transmission to DeepSeek')
    p.add_argument('--reasoning-effort',choices=['none','low','high','max'],default='high')
    p.add_argument('--api-budget-usd',type=float,default=0.0)
    p.add_argument('--api-max-tokens',type=int,default=4096)
    p.add_argument('--api-retries',type=int,default=2)
    p.add_argument('--api-concurrency',type=int,default=2)
    p.add_argument('--api-stream',action='store_true')
    p.add_argument('--api-cache-dir',type=Path,default=None,help='Optional content-addressed response cache directory to optimize API consumption')
    p.add_argument('--llm-only-unresolved',action='store_true',default=False,help='Invoke LLM matching only when deterministic ranking abstains or fails to prove')
    p.add_argument('--llm-contract-gen',action='store_true',default=False,help='Allow LLM to propose machine-validated scalar integer_ranges contracts for unresolved pairs (independently SMT-verified)')
    p.add_argument('--diagnose-unknown',action='store_true')
    p.add_argument('--max-diagnoses',type=int,choices=range(1,9),default=2)
    p.add_argument('--k',type=int,default=6);p.add_argument('--max-functions',type=int,default=20);p.add_argument('--max-checks',type=int,default=80);p.add_argument('--max-agent-calls',type=int,default=12);p.add_argument('--rounds',type=int,default=2);p.add_argument('--permutations',type=int,default=6);p.add_argument('--timeout',type=int,default=20)
    p.add_argument('--repair',action='store_true',help='Try bounded candidate repairs on copies; formal, native and regression gates required')
    p.add_argument('--repair-max-functions',type=int,default=1);p.add_argument('--repair-max-patches',type=int,default=6);p.add_argument('--repair-rounds',type=int,choices=range(1,6),default=3);p.add_argument('--repair-test-timeout',type=int,default=180)
    p.add_argument('--prepare-build',action='store_true',help='Run recognized C project build rules in the snapshot and capture compiler arguments')
    p.add_argument('--fetch-dependencies',action='store_true',help='Fetch declared Cargo dependencies before offline verification')
    p.add_argument('--prepare-timeout',type=int,default=120)
    p.add_argument('--no-auto-prepare',dest='auto_prepare',action='store_false',help='Disable automatic original Makefile build when quoted headers are missing')
    p.add_argument('--candidate-pool',type=int,default=256)
    p.add_argument('--buffer-max-length',type=int,choices=range(0,9),default=3,help='Infer read-only byte-buffer contracts up to this length; 0 disables')
    p.add_argument('--memory-max-elements',type=int,choices=range(0,17),default=3,help='Infer typed disjoint memory contracts; 0 disables')
    p.add_argument('--loop-bound',type=int,choices=range(1,65),default=16)
    p.add_argument('--compile-commands',type=Path)
    p.add_argument('--c-link-mode',choices=['auto','single','all'],default='auto')
    p.add_argument('--no-records',dest='records',action='store_false',default=True)
    p.add_argument('--compositional',dest='compositional',action='store_true',default=True,help='Enable call-graph bottom-up scheduling and formal function summary reuse (default)')
    p.add_argument('--no-compositional',dest='compositional',action='store_false',help='Disable compositional verification and summary reuse')
    p.add_argument('--advanced-memory',dest='advanced_memory',action='store_true',default=True,help='Enable v1.2+ advanced pointer aliasing, nullability, heap graph, and C-string/slice verification (default)')
    p.add_argument('--no-advanced-memory',dest='advanced_memory',action='store_false',help='Disable v1.2+ advanced pointer, heap graph, and string/slice extensions')
    p.add_argument('--pbt-prefilter',dest='pbt_prefilter',action='store_true',default=True,help='Enable safety-verified Tier-1 native differential PBT pre-filter before quantified SMT solving (default)')
    p.add_argument('--no-pbt-prefilter',dest='pbt_prefilter',action='store_false',help='Disable Tier-1 native PBT pre-filter')
    p.add_argument('--unbounded-induction',dest='unbounded_induction',action='store_true',default=True,help='Enable QF_ABV unbounded relational loop induction upgrade for single-array read-only loops (default)')
    p.add_argument('--no-unbounded-induction',dest='unbounded_induction',action='store_false',help='Disable unbounded relational loop induction')
    p.add_argument('--export-verus',dest='export_verus',action='store_true',default=True,help='Export unverified Verus proof-obligation scaffolds when checks hit loop_bound_cutoff (default)')
    p.add_argument('--no-export-verus',dest='export_verus',action='store_false',help='Disable automatic Verus proof-obligation scaffold export')
    p.add_argument('--jobs',type=int,default=1,help='Parallel worker count for DAG-wave function verification (default: 1)')
    p.add_argument('--proof-cache',dest='proof_cache',action='store_true',default=False,help='Enable SHA-256 content-addressed persistent proof caching')
    p.add_argument('--no-proof-cache',dest='proof_cache',action='store_false',help='Disable persistent proof caching')
    p.add_argument('--proof-cache-dir',type=Path,default=None,help='Explicit directory for persistent proof cache (implies --proof-cache)')
    p.add_argument('--adaptive-timeout',dest='adaptive_timeout',action='store_true',default=True,help='Enable complexity-aware adaptive per-query SMT timeouts (default)')
    p.add_argument('--no-adaptive-timeout',dest='adaptive_timeout',action='store_false',help='Disable adaptive SMT timeouts')
    p.add_argument('--fuzz-harness',type=Path,default=None,help='Run fuzzing-first repository-level differential fuzzing using the specified harness directory')
    p.add_argument('--fuzz-corpus',type=Path,default=None,help='Reuse an existing frozen held-out fuzz corpus directory (requires --fuzz-harness)')
    p.add_argument('--fuzz-iters',type=int,default=4000,help='SanitizerCoverage corpus generation iterations when generating a new corpus')
    p.add_argument('--contract',type=Path)
    p.add_argument('--cargo-manifest');p.add_argument('--cargo-package');p.add_argument('--cargo-profile',default='release')
    p.add_argument('--cargo-feature',action='append',default=[]);p.add_argument('--no-default-features',action='store_true')
    p.add_argument('--provenance',type=Path);p.add_argument('--coverage',type=Path);p.add_argument('--c-flag',action='append',default=[])
    args=p.parse_args(argv)
    if any(getattr(args,k)<1 for k in ['candidate_pool','k','max_checks','rounds','permutations','timeout','api_timeout']) or args.max_functions<0 or args.max_agent_calls<0:p.error('Budgets must be positive (max-functions and agent calls may be zero)')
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
