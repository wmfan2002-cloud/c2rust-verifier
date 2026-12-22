"""Evidence-based diagnoses and inventory-scoped verification coverage."""
from collections import Counter

def diagnose(result, artifact_dir=None):
    status=result.get('status'); reason=str(result.get('reason','')).lower()
    if status=='UNKNOWN' and artifact_dir is not None and (result.get('solver') or {}).get('memory_safety_query')=='sat':
        from .checked_numeric import boundary_diagnosis
        boundary=boundary_diagnosis(result, artifact_dir)
        if boundary:
            return boundary
    if status=='PROVED_SCOPED': return {'category':'scoped_proof','translation_identity':'unestablished'}
    if status=='DIFFERENT' and result.get('counterexample',{}).get('confirmed'):
        return {'category':'replayed_candidate_difference','translation_identity':'unestablished',
                'possible_causes':['incorrect_correspondence','incorrect_argument_relation','translation_defect']}
    viols = result.get('safety_violations') or result.get('solver',{}).get('safety_violations') or []
    if not viols and result.get('extent_results'):
        for er in result['extent_results']:
            if er.get('safety_violations'):
                viols = er['safety_violations']; break
    if 'timeout' in reason or 'timed out' in reason or 'budget exceeded' in reason or 'unknown'==reason: category='resource_or_solver_limit'
    elif viols and any(v.get('kind','').startswith('callee_') for v in viols) or 'callee_aliasing_precondition' in reason or 'callee_nullability_precondition' in reason or 'callee_range_precondition' in reason: category='callee_precondition_violation'
    elif viols and any(v.get('kind') in {'use_after_free','double_free','invalid_free','memory_leak','heap_layout_mismatch','uninitialized_read','null_dereference','dangling_dereference','out_of_bounds','alignment_violation','readonly_write'} for v in viols) or 'memory safety violation (' in reason or 'undef operand' in reason or 'poison' in reason: category='memory_safety_violation'
    elif any(x in reason for x in ['safety not established','safety or bounded termination','safety or','loop_bound_cutoff','no returns']): category='contract_safety_or_termination_unestablished'
    elif any(x in reason for x in ['stale','integrity','changed']): category='invalid_evidence'
    elif any(x in reason for x in ['build failed','linked build','liblto','llvm-link','cargo','compiler','c-ir','rust-ir','clang and rustc','symbol provider','link failure','selected library module graph','module inclusion']): category='build_or_configuration'
    elif any(x in reason for x in ['mapping','bijection','signedness','preserve width']): category='incompatible_candidate_relation'
    elif 'unverified callee dependency' in reason: category='unverified_callee_dependency'
    elif any(x in reason for x in ['recursive or deep local call','cyclic cfg','recursive records','bounded heap memory budget']): category='unsupported_heap_graph_or_recursion'
    elif any(x in reason for x in ['unsupported','require','receiver','floating','contract','instruction syntax:','access outside declared allocations:']): category='unsupported_feature_or_contract'
    else: category='unclassified_failure'
    answer={'category':category,'reason':result.get('reason','No supported evidence established')}
    if viols:
        answer['safety_violations']=viols
    if artifact_dir is None and result.get('diagnosis',{}).get('detail'):
        return result['diagnosis']
    detail='unresolved'; next_step='Inspect retained evidence; preserve UNKNOWN.'
    if category=='memory_safety_violation':
        primary = next((v for v in viols if v.get('kind') in {'use_after_free','double_free','invalid_free','memory_leak','heap_layout_mismatch','uninitialized_read','null_dereference','dangling_dereference','out_of_bounds','alignment_violation','readonly_write'}), None)
        if primary:
            detail=primary['kind']
            answer['violating_language']=primary.get('language')
        else:
            import re as _re
            m_v = _re.search(r'memory safety violation \(([^ )]+)', reason)
            detail = m_v.group(1) if m_v else ('undefined_behavior_undef_or_poison' if ('undef operand' in reason or 'poison' in reason) else 'memory_safety_violation')
        next_step=f'Confirmed {detail} witness in memory-safety.smt2. Fix the memory safety defect or strengthen explicit contract preconditions; never weaken safety gates.'
    elif category=='callee_precondition_violation':
        primary = next((v for v in viols if v.get('kind','').startswith('callee_')), None)
        detail = primary['kind'] if primary else 'callee_precondition_violation'
        next_step='Caller violated a verified callee summary precondition (aliasing, nullability, or input range). Verify the callee under a broader contract or guard the call site.'
    elif category=='unverified_callee_dependency':
        detail='missing_verified_callee_summary'; next_step='Verify the callee first or enable compositional verification so a verified summary can be reused.'
    elif category=='unsupported_heap_graph_or_recursion':
        detail='recursive_or_unbounded_heap_structure'; next_step='Use bounded heap-graph verification within explicit node/depth bounds or supply an inductive invariant; preserve UNKNOWN otherwise.'
    elif category=='unsupported_feature_or_contract':
        detail=('memory_or_pointer_interface' if any(x in reason for x in ['*','pointer','slice','receiver','state relation','&','instruction: load','instruction: store','getelementptr']) else
                'unsupported_scalar_type' if 'scalar type' in reason else
                'unresolved_source_scope' if 'qualified' in reason or 'conditional' in reason else 'unsupported_behavior_or_contract')
        next_step='Add a checked contract/backend for this feature; do not discard its behavior.'
    elif category=='incompatible_candidate_relation':
        detail='typed_argument_or_return_relation'; next_step='Try another candidate or justify a new checked state/type relation.'
    elif category=='contract_safety_or_termination_unestablished':
        detail='all_input_safety_obligation_failed';next_step='Inspect unsafe_input_bits and memory-safety/definedness query. A failing safety condition is not a replayed translation difference; do not narrow the domain silently.'
    elif category=='resource_or_solver_limit':
        detail='timeout_or_solver_unknown'; next_step='Inspect stage log and retry with a larger recorded budget if appropriate.'
    elif category=='build_or_configuration':
        detail='compiler_or_configuration_failure'; next_step='Reproduce the retained build command and resolve the compiler diagnostic.'
        if 'did not yield one bridge' in reason or 'module graph' in reason or 'module inclusion' in reason:
            detail='inactive_or_unresolved_module'; next_step='Confirm selected package, active module and Cargo feature configuration.'
        if artifact_dir is not None:
            from pathlib import Path
            for name in ['cargo-metadata.log','cargo-build.log','c-ir.log','c-native.log','c-linked-ir.log','c-linked-native.log','c-lto-merge.log','rust-ir.log','rust-native.log']:
                path=Path(artifact_dir)/name
                if not path.is_file(): continue
                text=path.read_text(errors='replace').lower()
                choices=[
                    (['no matching package named','failed to get','failed to load manifest for dependency','failed to read'], 'dependency_resolution', 'Restore declared dependencies and lockfile; populate the Cargo cache before offline verification.'),
                    (['alias width mismatch','alias signedness mismatch','integer kind mismatch','scalar kind mismatch','signature differs from inventory'], 'adapter_type_mismatch', 'Re-extract the inventory and inspect the proposed typed relation.'),
                    (['undefined symbols','undefined reference','linking with'], 'link_failure', 'Supply the original translation-unit/library link configuration.'),
                    (['file not found','could not find','unresolved import','cannot find'], 'missing_include_import_or_symbol', 'Check include paths, active modules, generated files and dependency configuration.')]
                for needles, kind, fix in choices:
                    if any(x in text for x in needles):
                        detail=kind;next_step=fix;answer['evidence_log']=name;break
                if 'evidence_log' in answer:break
    answer.update(detail=detail,next_step=next_step)
    return answer

def _memory(contract):
    # Historical evidence may describe a frame in prose.
    memory=(contract or {}).get('memory')
    return memory if isinstance(memory,dict) else {}


def function_resolution(row):
    """Report the reached stage without inventing causes for unexecuted checks."""
    attempts=row.get('attempts',[])
    if any(a.get('verification',{}).get('status')=='PROVED_SCOPED' for a in attempts):
        return {'stage':'scoped_proof','causes':[]}
    if attempts:
        return {'stage':'verification','causes':[diagnose(a['verification']) for a in attempts]}
    if row.get('reason')=='Explicit verification budget exhausted':
        return {'stage':'not_scheduled','causes':[{'category':'search_budget_exhausted','reason':row['reason']}]}
    rejected=row.get('rejected_relations',[])
    evidence=row.get('relation_generation_diagnostics',[])
    causes=[dict(diagnose({'status':'UNKNOWN','reason':r['reason']}),stage=r.get('stage'),rust_entry=r.get('rust_entry')) for r in rejected]
    for candidate in evidence:
        for e in candidate.get('evidence',[]):
            causes.append({'category':'relation_generation_unresolved','rust_entry':candidate.get('rust_entry'),**e})
    if rejected:return {'stage':'relation_preflight','causes':causes}
    if not row.get('candidates'):
        return {'stage':'candidate_retrieval','causes':[{'category':'no_retrieved_candidate','reason':'No candidate recorded; absence of a corresponding function is not established'}]}
    if not causes:causes=[{'category':'no_generated_relation','reason':'No checked relation recorded; historical evidence does not identify which generator rejected it'}]
    return {'stage':'relation_generation','causes':causes}


def coverage(rows, diagnostics, *, summary_store=None, compositional_enabled=True, advanced_memory_enabled=True):
    counts=Counter(); details=Counter(); entries=[]
    comp_failures=Counter(); independent_proofs=0; compositional_proofs=0
    reused_summaries=set(); ir_reuse_sites=0; total_solver_seconds=0.0
    for row in rows:
        attempts=row.get('attempts',[])
        for a in attempts:
            a['diagnosis']=diagnose(a['verification']);counts[a['diagnosis']['category']]+=1;details[a['diagnosis'].get('detail',a['diagnosis']['category'])]+=1
            solver_sec=float(a['verification'].get('solver',{}).get('seconds') or 0.0)
            total_solver_seconds+=solver_sec
            comp=a.get('compositional') or a['verification'].get('compositional') or {}
            if comp.get('composition_failure'):
                comp_failures[comp['composition_failure']]+=1
            for r in comp.get('ir_summary_reuses',[]):
                if r.get('summary_id'):reused_summaries.add(r['summary_id'])
                ir_reuse_sites+=1
            for sid in comp.get('used_summaries',[]):
                reused_summaries.add(sid)
        proofs=[a for a in attempts if a['verification'].get('status')=='PROVED_SCOPED']
        is_comp_proof=any(
            bool((a.get('compositional') or a['verification'].get('compositional') or {}).get('used_summaries'))
            or bool((a.get('compositional') or a['verification'].get('compositional') or {}).get('ir_summary_reuses'))
            for a in proofs
        )
        if proofs:
            if is_comp_proof:compositional_proofs+=1
            else:independent_proofs+=1
        entries.append({'c_entry':row['c_entry'],'name':row['c_name'],'attempted':bool(attempts),
                        'status':row['status'],'contracts':[a['verification'].get('observation_contract') for a in proofs],'preflight_rejections':len(row.get('rejected_relations',[])),
                        'unresolved_reason':row.get('reason'),'signature_preflight':row.get('signature_preflight'),'diagnoses':[a['diagnosis'] for a in attempts],
                        'compositional_proof':is_comp_proof if proofs else False,
                        'composition_depth':max([int((a.get('compositional') or a['verification'].get('compositional') or {}).get('composition_depth',0)) for a in proofs],default=0),
                        'used_summaries':sorted({sid for a in proofs for sid in (a.get('compositional') or a['verification'].get('compositional') or {}).get('used_summaries',[])}),
                        'resolution':function_resolution(row)})
    proved=sum(e['status']=='PROVED_SCOPED_CANDIDATE' for e in entries)
    checks=sum(len(r.get('attempts',[])) for r in rows)
    check_proofs=sum(a['verification'].get('status')=='PROVED_SCOPED' for r in rows for a in r.get('attempts',[]))
    summaries_generated=len(summary_store.summaries) if summary_store is not None else proved
    return {'denominator':'extracted C function definitions, including budget-excluded entries',
            'inventory_complete':False,'inventory_diagnostics':len(diagnostics),'functions_in_inventory':len(entries),
            'functions_attempted':sum(e['attempted'] for e in entries),'relations_rejected_preflight':sum(e['preflight_rejections'] for e in entries),'functions_with_scoped_candidate_proof':proved,
            'scoped_candidate_coverage':proved/len(entries) if entries else None,
            'candidate_checks_attempted':checks,'candidate_checks_proved':check_proofs,
            'candidate_check_proof_rate':check_proofs/checks if checks else None,
            'compositional_verification':{
                'enabled':compositional_enabled,
                'functions_proved_independently':independent_proofs,
                'functions_proved_compositionally':compositional_proofs,
                'summaries_generated':summaries_generated,
                'unique_summaries_reused':len(reused_summaries),
                'ir_call_sites_summarized':ir_reuse_sites,
                'composition_failures':dict(comp_failures),
            },
            'solver_execution_seconds':round(total_solver_seconds,4),
            'function_resolution_counts':dict(Counter(e['resolution']['stage'] for e in entries)),
            'coverage_warning':'Inventory-scoped function coverage and attempted candidate-check proof rate have different denominators; neither establishes repository equivalence or intended correspondence.',
            'functions_with_bounded_buffer_proof':sum(any(c and _memory(c).get('policy')=='readonly_single_byte_buffer' or c and _memory(c).get('policy')=='bounded_disjoint_regions' for c in e['contracts']) for e in entries),
            'functions_with_unrestricted_scalar_proof':sum(any(c and _memory(c).get('policy')=='no_observable_access' and c.get('inputs')=='all_c_defined' for c in e['contracts']) for e in entries),
            'functions_with_restricted_scalar_proof':sum(any(c and isinstance(c.get('inputs'),dict) for c in e['contracts']) for e in entries),
            'functions_with_final_memory_proof':sum(any(c and any(o in c.get('observations',[]) for o in ['all_final_region_bytes','all_final_logical_integer_fields','all final logical field bits for every record']) for c in e['contracts']) for e in entries),
            'functions_with_record_state_proof':sum(any(c and c.get('kind') in {'logical_flat_record','logical_record_state'} for c in e['contracts']) for e in entries),
            'functions_with_record_return_proof':sum(any(c and c.get('kind')=='logical_record_return' for c in e['contracts']) for e in entries),
            'functions_with_heap_graph_proof':sum(any(c and c.get('kind')=='bounded_heap_graph' for c in e['contracts']) for e in entries),
            'functions_with_string_slice_proof':sum(any(c and c.get('kind')=='bounded_c_string_slice' for c in e['contracts']) for e in entries),
            'functions_with_unbounded_induction_proof':sum(any(a['verification'].get('status')=='PROVED_SCOPED' and bool(a['verification'].get('unbounded_induction',{}).get('verified')) for a in r.get('attempts',[])) for r in rows),
            'pbt_prefilter_counterexamples':sum(a['verification'].get('status')=='DIFFERENT' and a['verification'].get('counterexample',{}).get('discovery_tier')=='native_pbt_prefilter' for r in rows for a in r.get('attempts',[])),
            'verus_obligations_exported':sum(bool(a['verification'].get('verus_obligation')) for r in rows for a in r.get('attempts',[])),
            'functions_with_plain_char_bitpattern_proof':sum(any(c and c.get('kind')=='plain_char_bits' for c in e['contracts']) for e in entries),'proof_families':feature_coverage(rows),
            'unresolved_functions':len(entries)-proved,'test_coverage':None,'uncovered_regions_discharged':0,
            'repository_equivalence':'UNKNOWN','diagnosis_counts':dict(counts),'diagnosis_detail_counts':dict(details),'functions':entries}


def feature_coverage(rows):
    families={}
    for row in rows:
        attempted=set();proved=set()
        for attempt in row.get('attempts',[]):
            v=attempt['verification'];c=v.get('observation_contract') or {};memory=_memory(c);policy=memory.get('policy')
            labels=set()
            if policy=='no_observable_access':labels.add('scalar_integer_ranges' if isinstance(c.get('inputs'),dict) else 'scalar')
            if policy=='readonly_single_byte_buffer':labels.add('readonly_bytes')
            if policy=='readonly_footprint':labels.add('borrowed_heap')
            if c.get('kind')=='composite_contract':labels.add('composite_'+c['family'])
            if policy=='one_live_record_with_flat_integer_fields':labels.update(['logical_record','final_memory'])
            if c.get('kind')=='logical_record_return':labels.add('record_return')
            if c.get('kind')=='logical_record_state':labels.update(['nested_logical_state','final_memory'])
            if c.get('kind')=='bounded_heap_graph':labels.update(['bounded_heap_graph', 'heap_graph_' + str(c.get('graph_kind','unknown')), 'final_memory'])
            if c.get('kind')=='bounded_c_string_slice':labels.update(['bounded_c_string_slice', 'final_memory'])
            if v.get('unbounded_induction',{}).get('verified'):labels.add('unbounded_loop_induction')
            if c.get('kind')=='plain_char_bits':labels.add('plain_char_bitpatterns')
            if c.get('kind')=='finite_value_interface':
                labels.add('finite_interface')
                if c['relation']['return'].get('wrapper'):labels.add('result_option_outcomes')
                for inp in c['inputs']:
                    if inp['kind'].startswith('enum'):labels.add('enum_domain')
                    if inp['kind']=='char_bits':labels.add('byte_unicode_relation')
                    if inp['kind']=='success_range':labels.add('explicit_success_precondition')
            if policy=='bounded_disjoint_regions':
                regions=memory['regions'];labels.add('final_memory')
                if len(regions)>1:labels.add('multiple_disjoint_regions')
                for r in regions:
                    labels.add('element_'+r['element']);labels.add('interface_'+r['rust_form'])
                    labels.add('mutable_region' if r['mutable'] else 'readonly_region')
            attempted.update(labels)
            if v.get('status')=='PROVED_SCOPED':proved.update(labels)
        for label in attempted:
            f=families.setdefault(label,{'functions_attempted':0,'functions_proved':0})
            f['functions_attempted']+=1;f['functions_proved']+=label in proved
    return families
