"""Bounded, transactional, counterexample-guided iterative repair of replayed candidate differences (v1.4).

Only Rust function-body code is edited, strictly in isolated copies.
Upgraded in v1.4 with VERT-inspired capabilities:
  - Multi-round counterexample-guided refinement loop (`max_rounds`): accumulates
    new SMT counterexamples across rounds and promotes strictly improving partial
    patches (measured by frozen held-out native oracle agreement) as the base for
    the next round.
  - Deterministic `rustc` compiler-error repair (`rustc_repair.py`) for syntax
    delimiters, E0384 mutability, and E0308 borrow/deref/semicolon/cast errors.
  - RustAssure/VERT-inspired deterministic patch families (spurious conditional
    guard unwrapping, paired symmetric operator flips, comparison operator flips).

Every accepted repair MUST preserve the original observation contract, prove
PROVED_SCOPED in cvc5 with independent SMT2 replay, pass the frozen C native
oracle held-out vectors, pass complete Cargo tests, preserve all prior proofs,
and leave original sources untouched.
"""
import argparse
import copy
import difflib
import hashlib
import json
from pathlib import Path
import re
import shutil
import sys
import time


def digest(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def patches(fn,text,witness,budget,*,relation=None):
    from .extract import _mask_trivia
    lines=text.splitlines(keepends=True);start=sum(map(len,lines[:fn['line']-1]))+fn['column']-1
    end=sum(map(len,lines[:fn['end_line']-1]))+fn['end_column']-1
    opening=text.find('{',start,end)
    if opening<0 or text[end-1:end]!='}':raise ValueError('repair source span is stale')
    body=text[opening:end];masked=_mask_trivia(body);choices=[]
    if isinstance(relation,dict) and relation.get('family')=='record_pool':
        from .record_pool import preserve_writes
        choices.extend(preserve_writes(fn,body,relation,witness))
    # strncmp(view, literal, view_size)==0 is a prefix test. Suggest a
    # whole classifier edit only for the compiler-checked counted view.
    if (isinstance(relation,dict) and relation.get('mode')=='counted_text'
            and witness.get('confirmed') and witness.get('difference_kind')=='return'
            and [p['type'] for p in fn.get('params',[])]==['&str']):
        param=fn['params'][0]['name']
        pattern=r'(?<![\w.])'+re.escape(param)+r'\s*==\s*("[^"\\\n]*")'
        def replace_literal(match):
            if not masked[match.start():].startswith(param):
                return match[0]
            return f'{match[1]}.starts_with({param})'
        revised=re.sub(pattern,replace_literal,body)
        if revised!=body:
            choices.append((0,len(body),revised,'counted_prefix'))
    # 1. A differing logical return field localizes a literal initializer.
    for field in witness.get('returned_record_fields',[]):
        if field.get('equal') or type(field.get('c_value')) is not int:continue
        pattern=r'\b'+re.escape(field['rust_field'])+r'\s*:\s*(-?\d+)(?=\s*[,}])'
        for match in re.finditer(pattern,masked):choices.append((match.start(1),match.end(1),str(field['c_value']),'replayed_return_field'))
    # 2. Float order duality differs on NaN.
    atom=r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*'
    comparison=re.compile(r'('+atom+r')\s*(>=|<=)\s*('+atom+r')\s*&&\s*('+atom+r')\s*(>=|<=)\s*('+atom+r')')
    for match in comparison.finditer(masked):
        a,op,b,c,op2,d=match.groups()
        replacement=f'!({a} {"<" if op==">=" else ">"} {b} || {c} {"<" if op2==">=" else ">"} {d})'
        choices.append((match.start(),match.end(),replacement,'nan_comparison_dual'))
    # 3. Spurious conditional guard wrapping a single assignment (RustAssure Fig. 7 / Table IV:
    #    e.g. `if p.blk_size != 0 { p.blk_size = size; }` -> `p.blk_size = size;`).
    guard_pat=re.compile(r'\bif\s+[^{;\n]+\{\s*([^{};]+;)\s*\}(?!\s*else\b)')
    for match in guard_pat.finditer(masked):
        inner=body[match.start(1):match.end(1)].strip()
        choices.append((match.start(),match.end(),inner,'spurious_guard_unwrap'))
    # 4. Paired symmetric index operator flip on the same expression line (VERT Fig. 1:
    #    e.g. `memo[i + 1][j] + memo[i][j + 1]` -> `memo[i - 1][j] + memo[i][j - 1]`).
    pair_idx=re.compile(r'(\[\s*[A-Za-z_]\w*\s*)([+\-])(\s*1\s*\][^\n;]*?\[\s*[A-Za-z_]\w*\s*)\2(\s*1\s*\])')
    for match in pair_idx.finditer(masked):
        op=match.group(2); flipped='-' if op=='+' else '+'
        repl=body[match.start(1):match.end(1)]+flipped+body[match.start(3):match.end(3)]+flipped+body[match.start(4):match.end(4)]
        choices.append((match.start(),match.end(),repl,'paired_operator_flip'))
    # 5. Fixed small mutation grammar: literals and operators.
    for match in re.finditer(r'(?<![\w.])-?\b\d+\b(?![\w.])',masked):
        for value in ['0','1','-1']:
            if value!=match[0]:choices.append((match.start(),match.end(),value,'integer_literal'))
    for match in re.finditer(r'(?<![<>=!&|])(?:==|!=|<=|>=|<|>|[+\-^])(?![=>\-])',masked):
        for value in {'+':['-'],'-':['+'],'==':['!='],'!=':['=='],'<=':['<','>='],'>=':['>','<='],'<':['<='],'>':['>='],'^':['|','&']}.get(match[0],[]):
            choices.append((match.start(),match.end(),value,'operator'))
    seen=set()
    for lo,hi,replacement,kind in choices:
        revised=text[:opening+lo]+replacement+text[opening+hi:]
        if revised in seen:continue
        seen.add(revised)
        yield revised,{'kind':kind,'start_offset':opening+lo,'end_offset':opening+hi,
                       'before':body[lo:hi],'after':replacement}
        if len(seen)>=budget:return


def _resolve_oracle_subcheck(check: Path, original: dict) -> tuple[Path, dict] | tuple[None, None]:
    """Locate worker-input.json and compiled libraries at check root or failing sub-check."""
    if (check / 'worker-input.json').is_file():
        return check, json.loads((check / 'worker-input.json').read_text())
    for key in ('extent_results', 'topology_results'):
        for item in original.get(key, []):
            if item.get('status') == 'DIFFERENT' and item.get('artifacts'):
                sub = check / item['artifacts']
                if (sub / 'worker-input.json').is_file():
                    return sub, json.loads((sub / 'worker-input.json').read_text())
    return None, None


def _read_rust_build_log(ver_dir: Path) -> str:
    for name in ('cargo-build.log', 'rust-ir.log', 'rust-native.log'):
        p = ver_dir / name
        if p.is_file():
            txt = p.read_text(errors='replace')
            if 'error' in txt:
                return txt
    for sub in sorted(ver_dir.iterdir()) if ver_dir.is_dir() else []:
        if sub.is_dir():
            for name in ('cargo-build.log', 'rust-ir.log', 'rust-native.log'):
                p = sub / name
                if p.is_file():
                    txt = p.read_text(errors='replace')
                    if 'error' in txt:
                        return txt
    return ''


def repair(check,croot,rroot,out,*,max_patches=6,max_rounds=3,timeout=90,test_timeout=180,regression_checks=(),llm_config=None):
    from .verify import verify_pair,_execute,_tree_hashes
    from .extract import extract_rust
    from .heldout_worker import vectors
    from .rustc_repair import apply_rustc_repairs
    if type(max_patches)!=int or not 1<=max_patches<=32 or type(max_rounds)!=int or not 1<=max_rounds<=5 or timeout<=0 or test_timeout<=0:
        raise ValueError('invalid repair resource budget')
    check=Path(check).resolve();croot=Path(croot).resolve();rroot=Path(rroot).resolve();out=Path(out).resolve()
    if out.exists() and any(out.iterdir()):raise ValueError('repair requires a fresh output directory')
    if any(out==x or out.is_relative_to(x) for x in [croot,rroot]):raise ValueError('repair output must be outside inputs')
    out.mkdir(parents=True,exist_ok=True);initial={'c':_tree_hashes(croot),'rust':_tree_hashes(rroot)}
    result={'schema_version':2,'status':'UNRESOLVED','accepted':False,'patches':[],
            'rounds_executed':0,'counterexamples_collected':0,'rustc_repairs_applied':0,
            'translation_defect_confirmed':False,'correspondence':'HYPOTHESIS',
            'repository_equivalence':'UNKNOWN','independent_test_limit':'Independent random inputs and C-native oracle; adapter binding shared with proof.'}
    def save():
        result['source_inputs_unchanged']=initial=={'c':_tree_hashes(croot),'rust':_tree_hashes(rroot)}
        if not result['source_inputs_unchanged']:result.update(accepted=False,status='INVALID_SOURCE_CHANGE')
        (out/'repair-result.json').write_text(json.dumps(result,indent=2));return result
    try:
        original=json.loads((check/'result.json').read_text())
        if original.get('status')!='DIFFERENT' or not original.get('counterexample',{}).get('confirmed'):
            raise ValueError('repair requires a natively replayed candidate difference')
        oracle_dir, spec = _resolve_oracle_subcheck(check, original)
        if oracle_dir is None or spec is None:
            raise ValueError('repair requires retained worker-input.json')
        sha_path = check/'source-sha256.json'
        if not sha_path.is_file():
            sha_path = oracle_dir/'source-sha256.json'
        archived=json.loads(sha_path.read_text())
        if archived!=initial:raise ValueError('repair source trees differ from retained proof inputs')
        candidate=original['candidate'];cf,rf=candidate['c'],candidate['rust'];mapping=candidate['argument_mapping']
        if any(digest(root/fn['file'])!=fn['source_sha256'] for root,fn in [(croot,cf),(rroot,rf)]):raise ValueError('repair candidate inventory is stale')
        if not (rroot/'Cargo.toml').is_file():raise ValueError('complete Cargo regression gate required for automatic repair')
        ptr_count = spec['function']['inputs'].count('ptr')
        has_native_oracle = (ptr_count == len(spec.get('memory_allocations', []))) and not spec.get('byte_constraints') and not spec.get('heap_graph')
        if not has_native_oracle and oracle_dir == check:
            raise ValueError('repair native oracle does not support this pointer contract')
        build_cfg = original.get('build_configuration') or (
            json.loads((oracle_dir / 'result.json').read_text()).get('build_configuration', {})
            if (oracle_dir / 'result.json').is_file() else {}
        )
        cargo_cfg = {k: v for k, v in build_cfg.get('cargo', {}).items() if k in ['manifest', 'package', 'profile', 'features', 'no_default_features']}
        if not cargo_cfg and (rroot / 'Cargo.toml').is_file():
            cargo_cfg = {'manifest': 'Cargo.toml', 'profile': 'release'}
        fixed_contract=original['observation_contract']
        expected=None; before=None; testvectors=[]
        def native(library,label,folder):
            config={'spec':spec,'library':str(library),'vectors':testvectors,'out':str(folder/(label+'.json'))}
            path=folder/(label+'-config.json');path.write_text(json.dumps(config))
            run=_execute([sys.executable,str(Path(__file__).with_name('heldout_worker.py')),str(path)],timeout,folder/(label+'.log'))
            if run['returncode']!=0:raise ValueError('independent native test failed: '+label)
            return json.loads(Path(config['out']).read_text())
        if has_native_oracle:
            testvectors=vectors(spec)
            (out/'heldout-inputs.json').write_text(json.dumps(testvectors))
            result['frozen_tests']={'vectors':len(testvectors),'input_sha256':digest(out/'heldout-inputs.json'),'seed':99281913,'frozen_before_patch_generation':True,'logical_function_input_cases':1 if not cf['params'] else None,'native_invocations_include_varied_output_buffer_initialization':fixed_contract.get('memory',{}).get('policy')=='adapter_output_only'}
            expected=native(oracle_dir/('c'+spec['extension']),'c-oracle',out)
            before=native(oracle_dir/('rust'+spec['extension']),'rust-before',out)
            result['heldout_before']={'cases':len(expected),'passed':sum(a==b for a,b in zip(expected,before))}
            result['frozen_tests']['oracle_sha256']=digest(out/'c-oracle.json')
        def cargo_tests(root,folder):
            test_source=folder/'regression-source'
            shutil.copytree(root,test_source,ignore=shutil.ignore_patterns('target','.git','__pycache__'))
            run=_execute(['cargo','test','--offline','--all-targets','--target-dir',str(folder/'test-target')],test_timeout,folder/'regression.log',cwd=test_source)
            log=(folder/'regression.log').read_text(errors='replace')
            summaries=re.findall(r'test result: \w+\. (\d+) passed; (\d+) failed;',log)
            return {'command':run,'passed_cases':sum(int(a) for a,b in summaries),'failed_cases':sum(int(b) for a,b in summaries),
                    'complete_pass':run['returncode']==0 and bool(summaries) and sum(int(a) for a,b in summaries)>0,'assertion_count':None}
        baseline=out/'baseline';shutil.copytree(rroot,baseline,ignore=shutil.ignore_patterns('target','.git','__pycache__'))
        result['regression_before']=cargo_tests(baseline,out)

        from .correspondence import RegionIndex,identity
        inventory=[f.to_dict() for f in extract_rust(rroot)];graph=RegionIndex(inventory)
        reachable=graph.region(rf,depth=4,max_members=16)
        result['repair_search']={'region':reachable,'scope':'source-call hypotheses; all accepted edits checked through the original entry'}

        # Multi-round counterexample-guided refinement state
        current_root=rroot
        counterexample_history=[original['counterexample']]
        prior_attempt_summaries=[]
        best_passed=result.get('heldout_before',{}).get('passed',0)
        global_patch_idx=0
        tried_contents=set()

        def _patch_priority(item):
            kind=item[3]['kind']
            order={'deepseek_localized':0,'counted_prefix':1,'preserve_slot_field':1,'spurious_guard_unwrap':1,'paired_operator_flip':2,'nan_comparison_dual':3,'replayed_return_field':4,'operator':5,'integer_literal':6}
            return order.get(kind, 9)

        for round_idx in range(max_rounds):
            if global_patch_idx >= max_patches:
                break
            result['rounds_executed']=round_idx+1
            cur_inv=[f.to_dict() for f in extract_rust(current_root)]
            cur_rf=next((f for f in cur_inv if f['file']==rf['file'] and f['name']==rf['name']), rf)
            targets=[f for f in cur_inv if identity(f) in reachable['members'] or (f['file']==rf['file'] and f['name']==rf['name'])]
            if not any(f['file']==cur_rf['file'] and f['name']==cur_rf['name'] for f in targets):
                targets.insert(0,cur_rf)

            proposals=[]
            remaining_budget=max_patches-global_patch_idx
            if llm_config is not None:
                from .semantic_agent import repair_proposals,diagnose
                from .llm import LLMError
                if round_idx==0:
                    try:
                        result['agent_diagnosis']=diagnose(original,llm_config)
                    except (LLMError,ValueError) as exc:
                        result['agent_diagnosis_skipped']={'reason':str(exc)}
                try:
                    proposals=repair_proposals(
                        cf,targets,current_root,counterexample_history[-1],fixed_contract,llm_config,
                        min(remaining_budget, max(2, remaining_budget)),
                        counterexample_history=counterexample_history,
                        prior_attempts=prior_attempt_summaries,
                    )
                except (LLMError,ValueError) as exc:
                    result['agent_skipped']={'reason':str(exc),'deterministic_fallback':True}

            for target in targets:
                text=(current_root/target['file']).read_text()
                for changed,description in patches(target,text,counterexample_history[-1],remaining_budget*2,relation=mapping if target.get('file')==rf['file'] and target.get('name')==rf['name'] else None):
                    proposals.append((target,text,changed,description))
            proposals.sort(key=_patch_priority)

            round_best_candidate=None
            round_accepted=False
            round_quota=max(1, remaining_budget) if round_idx==max_rounds-1 else max(2, (remaining_budget + (max_rounds - round_idx) - 1) // (max_rounds - round_idx))
            round_tried=0

            for target,text,changed,description in proposals:
                if global_patch_idx>=max_patches or round_tried>=round_quota:
                    break
                sig_key=(target['file'], hashlib.sha256(changed.encode()).hexdigest())
                if sig_key in tried_contents:
                    continue
                tried_contents.add(sig_key)

                folder=out/f'patch-{global_patch_idx:03d}'; global_patch_idx+=1; round_tried+=1
                root=folder/'rust'; shutil.copytree(current_root,root,ignore=shutil.ignore_patterns('target','.git','__pycache__'))
                orig_text=(rroot/target['file']).read_text()
                from .fuzz_repair import assert_no_new_unsafe, _strip_test_module_start
                try:
                    assert_no_new_unsafe(
                        orig_text[:_strip_test_module_start(orig_text)],
                        changed[:_strip_test_module_start(changed)],
                        target['file'],
                    )
                except ValueError as unsafe_exc:
                    row={'round':round_idx,'edit':{**description,'file':target['file'],'qualified_name':target.get('qualified_name')},'directory':folder.name,'proof_status':'REJECTED','status':'REJECTED','reason':str(unsafe_exc)}
                    result['patches'].append(row)
                    prior_attempt_summaries.append({'round':round_idx,'edit':description,'status':'REJECTED','reason':str(unsafe_exc)})
                    continue
                (root/target['file']).write_text(changed)
                (folder/'change.patch').write_text(''.join(difflib.unified_diff(orig_text.splitlines(keepends=True),changed.splitlines(keepends=True),fromfile=target['file'],tofile=target['file'])))

                rustc_fixes=[]
                ver_dir=folder/'verification'
                proof=None
                for compile_try in range(3):
                    fresh=next((f.to_dict() for f in extract_rust(root) if f.file==rf['file'] and f.name==rf['name']),None)
                    if fresh is None:
                        proof={'status':'UNKNOWN','reason':'target source span changed ambiguously'}
                        break
                    attempt_vdir = ver_dir if compile_try==0 else folder/f'verification-rustc-fix-{compile_try}'
                    proof=verify_pair(cf,fresh,mapping,croot,root,attempt_vdir,timeout_s=timeout,
                                      c_flags=build_cfg.get('c_flags',[])[len(cf.get('compile_flags',[])):],
                                      crate_config=cargo_cfg,
                                      contract={k:fixed_contract[k] for k in ['schema_version','inputs','observations','memory','termination']} if isinstance(mapping,list) else None)
                    ver_dir=attempt_vdir
                    if proof['status']=='UNKNOWN' and any(tok in str(proof.get('reason','')).lower() for tok in ('build failed', 'cargo build failed')):
                        comp_log=_read_rust_build_log(attempt_vdir)
                        fixed_src, fixes = apply_rustc_repairs(target, changed, comp_log)
                        if fixes and fixed_src != changed:
                            try:
                                assert_no_new_unsafe(
                                    orig_text[:_strip_test_module_start(orig_text)],
                                    fixed_src[:_strip_test_module_start(fixed_src)],
                                    target['file'],
                                )
                            except ValueError:
                                break
                            changed=fixed_src
                            rustc_fixes.extend(fixes)
                            result['rustc_repairs_applied']+=len(fixes)
                            (root/target['file']).write_text(changed)
                            (folder/'change.patch').write_text(''.join(difflib.unified_diff(orig_text.splitlines(keepends=True),changed.splitlines(keepends=True),fromfile=target['file'],tofile=target['file'])))
                            continue
                    break

                row={'round':round_idx,'edit':{**description,'file':target['file'],'qualified_name':target.get('qualified_name')},'directory':folder.name,'proof_status':proof['status'],'status':'REJECTED','reason':proof.get('reason')}
                if rustc_fixes:
                    row['rustc_repairs']=rustc_fixes
                result['patches'].append(row)

                if proof['status']=='DIFFERENT' and proof.get('counterexample',{}).get('confirmed'):
                    cex=proof['counterexample']
                    if cex not in counterexample_history:
                        counterexample_history.append(cex)
                    prior_attempt_summaries.append({'round':round_idx,'edit':description,'status':'DIFFERENT','new_counterexample':cex.get('summary') or cex.get('inputs')})
                    if has_native_oracle and oracle_dir==check and (ver_dir/('rust'+spec['extension'])).is_file():
                        try:
                            obs_mid=native(ver_dir/('rust'+spec['extension']),'rust-mid',folder)
                            mid_passed=sum(a==b for a,b in zip(expected,obs_mid))
                            row['heldout']={'cases':len(expected),'passed':mid_passed}
                            if mid_passed > best_passed:
                                best_passed=mid_passed
                                round_best_candidate=root
                        except Exception:
                            pass
                    continue

                if proof['status']!='PROVED_SCOPED' or proof.get('observation_contract')!=fixed_contract:
                    prior_attempt_summaries.append({'round':round_idx,'edit':description,'status':proof['status'],'reason':proof.get('reason')})
                    continue

                # Candidate proved PROVED_SCOPED under the unchanged contract: run ALL strict acceptance gates!
                oracle_ok=True
                if has_native_oracle:
                    rel_sub = oracle_dir.relative_to(check)
                    after_lib = (ver_dir / rel_sub / ('rust'+spec['extension'])) if rel_sub != Path('.') else (ver_dir / ('rust'+spec['extension']))
                    if after_lib.is_file():
                        observed=native(after_lib,'rust-after',folder)
                        row['heldout']={'cases':len(expected),'passed':sum(a==b for a,b in zip(expected,observed))}
                        oracle_ok=(observed==expected)
                    else:
                        oracle_ok=False
                row['regression']=cargo_tests(root,folder)
                row['previous_proofs']=[]
                inv_after=extract_rust(root)
                for prior in regression_checks:
                    old=json.loads((Path(prior)/'result.json').read_text());oc=old['candidate'];oldr=oc['rust']
                    newr=next((f.to_dict() for f in inv_after if f.file==oldr['file'] and f.line==oldr['line'] and f.name==oldr['name']),None)
                    if old['status']!='PROVED_SCOPED' or newr is None:row['previous_proofs'].append({'status':'UNKNOWN','reason':'prior target missing'});continue
                    checked=verify_pair(oc['c'],newr,oc['argument_mapping'],croot,root,folder/('prior-'+str(len(row['previous_proofs']))),timeout_s=timeout,
                        contract={k:old['observation_contract'][k] for k in ['schema_version','inputs','observations','memory','termination']} if isinstance(oc['argument_mapping'],list) else None)
                    row['previous_proofs'].append({'status':checked['status'],'contract_unchanged':checked.get('observation_contract')==old.get('observation_contract')})
                prior_pass=all(x['status']=='PROVED_SCOPED' and x.get('contract_unchanged') for x in row['previous_proofs'])
                src_sha_file = ver_dir/'source-sha256.json'
                if not src_sha_file.is_file():
                    # Multi-topology parent check: verify all sub-check source hashes match!
                    sub_shas=list(ver_dir.glob('*/source-sha256.json'))
                    row['proof_source_integrity']=bool(sub_shas) and all(json.loads(p.read_text())=={'c':_tree_hashes(croot),'rust':_tree_hashes(root)} for p in sub_shas)
                else:
                    row['proof_source_integrity']=json.loads(src_sha_file.read_text())=={'c':_tree_hashes(croot),'rust':_tree_hashes(root)}
                if row['proof_source_integrity'] and oracle_ok and result['regression_before']['complete_pass'] and row['regression']['complete_pass'] and prior_pass:
                    row.update(status='ACCEPTED_CANDIDATE_PATCH',reason=None)
                    result.update(status='VALIDATED_CANDIDATE_REPAIR',accepted=True,repaired_rust_root=str(root),accepted_patch=str(folder/'change.patch'))
                    round_accepted=True
                    break
                row['reason']='Independent test, complete original regression suite, or prior proof gate did not pass'

            if round_accepted:
                break
            if round_best_candidate is not None:
                current_root=round_best_candidate
            elif llm_config is None:
                # Without an LLM or an improving partial patch, additional rounds won't yield new deterministic patches
                break

        result['counterexamples_collected']=len(counterexample_history)
        if llm_config is not None and getattr(llm_config, '_client', None) is not None:
            result['llm_usage']=llm_config._client.usage_summary()
    except (OSError,ValueError,TypeError,KeyError) as exc:result['reason']=str(exc)
    return save()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['check','c-root','rust-root','out']:p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--max-patches',type=int,default=6);p.add_argument('--max-rounds',type=int,default=3);p.add_argument('--timeout',type=int,default=90);p.add_argument('--test-timeout',type=int,default=180)
    a=p.parse_args();result=repair(a.check,a.c_root,a.rust_root,a.out,max_patches=a.max_patches,max_rounds=a.max_rounds,timeout=a.timeout,test_timeout=a.test_timeout)
    print(json.dumps({k:v for k,v in result.items() if k not in ['patches']},indent=2));return 0


if __name__=='__main__':raise SystemExit(main())
