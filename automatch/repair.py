"""Bounded, transactional repair of replayed candidate differences.

Only Rust function-body literals/operators are edited, in copies. A repair must
preserve the original relation/contract, prove the candidate, pass a frozen C
native oracle and complete original Cargo tests. Correspondence remains an
independent hypothesis: accepted candidate repair is not repository equivalence.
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


def patches(fn,text,witness,budget):
    from .extract import _mask_trivia
    lines=text.splitlines(keepends=True);start=sum(map(len,lines[:fn['line']-1]))+fn['column']-1
    end=sum(map(len,lines[:fn['end_line']-1]))+fn['end_column']-1
    opening=text.find('{',start,end)
    if opening<0 or text[end-1:end]!='}':raise ValueError('repair source span is stale')
    body=text[opening:end];masked=_mask_trivia(body);choices=[]
    # A differing logical return field localizes a literal initializer.
    for field in witness.get('returned_record_fields',[]):
        if field.get('equal') or type(field.get('c_value')) is not int:continue
        pattern=r'\b'+re.escape(field['rust_field'])+r'\s*:\s*(-?\d+)(?=\s*[,}])'
        for match in re.finditer(pattern,masked):choices.append((match.start(1),match.end(1),str(field['c_value']),'replayed_return_field'))
    # Float order duality differs on NaN. This is a hypothesis only, followed
    # by the unchanged full-domain proof and original test gates.
    atom=r'[A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*'
    comparison=re.compile(r'('+atom+r')\s*(>=|<=)\s*('+atom+r')\s*&&\s*('+atom+r')\s*(>=|<=)\s*('+atom+r')')
    for match in comparison.finditer(masked):
        a,op,b,c,op2,d=match.groups()
        replacement=f'!({a} {"<" if op==">=" else ">"} {b} || {c} {"<" if op2==">=" else ">"} {d})'
        choices.append((match.start(),match.end(),replacement,'nan_comparison_dual'))
    # Fixed small mutation grammar; no generated executable program is accepted.
    for match in re.finditer(r'(?<![\w.])-?\b\d+\b(?![\w.])',masked):
        for value in ['0','1','-1']:
            if value!=match[0]:choices.append((match.start(),match.end(),value,'integer_literal'))
    for match in re.finditer(r'(?<![<>=!&|])(?:==|!=|<=|>=|[+\-^])(?![=>\-])',masked):
        for value in {'+':['-'],'-':['+'],'==':['!='],'!=':['=='],'<=':['<'],'>=':['>'],'^':['|','&']}.get(match[0],[]):
            choices.append((match.start(),match.end(),value,'operator'))
    seen=set()
    for lo,hi,replacement,kind in choices:
        revised=text[:opening+lo]+replacement+text[opening+hi:]
        if revised in seen:continue
        seen.add(revised)
        yield revised,{'kind':kind,'start_offset':opening+lo,'end_offset':opening+hi,
                       'before':body[lo:hi],'after':replacement}
        if len(seen)>=budget:return


def repair(check,croot,rroot,out,*,max_patches=6,timeout=90,test_timeout=180,regression_checks=(),llm_config=None):
    from .verify import verify_pair,_execute,_tree_hashes
    from .extract import extract_rust
    from .heldout_worker import vectors
    if type(max_patches)!=int or not 1<=max_patches<=32 or timeout<=0 or test_timeout<=0:raise ValueError('invalid repair resource budget')
    check=Path(check).resolve();croot=Path(croot).resolve();rroot=Path(rroot).resolve();out=Path(out).resolve()
    if out.exists() and any(out.iterdir()):raise ValueError('repair requires a fresh output directory')
    if any(out==x or out.is_relative_to(x) for x in [croot,rroot]):raise ValueError('repair output must be outside inputs')
    out.mkdir(parents=True,exist_ok=True);initial={'c':_tree_hashes(croot),'rust':_tree_hashes(rroot)}
    result={'schema_version':1,'status':'UNRESOLVED','accepted':False,'patches':[],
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
        archived=json.loads((check/'source-sha256.json').read_text())
        if archived!=initial:raise ValueError('repair source trees differ from retained proof inputs')
        candidate=original['candidate'];cf,rf=candidate['c'],candidate['rust'];mapping=candidate['argument_mapping']
        if any(digest(root/fn['file'])!=fn['source_sha256'] for root,fn in [(croot,cf),(rroot,rf)]):raise ValueError('repair candidate inventory is stale')
        if not (rroot/'Cargo.toml').is_file():raise ValueError('complete Cargo regression gate required for automatic repair')
        spec=json.loads((check/'worker-input.json').read_text())
        if spec['function']['inputs'].count('ptr')!=len(spec.get('memory_allocations',[])):raise ValueError('repair native oracle does not support this pointer contract')
        fixed_contract=original['observation_contract'];testvectors=vectors(spec)
        (out/'heldout-inputs.json').write_text(json.dumps(testvectors))
        result['frozen_tests']={'vectors':len(testvectors),'input_sha256':digest(out/'heldout-inputs.json'),'seed':99281913,'frozen_before_patch_generation':True,'logical_function_input_cases':1 if not cf['params'] else None,'native_invocations_include_varied_output_buffer_initialization':fixed_contract.get('memory',{}).get('policy')=='adapter_output_only'}
        def native(library,label,folder):
            config={'spec':spec,'library':str(library),'vectors':testvectors,'out':str(folder/(label+'.json'))}
            path=folder/(label+'-config.json');path.write_text(json.dumps(config))
            run=_execute([sys.executable,str(Path(__file__).with_name('heldout_worker.py')),str(path)],timeout,folder/(label+'.log'))
            if run['returncode']!=0:raise ValueError('independent native test failed: '+label)
            return json.loads(Path(config['out']).read_text())
        expected=native(check/('c'+spec['extension']),'c-oracle',out)
        before=native(check/('rust'+spec['extension']),'rust-before',out)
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
        # A translated entry may delegate the fault to a helper. Search its
        # bounded source call neighborhood; no candidate helper is trusted.
        from .correspondence import RegionIndex,identity
        inventory=[f.to_dict() for f in extract_rust(rroot)];graph=RegionIndex(inventory)
        reachable=graph.region(rf,depth=4,max_members=16)
        result['repair_search']={'region':reachable,'scope':'source-call hypotheses; all accepted edits checked through the original entry'}
        targets=[f for f in inventory if identity(f) in reachable['members']]
        if not any(f['file']==rf['file'] and f['name']==rf['name'] for f in targets):targets.insert(0,rf)
        proposals=[]
        if llm_config is not None:
            from .semantic_agent import repair_proposals,diagnose
            from .llm import LLMError
            try:
                result['agent_diagnosis']=diagnose(original,llm_config)
                proposals=repair_proposals(cf,targets,rroot,original['counterexample'],fixed_contract,llm_config,max_patches)
            except (LLMError,ValueError) as exc:
                result['agent_skipped']={'reason':str(exc),'deterministic_fallback':True}
        for target in targets:
            text=(rroot/target['file']).read_text()
            for changed,description in patches(target,text,original['counterexample'],max_patches):
                proposals.append((target,text,changed,description))
        proposals.sort(key=lambda x:0 if x[3]['kind']=='deepseek_localized' else (1 if x[3]['kind']=='nan_comparison_dual' else 2))
        for i,(target,text,changed,description) in enumerate(proposals[:max_patches]):
            folder=out/f'patch-{i:03d}';root=folder/'rust';shutil.copytree(rroot,root,ignore=shutil.ignore_patterns('target','.git','__pycache__'))
            (root/target['file']).write_text(changed)
            (folder/'change.patch').write_text(''.join(difflib.unified_diff(text.splitlines(keepends=True),changed.splitlines(keepends=True),fromfile=target['file'],tofile=target['file'])))
            fresh=next((f.to_dict() for f in extract_rust(root) if f.file==rf['file'] and f.line==rf['line'] and f.name==rf['name']),None)
            if fresh is None:result['patches'].append({'edit':description,'status':'REJECTED','reason':'target source span changed ambiguously'});continue
            proof=verify_pair(cf,fresh,mapping,croot,root,folder/'verification',timeout_s=timeout,
                              c_flags=original.get('build_configuration',{}).get('c_flags',[])[len(cf.get('compile_flags',[])):],
                              crate_config={k:v for k,v in original.get('build_configuration',{}).get('cargo',{}).items() if k in ['manifest','package','profile','features','no_default_features']},
                              contract={k:fixed_contract[k] for k in ['schema_version','inputs','observations','memory','termination']} if isinstance(mapping,list) else None)
            row={'edit':{**description,'file':target['file'],'qualified_name':target.get('qualified_name')},'directory':folder.name,'proof_status':proof['status'],'status':'REJECTED','reason':proof.get('reason')}
            result['patches'].append(row)
            if proof['status']!='PROVED_SCOPED' or proof.get('observation_contract')!=fixed_contract:continue
            observed=native(folder/'verification'/('rust'+spec['extension']),'rust-after',folder)
            row['heldout']={'cases':len(expected),'passed':sum(a==b for a,b in zip(expected,observed))}
            row['regression']=cargo_tests(root,folder)
            row['previous_proofs']=[]
            # Recheck supplied prior proofs on the candidate tree; budget failures reject.
            inventory=extract_rust(root)
            for prior in regression_checks:
                old=json.loads((Path(prior)/'result.json').read_text());oc=old['candidate'];oldr=oc['rust']
                newr=next((f.to_dict() for f in inventory if f.file==oldr['file'] and f.line==oldr['line'] and f.name==oldr['name']),None)
                if old['status']!='PROVED_SCOPED' or newr is None:row['previous_proofs'].append({'status':'UNKNOWN','reason':'prior target missing'});continue
                checked=verify_pair(oc['c'],newr,oc['argument_mapping'],croot,root,folder/('prior-'+str(len(row['previous_proofs']))),timeout_s=timeout,
                    contract={k:old['observation_contract'][k] for k in ['schema_version','inputs','observations','memory','termination']} if isinstance(oc['argument_mapping'],list) else None)
                row['previous_proofs'].append({'status':checked['status'],'contract_unchanged':checked.get('observation_contract')==old.get('observation_contract')})
            prior_pass=all(x['status']=='PROVED_SCOPED' and x.get('contract_unchanged') for x in row['previous_proofs'])
            row['proof_source_integrity'] = json.loads((folder/'verification'/'source-sha256.json').read_text()) == {'c': _tree_hashes(croot), 'rust': _tree_hashes(root)}
            if row['proof_source_integrity'] and observed==expected and result['regression_before']['complete_pass'] and row['regression']['complete_pass'] and prior_pass:
                row.update(status='ACCEPTED_CANDIDATE_PATCH',reason=None)
                result.update(status='VALIDATED_CANDIDATE_REPAIR',accepted=True,repaired_rust_root=str(root),accepted_patch=str(folder/'change.patch'))
                break
            row['reason']='Independent test, complete original regression suite, or prior proof gate did not pass'
    except (OSError,ValueError,TypeError,KeyError) as exc:result['reason']=str(exc)
    return save()


def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ['check','c-root','rust-root','out']:p.add_argument('--'+name,type=Path,required=True)
    p.add_argument('--max-patches',type=int,default=6);p.add_argument('--timeout',type=int,default=90);p.add_argument('--test-timeout',type=int,default=180)
    a=p.parse_args();result=repair(a.check,a.c_root,a.rust_root,a.out,max_patches=a.max_patches,timeout=a.timeout,test_timeout=a.test_timeout)
    print(json.dumps({k:v for k,v in result.items() if k not in ['patches']},indent=2));return 0


if __name__=='__main__':raise SystemExit(main())
