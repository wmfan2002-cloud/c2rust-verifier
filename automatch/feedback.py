"""Machine-readable feedback for any transpiler, with source-bound hypotheses."""
import hashlib
import json


def build(rows,project):
    items=[]
    for row in rows:
        for attempt in row.get('attempts',[]):
            outcome=attempt['verification'];candidate=outcome.get('candidate',{})
            contract=outcome.get('observation_contract')
            source={}
            for language in ['c','rust']:
                fn=candidate.get(language,{})
                source[language]={k:fn.get(k) for k in ['file','name','qualified_name','line','column','end_line','end_column','source_sha256']}
            status=outcome.get('status','UNKNOWN')
            items.append({'c_entry':row['c_entry'],'rust_entry':attempt['rust_entry'],
                'status':status,'diagnosis':attempt.get('diagnosis',outcome.get('diagnosis')),
                'source':source,'argument_relation':attempt.get('argument_mapping'),
                'contract':contract,'counterexample':outcome.get('counterexample'),
                'artifact_directory':attempt['artifact_directory'],
                'action':'investigate_candidate_difference' if status=='DIFFERENT' else 'retain_scoped_proof' if status=='PROVED_SCOPED' else 'resolve_diagnosed_obligation',
                'translation_defect_confirmed':False,'correspondence':'HYPOTHESIS'})
    return {'schema_version':1,'project':project,'items':items,'repository_equivalence':'UNKNOWN',
            'policy':'Only a replayed candidate difference may enter repair; builds, unsupported features and solver limits are not translation defects.'}


async def verification_cycle(translate,verify,propose_fix,*,max_rounds=3):
    """Callbacks return artifacts; the verifier never asks a transpiler for mappings.

    translate(round, feedback) -> translation artifact; verify(artifact, round)
    -> structured feedback; propose_fix(artifact, feedback) -> artifact or None.
    Repairs must have independent acceptance gates; a callback result alone is
    never accepted. The complete artifact is verified again on the next round.
    """
    if type(max_rounds)!=int or not 1<=max_rounds<=20:raise ValueError('invalid feedback round budget')
    history=[];feedback=None;artifact=None
    for round_no in range(max_rounds):
        if artifact is None:artifact=await translate(round_no,feedback)
        feedback=await verify(artifact,round_no)
        if not isinstance(feedback,dict) or feedback.get('schema_version')!=1:raise ValueError('invalid structured verification feedback')
        history.append({'round':round_no,'feedback':feedback})
        differences=[x for x in feedback.get('items',[]) if x.get('status')=='DIFFERENT' and x.get('counterexample',{}).get('confirmed')]
        if not differences or round_no+1==max_rounds:break
        artifact=await propose_fix(artifact,{**feedback,'items':differences})
        if artifact is None:break
    return {'rounds':history,'repository_equivalence':'UNKNOWN','last_artifact':artifact}
