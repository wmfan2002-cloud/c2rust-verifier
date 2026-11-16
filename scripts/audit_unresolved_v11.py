#!/usr/bin/env python3
"""Audit retained function evidence; never infer compiler/solver failure from UNKNOWN."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from automatch.diagnostics import coverage
from automatch.state_records import c_pointer, proposals
from automatch.state_shapes import c_record

def audit(project,run):
    rows=json.loads((run/'results.json').read_text())
    cs={f['id']:f for f in json.loads((run/'inventory-c.json').read_text())}
    rs={f['id']:f for f in json.loads((run/'inventory-rust.json').read_text())}
    metrics=coverage(rows,[])
    entries=[]
    config=json.loads((run/'run-config.json').read_text())
    for row,metric in zip(rows,metrics['functions']):
        if row['status']=='PROVED_SCOPED_CANDIDATE':continue
        cf=cs[row['c_entry']]; shapes=[]; relations=[]
        for p in cf['params']:
            ty=c_pointer(p,cf)
            if not ty:continue
            try:
                shape=c_record(cf,run/'sources/c',ty,config.get('c_flags',[]))
                shapes.append({'parameter':p['name'],'type':ty,'supported_scalar_leaves':len(shape['fields'])})
            except (ValueError,TypeError,KeyError,OSError) as exc:
                shapes.append({'parameter':p['name'],'type':ty,'blocked':str(exc)})
        for candidate in row.get('candidates',[]):
            rf=rs[candidate['rust_id']];reasons=[]
            generated=proposals(cf,rf,run/'sources/c',run/'sources/rust',limit=2,c_flags=config.get('c_flags',[]),diagnostics=reasons)
            relations.append({'rust_entry':rf['id'],'name':rf['name'],'file':rf['file'],'line':rf['line'],
                              'logical_state_relations_generated_now':len(generated),'diagnostics':reasons})
        entries.append({'project':project,**metric,'source':{'file':cf['file'],'line':cf['line'],'end_line':cf['end_line'],'sha256':cf['source_sha256']},
                        'historical_evidence':str(run/'results.json'),'historical_rejected_relations':row.get('rejected_relations',[]),
                        'shape_reinspection':shapes,'candidate_reinspection':relations,
                        'matching_correctness':'UNESTABLISHED','reinspection_is_not_a_new_verification':True})
    return metrics,entries

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--run',action='append',required=True,help='project=run-directory')
    p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=False);all_entries=[];projects={};hashes={}
    for item in a.run:
        name,value=item.split('=',1);run=Path(value).resolve()
        metrics,entries=audit(name,run);projects[name]={k:v for k,v in metrics.items() if k!='functions'};all_entries+=entries
        for file in ['results.json','inventory-c.json','inventory-rust.json','run-config.json']:
            hashes[str(run/file)]=hashlib.sha256((run/file).read_bytes()).hexdigest()
    total=sum(p['functions_in_inventory'] for p in projects.values());proofs=sum(p['functions_with_scoped_candidate_proof'] for p in projects.values())
    result={'schema_version':1,'functions_in_inventory':total,'functions_with_scoped_candidate_proof':proofs,
            'unresolved_functions':len(all_entries),'unresolved_stage_counts':dict(Counter(e['resolution']['stage'] for e in all_entries)),
            'confirmed_incorrect_matches':None,'projects':projects,'evidence_sha256':hashes,'unresolved':all_entries}
    (a.out/'audit.json').write_text(json.dumps(result,indent=2)+'\n')
    with (a.out/'unresolved-functions.csv').open('w',newline='') as stream:
        writer=csv.writer(stream);writer.writerow(['project','function','source','line','stage','attempted','preflight_rejections','record_shape_blockers','recorded_causes'])
        for e in all_entries:writer.writerow([e['project'],e['name'],e['source']['file'],e['source']['line'],e['resolution']['stage'],e['attempted'],e['preflight_rejections'],'; '.join(s['blocked'] for s in e['shape_reinspection'] if 'blocked' in s),'; '.join(c.get('reason',c['category']) for c in e['resolution']['causes'])])
    lines=['# Unresolved-function audit','',f'{proofs}/{total} functions have a scoped candidate proof; {len(all_entries)} do not.','',
           'The denominator is extracted C functions, including unattempted functions. Source inventories are not certified complete. Candidate differences do not establish incorrect matching or translation defects.',
           '', '| Project | Function | Last recorded stage | Record-shape reinspection |','|---|---|---|---|']
    for e in all_entries:
        reasons='; '.join(s['blocked'] for s in e['shape_reinspection'] if 'blocked' in s) or 'See candidate diagnostics in audit.json'
        lines.append(f"| {e['project']} | `{e['name']}` | {e['resolution']['stage']} | {reasons.replace('|','/').replace(chr(10),' ')} |")
    lines+=['','Historical failures and fresh shape reinspection are kept separate. The latter explains bounded relation-generator limitations; it is not a rerun of the compiler/solver verification gates.',
            'Missing historical diagnostics remain explicitly unresolved. No compilation failure, solver timeout or incorrect match is inferred simply from a function lacking a proof.']
    (a.out/'REPORT.md').write_text('\n'.join(lines)+'\n');print(json.dumps({k:v for k,v in result.items() if k not in {'projects','evidence_sha256','unresolved'}},indent=2))
if __name__=='__main__':main()
