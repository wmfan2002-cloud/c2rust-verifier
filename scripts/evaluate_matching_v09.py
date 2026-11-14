#!/usr/bin/env python3
"""Score independent retrieval against frozen, source-bound reference labels.

Reference labels are evaluation-only and never passed to the matcher. Unknown
labels are excluded and counted, not treated as negative correspondence facts.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from automatch.correspondence import CandidateIndex,RegionIndex,identity,rank


def evaluate(root,labels,k=3):
    rows=[];counts=Counter();projects={}
    for ref in labels['labels']:
        name=ref['project']
        if name not in projects:
            c=json.loads((root/name/'inventory-c.json').read_text());r=json.loads((root/name/'inventory-rust.json').read_text())
            projects[name]=(c,r,CandidateIndex(r,256,source_inventory=c),RegionIndex(c),RegionIndex(r))
        c,r,index,ci,ri=projects[name];cf=next((f for f in c if identity(f)==ref['c_entry']),None)
        rm={identity(f):f for f in r}
        if not cf or cf['source_sha256']!=ref['c_source_sha256'] or any(x not in rm or rm[x]['source_sha256']!=ref['rust_source_sha256'][x] for x in ref['rust_entries']):raise ValueError('stale reference labels')
        pool,work=index.retrieve(cf);ranked=rank(cf,pool,k,c_index=ci,rust_index=ri)
        expected=set(ref['rust_entries']);predicted=ranked[0]['rust_id'] if ranked else None
        if ref.get('label_status')!='source_reviewed_provisional':counts['excluded_labels']+=1;continue
        correct=predicted in expected;hit=any(x['rust_id'] in expected for x in ranked)
        counts['labeled_positive_functions']+=bool(expected);counts['proposals']+=predicted is not None
        counts['top1_correct']+=correct;counts['top1_incorrect']+=predicted is not None and not correct
        counts['topk_correct']+=hit
        rows.append({'project':name,'c_entry':ref['c_entry'],'c_name':cf['name'],'expected':sorted(expected),'ranked':ranked,'top1_correct':correct,'topk_recalled':hit,'retrieval':work})
    n=counts['labeled_positive_functions'];p=counts['proposals']
    return {'schema_version':1,'reference_scope':labels['scope'],'counts':dict(counts),'precision_top1':counts['top1_correct']/p if p else None,
        'recall_top1':counts['top1_correct']/n if n else None,'recall_at_k':counts['topk_correct']/n if n else None,'k':k,'rows':rows,
        'scope':'Provisional development subset, not an independently adjudicated held-out benchmark; unlabelled repository functions are not scored.'}


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--runs',type=Path,required=True);p.add_argument('--labels',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
    a=p.parse_args();result=evaluate(a.runs,json.loads(a.labels.read_text()));a.out.write_text(json.dumps(result,indent=2));print(json.dumps({k:v for k,v in result.items() if k!='rows'},indent=2))

if __name__=='__main__':main()
