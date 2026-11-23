"""End-to-end positive control. The seeded defect is synthetic, not a corpus repair."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args(); root=Path(__file__).resolve().parents[1]
    cmd=[sys.executable,'-m','automatch.pipeline','--project','synthetic-repair-control',
         '--c-root',str(root/'examples/v09_repair/c'),'--rust-root',str(root/'examples/v09_repair/rust'),
         '--out',str(a.out.resolve()),'--repair','--repair-max-patches','3',
         '--timeout','60','--max-functions','5','--max-checks','20','--k','2','--rounds','1','--permutations','1']
    subprocess.run(cmd,cwd=root,check=True)
    summary=json.loads((a.out/'repair-summary.json').read_text())
    assert summary['accepted_candidate_repairs']==1, summary
    repaired=summary['results'][0]
    assert repaired['source_inputs_unchanged']
    assert repaired['repository_recheck']['prior_proofs_preserved']
    accepted=next(x for x in repaired['patches'] if x['status']=='ACCEPTED_CANDIDATE_PATCH')
    assert accepted['proof_source_integrity'] and accepted['proof_status']=='PROVED_SCOPED'
    assert accepted['heldout']['passed']==accepted['heldout']['cases']
    assert accepted['regression']['complete_pass']
    assert summary['confirmed_translation_defects']==0
    print('SYNTHETIC_REPAIR_CONTROL_PASSED (not a real repository defect)')

if __name__=='__main__':main()
