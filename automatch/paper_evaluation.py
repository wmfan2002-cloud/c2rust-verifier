"""Conservative CHORUS paper check-completeness gate, independent of repair.

The package's functional verdict accepts one clean runtime layer. The manuscript
requires all applicable layers. Never treat that verdict or process exit zero
as complete evaluation, formal equivalence, or improvement due to feedback.
"""
import argparse
import hashlib
import json
from pathlib import Path

SUBJECTS = {'aflplusplus','base64','bzip2','heatshrink','jq','libpng',
            'libtommath','libxml2','onetrueawk','xxhash','zlib','zstd'}
METAMORPHIC = {'base64','bzip2','heatshrink','zlib','zstd'}

def assess(report, subject):
    missing, failures = [], []
    if subject not in SUBJECTS: missing.append('unregistered subject applicability')
    if report.get('schema') != 'chorus.eval.v2': missing.append('unsupported evaluation schema')
    if report.get('subject') != subject: missing.append('subject identity mismatch')
    if 'partial' in report: missing.append('explicit partial evaluation')
    metrics = report.get('metrics', {})
    def metric(key):
        value = metrics.get(key, {})
        return value.get('value') if value.get('status') == 'measured' and isinstance(value.get('value'), dict) else None
    def nonnegative(n): return type(n) is int and n >= 0
    build = metric('m1_build_success')
    if build and build.get('ok') is False: failures.append('build failed')
    elif not build or build.get('ok') is not True: missing.append('build evidence unavailable')
    heldout = (metric('m4_test_pass') or {}).get('heldout')
    if not isinstance(heldout, dict) or not nonnegative(heldout.get('n')) or heldout['n'] == 0 or not nonnegative(heldout.get('pass')) or heldout['pass'] > heldout['n']:
        missing.append('valid nonempty held-out counts unavailable')
    elif heldout['pass'] != heldout['n']: failures.append('held-out failures')
    diff = (metric('m5_fuzz_divergence') or {}).get('erh_cli_diff')
    if not isinstance(diff, dict) or not nonnegative(diff.get('n_cases')) or diff['n_cases'] == 0 or not nonnegative(diff.get('n_divergences')) or diff['n_divergences'] > diff['n_cases']:
        missing.append('valid nonempty independent differential counts unavailable')
    else:
        if diff['n_divergences']: failures.append('independent differential differences')
        if not nonnegative(diff.get('n_referee_undecided')) or diff['n_referee_undecided']:
            missing.append('reference execution completeness unestablished')
        both = (diff.get('evidence') or {}).get('both_ran')
        if not nonnegative(both) or not both: missing.append('paired execution evidence unavailable')
    if subject in METAMORPHIC:
        meta = metric('m6_metamorphic_violations')
        if not meta or not nonnegative(meta.get('n_sampled')) or not meta['n_sampled'] or not nonnegative(meta.get('n_violations')):
            missing.append('applicable metamorphic evidence unavailable')
        elif meta['n_violations']: failures.append('metamorphic violations')
    # The shipped libtommath held-out suite grades MPI's mtest, not the library.
    # Require a future versioned library-specific evaluator before accepting it.
    if subject == 'libtommath': missing.append('shipped held-out driver does not establish libtommath library behavior')
    return {'schema':'verification.paper-checks.v1','subject':subject,
            'status':'FAIL_OBSERVED_CHECKS' if failures else 'UNKNOWN' if missing else 'PASS_OBSERVED_CHECKS',
            'missing_evidence':missing,'observed_failures':failures,
            'repository_equivalence':'UNKNOWN','translation_quality_improvement_established':False,
            'scope':'Completeness of recorded checks only; source provenance, independent evaluation and paired experimental design still require audit.'}

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--report',type=Path,required=True);p.add_argument('--subject',required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    raw=a.report.read_bytes();result=assess(json.loads(raw),a.subject)
    result['source_report_sha256']=hashlib.sha256(raw).hexdigest()
    a.out.write_text(json.dumps(result,indent=2)+'\n');print(result['status'])
    return 0 if result['status']=='PASS_OBSERVED_CHECKS' else 2

if __name__=='__main__':raise SystemExit(main())
