"""Recompute main Rust-Ortho paper aggregates from the supplied per-project rows.

This reads recorded results. It never runs translated programs. Rates retain the
original project denominator and the explicit build-passing safety population.
"""
import argparse
import csv
import hashlib
import json
from pathlib import Path
from statistics import mean


def number(cell):
    return None if cell.strip().lower() in {'','null','n/a'} else float(cell)


def aggregate(rows):
    ids = [row['project'] for row in rows]
    if not ids or any(not project for project in ids) or len(set(ids)) != len(ids):
        raise ValueError('Expected one nonempty row per project')
    built = [row for row in rows if row['compile_pass'] == '1']
    oks = fails = tested = strict = 0
    for row in rows:
        passed, failed = (number(row[k]) for k in ('OKs','Fails'))
        if (passed,failed) in {(None,None),(-1,-1),(0,0)}:
            continue
        if any(v is None or not v.is_integer() or v < 0 for v in (passed, failed)):
            raise ValueError(f"Invalid Cargo counts for {row['project']}")
        tested += 1
        oks += int(passed)
        fails += int(failed)
        strict += failed == 0 and passed > 0

    def mean_metric(selected, column, clip_zero=False):
        values = [v for row in selected if (v := number(row[column])) is not None]
        if column == 'clippy_warnings':
            values = [v for v in values if v >= 0]
        if clip_zero:
            values = [max(0, v) for v in values]
        return mean(values) if values else None

    return {'projects':len(rows), 'build_pass_projects':len(built),'strict_pass_projects':strict,
            'projects_with_observed_cases':tested,'passed_cargo_cases':oks,'failed_cargo_cases':fails,
            'build_rate_pct':100*len(built)/len(rows),'strict_test_rate_pct':100*strict/len(rows),
            'case_pass_rate_pct':100*oks/(oks+fails) if oks+fails else None,
            'build_passing_mean_safe_api_pct':mean_metric(built,'safe_api_ratio_pct'),
            'build_passing_mean_safe_code_pct':mean_metric(built,'safe_code_ratio_pct'),
            'build_passing_mean_safe_code_clipped_pct':mean_metric(built,'safe_code_ratio_pct',clip_zero=True),
            'build_passing_projects_at_100_safe_code':sum(number(row['safe_code_ratio_pct'])==100 for row in built),
            'mean_available_clippy_warnings':mean_metric(rows,'clippy_warnings')}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--framework',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args();results=args.framework/'07_paper_tables/results'
    report={'scope':'Aggregation of supplied historical rows. No fresh program executions.','tables':[]}
    for dataset in ('cbench','vivobench'):
        for path in sorted((results/dataset).glob('*/per_project_summary.csv')):
            with path.open(encoding='utf-8-sig',newline='') as stream:
                row=aggregate(list(csv.DictReader(stream)))
            report['tables'].append(dict(row,dataset=dataset,tool=path.parent.name,
                source=str(path.relative_to(args.framework)),sha256=hashlib.sha256(path.read_bytes()).hexdigest()))
    if not report['tables']:parser.error('no per-project benchmark tables found')
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':main()
