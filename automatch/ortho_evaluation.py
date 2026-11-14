"""Classify FairEval black-box observations for verifier reports."""
import csv
from pathlib import Path


def classify_blackbox(row):
    """FairEval can count a failed FFI link as a tested scenario."""
    try:
        tested = int(row['scenarios_tested'])
        passed = int(row['scenarios_passed'])
    except (KeyError, TypeError, ValueError):
        return 'UNKNOWN', 'scenario counts unavailable'
    if row.get('layer') not in {'L1', 'L2'} or tested == 0:
        return 'UNKNOWN', 'no applicable executed scenario'
    if not 0 <= passed <= tested:
        return 'UNKNOWN', 'inconsistent scenario counts'
    if any(row.get(key) != 'True' for key in ('c_built', 'rust_built')):
        return 'UNKNOWN', 'build prerequisite missing'
    try:
        rust_exit = int(row['rust_exitcode'])
        c_exit = int(row['c_exitcode'])
    except (KeyError, TypeError, ValueError):
        return 'UNKNOWN', 'execution evidence unavailable'
    if row.get('behavior_equivalent') == 'True' and passed == tested and rust_exit == c_exit:
        return 'TESTS_AGREE', 'reported agreement on executed scenarios only'
    if row.get('behavior_equivalent') == 'False' and passed < tested:
        # Only the final completed observation is stored. Earlier counted failures
        # may be links that failed before a test could execute.
        if row['layer'] == 'L2' and rust_exit != 0:
            return 'TEST_FAILURE', 'a linked C test returned failure; inspect cause'
        if row['layer'] == 'L1' and (rust_exit != c_exit or row.get('stdout_match') == 'False'):
            return 'TEST_DIFFERENCE', 'recorded CLI observation differs; inspect cause'
        return 'UNKNOWN', 'aggregate row does not locate an executed failing observation'
    return 'UNKNOWN', 'outcome and counts disagree or unavailable'


def read_blackbox(path):
    results = []
    with Path(path).open(encoding='utf-8-sig', newline='') as stream:
        for row in csv.DictReader(stream):
            status, reason = classify_blackbox(row)
            results.append({'project': row.get('project'), 'arm': row.get('tool'),
                            'layer': row.get('layer'), 'status': status, 'reason': reason,
                            'repository_equivalence': 'UNKNOWN'})
    return results
