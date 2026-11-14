#!/usr/bin/env python3
"""Compare two standalone verifiers on identical frozen C/Rust sample inputs.

Standard library only; Python 3.11+. No function pairs, model calls or test
coverage are supplied. Native builds execute in the verifier's copied trees.
Example: python3 scripts/compare_verifier_coverage.py --baseline old.py \
  --candidate new.py --dataset-root /path/to/Downloads --out fresh-comparison
"""
from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import time

PROJECTS = ('bzip2', 'onetrueawk', 'xxhash', 'chtrie', 'csyncmers', 'kd3',
            'lib2bit', 'libvcd', 'quadtree', 'rect_pack_h', 'rubiksolver')
COLLECTIONS = ('chorus-c2rust-samples', 'rust-ortho_samples')


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def write_json(path, value):
    path = Path(path)
    temporary = path.with_name(path.name + '.tmp')
    temporary.write_text(json.dumps(value, indent=2, allow_nan=False) + '\n', encoding='utf-8')
    temporary.replace(path)


def manifest(root):
    """Hash every input file, not just C/Rust suffixes or build manifests."""
    root = Path(root)
    result = {}
    for directory, subdirs, files in os.walk(root, followlinks=False):
        subdirs[:] = sorted(x for x in subdirs if x not in {'target', '.git', '.DS_Store'})
        for name in subdirs:
            if (Path(directory) / name).is_symlink():
                raise ValueError('Symbolic directory inputs require an explicit immutable snapshot')
        for name in sorted(files):
            if name in {'target', '.git', '.DS_Store'}:
                continue
            path = Path(directory) / name
            relative = path.relative_to(root).as_posix()
            if path.is_symlink():
                if not path.is_file():
                    raise ValueError('Dangling source symlink: ' + relative)
                result[relative] = {'kind': 'symlink', 'target': os.readlink(path),
                                    'bytes': path.stat().st_size, 'sha256': digest(path)}
            elif path.is_file():
                result[relative] = {'kind': 'file', 'bytes': path.stat().st_size, 'sha256': digest(path)}
    return dict(sorted(result.items()))


def manifest_diff(before, after):
    return {'added': sorted(after.keys() - before.keys()), 'removed': sorted(before.keys() - after.keys()),
            'modified': sorted(k for k in before.keys() & after.keys() if before[k] != after[k])}


def run_command(argv, log, timeout, env=None):
    """Terminate the complete verifier process group on timeout/interruption."""
    started = time.monotonic()
    record = {'command': list(map(str, argv)), 'exit_code': None, 'timed_out': False, 'log': str(log)}
    process = None
    def stop():
        if process is not None:
            try:
                os.killpg(process.pid, signal.SIGKILL) if os.name == 'posix' else process.kill()
            except ProcessLookupError:
                pass
            process.wait()
    try:
        with Path(log).open('wb') as stream:
            process = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=stream, stderr=subprocess.STDOUT,
                                       env=env, start_new_session=(os.name == 'posix'))
            try:
                record['exit_code'] = process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                record['timed_out'] = True
                stop()
                record['exit_code'] = process.returncode
            except BaseException:
                stop()
                raise
    except OSError as exc:
        record['error'] = type(exc).__name__ + ': ' + str(exc)
    record['wall_seconds'] = round(time.monotonic() - started, 3)
    return record


def inventory_index(inventory):
    found = {}
    for fn in inventory:
        fid = fn.get('id') or fn.get('stable_id')
        if not isinstance(fid, str) or fid in found or not fn.get('file') or not fn.get('source_sha256'):
            raise ValueError('C inventory contains a missing/duplicate ID, path or source hash')
        found[fid] = {'file': fn['file'], 'source_sha256': fn['source_sha256'], 'name': fn.get('name')}
    return found


def contract_key(cid, attempt):
    verification = attempt.get('verification', {})
    observed = verification.get('observation_contract')
    if not isinstance(observed, dict):
        return None
    # Contract content, not merely the reported contract digest, defines whether
    # two attempts checked the same domain and observations.
    observed = {key: value for key, value in observed.items() if key != 'sha256'}
    value = [cid, attempt.get('rust_entry'), attempt.get('argument_mapping'), observed]
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(',', ':')).encode()).hexdigest()


def attempt_index(rows):
    attempted, proved, different = {}, {}, {}
    for row in rows:
        cid = row['c_entry']
        for attempt in row.get('attempts', []):
            key = contract_key(cid, attempt)
            if key is None:
                continue
            v = attempt.get('verification', {})
            value = {'c_entry': cid, 'c_name': row.get('c_name'), 'rust_entry': attempt.get('rust_entry'),
                     'argument_mapping': attempt.get('argument_mapping'), 'contract_relation_key': key,
                     'contract_kind': v.get('observation_contract', {}).get('kind', 'scalar'),
                     'observation_contract': v['observation_contract'], 'status': v.get('status', 'UNKNOWN'),
                     'artifact_directory': attempt.get('artifact_directory')}
            attempted[key] = value
            validated = v.get('native_validation', {}).get('all_agree') is True and v.get('query_replay', {}).get('matches') is True
            if v.get('source_inputs_unchanged') is False or v.get('valid_for_run') is False:
                continue
            if v.get('status') == 'PROVED_SCOPED' and validated:
                proved[key] = value
            if v.get('status') == 'DIFFERENT' and validated and v.get('counterexample', {}).get('confirmed') is True:
                different[key] = {**value, 'counterexample': v['counterexample']}
    return attempted, proved, different


def compare_results(baseline, candidate):
    """Deduplicate functions and distinguish exact-contract gains from new scope."""
    errors = list(baseline.get('errors', [])) + list(candidate.get('errors', []))
    try:
        bi, ci = inventory_index(baseline['inventory']), inventory_index(candidate['inventory'])
    except (ValueError, KeyError, TypeError) as exc:
        return {'comparison_valid': False, 'errors': errors + [str(exc)], 'test_coverage': None}
    identity = lambda d: {k: (v['file'], v['source_sha256']) for k, v in d.items()}
    if identity(bi) != identity(ci):
        errors.append('Frozen C inventories differ in IDs, source paths or source hashes')
    for label, run in [('baseline', baseline), ('candidate', candidate)]:
        ids = [r.get('c_entry') for r in run.get('rows', [])]
        inventory = bi if label == 'baseline' else ci
        if len(ids) != len(set(ids)) or set(ids) != set(inventory):
            errors.append(label + ' result rows do not cover each inventoried C ID exactly once')
    ba, bp, bd = attempt_index(baseline.get('rows', []))
    ca, cp, cd = attempt_index(candidate.get('rows', []))
    bf, cf = {v['c_entry'] for v in bp.values()}, {v['c_entry'] for v in cp.values()}
    new_keys, lost_keys = cp.keys() - bp.keys(), bp.keys() - cp.keys()
    denominator = len(bi)
    result = {'comparison_valid': not errors, 'errors': errors,
              'denominator': 'all identical inventoried C definition IDs; unsupported and budget-excluded entries remain',
              'functions_in_inventory': denominator, 'inventory_complete': False, 'test_coverage': None,
              'baseline_proved_functions': len(bf), 'candidate_proved_functions': len(cf),
              'baseline_unverified_functions': denominator - len(bf), 'candidate_unverified_functions': len(ci) - len(cf),
              'baseline_proof_coverage': len(bf) / denominator if denominator else None,
              'candidate_proof_coverage': len(cf) / len(ci) if ci else None,
              'newly_proved_c_ids': sorted(cf - bf), 'lost_proof_c_ids': sorted(bf - cf),
              'newly_proved_functions': [dict(c_entry=fid, **ci[fid]) for fid in sorted(cf - bf)],
              'lost_proof_functions': [dict(c_entry=fid, **bi[fid]) for fid in sorted(bf - cf)],
              'new_proved_candidate_relations': [cp[k] for k in sorted(new_keys)],
              'new_proofs_of_previously_attempted_exact_contracts': [cp[k] for k in sorted(new_keys & ba.keys())],
              'new_contract_or_candidate_proofs': [cp[k] for k in sorted(new_keys - ba.keys())],
              'lost_exact_contract_proofs': [bp[k] for k in sorted(lost_keys)],
              'same_contract_relation_attempts': len(ba.keys() & ca.keys()),
              'new_native_confirmed_candidate_differences': [cd[k] for k in sorted(cd.keys() - bd.keys())],
              'candidate_difference_interpretation': 'A replayed candidate-relation difference is not automatically a transpiler defect.',
              'repository_equivalence': 'UNKNOWN'}
    if errors:
        result['comparison_deltas_accepted'] = False
    else:
        result['comparison_deltas_accepted'] = True
    return result


def locate_project(root, name):
    candidates = [root / name, *[root / collection / name for collection in COLLECTIONS]]
    found = [path for path in candidates if (path / 'c').is_dir() and (path / 'rust').is_dir()]
    if len(found) != 1:
        raise ValueError('Expected exactly one C/Rust input project: ' + name)
    return found[0]


def tool_versions():
    data = {'python': platform.python_version(), 'platform': platform.platform(), 'machine': platform.machine()}
    for tool in ('clang', 'rustc', 'cargo'):
        try:
            run = subprocess.run([tool, '--version'], capture_output=True, text=True, timeout=20)
            data[tool] = {'exit_code': run.returncode, 'version': (run.stdout + run.stderr).strip()}
        except (OSError, subprocess.TimeoutExpired) as exc:
            data[tool] = {'error': type(exc).__name__}
    try:
        run = subprocess.run([sys.executable, '-c', 'import cvc5; print(cvc5.__version__)'], capture_output=True, text=True, timeout=20)
        data['cvc5'] = {'available': run.returncode == 0, 'version': run.stdout.strip() if run.returncode == 0 else None}
    except (OSError, subprocess.TimeoutExpired) as exc:
        data['cvc5'] = {'available': False, 'error': type(exc).__name__}
    return data


def inspect_run(path, command, expected_executable_hash, frozen):
    result = {'command_result': command, 'errors': [], 'inventory': [], 'rows': [], 'coverage': {}, 'summary': {}}
    try:
        outer = json.loads((path / 'results.json').read_text())
        location = path / 'verification'
        for key, filename in [('summary', 'summary.json'), ('coverage', 'verification-coverage.json'),
                              ('inventory', 'inventory-c.json'), ('rows', 'results.json')]:
            result[key] = json.loads((location / filename).read_text())
        if command['exit_code'] != 0 or command['timed_out'] or outer.get('run_status') != 'COMPLETED':
            result['errors'].append('Standalone run failed, timed out or did not complete')
        if outer.get('verifier_sha256') != expected_executable_hash:
            result['errors'].append('Standalone executable hash differs from the frozen executable')
        if outer.get('live_model_used') is not False or result['summary'].get('llm_live_requested') is not False:
            result['errors'].append('No-model execution was not established')
        if result['summary'].get('source_integrity') is not True:
            result['errors'].append('Verifier source-integrity check failed')
        result['snapshot_full_byte_checks'] = {}
        for language in ('c', 'rust'):
            snapshot = manifest(location / 'sources' / language)
            # Both existing verifiers deliberately omit Python bytecode caches
            # while copying. Keep that exclusion explicit, not a hidden waiver.
            expected = {k: v for k, v in frozen[language].items() if '__pycache__' not in Path(k).parts}
            result['snapshot_full_byte_checks'][language] = {'matches': snapshot == expected,
                'excluded_python_cache_paths': sorted(set(frozen[language]) - set(expected)),
                'differences': manifest_diff(expected, snapshot)}
            if snapshot != expected:
                result['errors'].append(language + ' copied snapshot does not match the frozen full-byte manifest')
        result['extraction_diagnostics'] = json.loads((location / 'extraction-diagnostics.json').read_text())
        result['environment'] = outer.get('environment')
    except (OSError, ValueError, KeyError, TypeError) as exc:
        result['errors'].append('Incomplete run evidence: ' + type(exc).__name__ + ': ' + str(exc))
    return result


def markdown(data):
    lines = ['# Controlled verifier coverage comparison', '',
             'Same frozen C/Rust inputs and explicit budgets; no model calls or manual correspondences.',
             'Proof coverage counts scoped candidates under recorded contracts. Test coverage is unavailable.', '',
             '| Project | C inventory | Baseline proved / unverified | Candidate proved / unverified | New / lost functions | Checks old / new | Seconds old / new | Valid |',
             '|---|---:|---:|---:|---:|---:|---:|---|']
    for project in data['projects']:
        c = project.get('comparison', {})
        runs = project.get('runs', {})
        b, n = runs.get('baseline', {}), runs.get('candidate', {})
        bs, ns = b.get('summary', {}), n.get('summary', {})
        counts = lambda prefix: str(c.get(prefix + '_proved_functions', '?')) + ' / ' + str(c.get(prefix + '_unverified_functions', '?'))
        lines.append(f"| {project['project']} | {c.get('functions_in_inventory', '?')} | {counts('baseline')} | {counts('candidate')} | "
                     f"{len(c.get('newly_proved_c_ids', []))} / {len(c.get('lost_proof_c_ids', []))} | {bs.get('checks_attempted', '?')} / {ns.get('checks_attempted', '?')} | "
                     f"{bs.get('seconds', '?')} / {ns.get('seconds', '?')} | {c.get('comparison_valid', False)} |")
    lines += ['', '## Aggregate', '', json.dumps(data.get('aggregate', {}), indent=2), '',
              '## Diagnoses and preflight exclusions', '',
              '| Project | Version | Typed preflight declines | Diagnosis counts | Proof-family counts |',
              '|---|---|---:|---|---|']
    for project in data['projects']:
        for version, run in project.get('runs', {}).items():
            coverage = run.get('coverage', {})
            lines.append(f"| {project['project']} | {version} | {coverage.get('relations_rejected_preflight', '?')} | "
                         f"{json.dumps(coverage.get('diagnosis_counts', {}), sort_keys=True)} | {json.dumps(coverage.get('proof_families', {}), sort_keys=True)} |")
    lines += ['', 'New proofs are split into previously attempted exact contracts versus new contracts/candidates in results.json.',
              'Lost exact-contract proofs remain visible even when a different candidate still proves the same C function.',
              'Native-confirmed candidate differences are reported separately and are not automatically transpiler defects.',
              'The denominator retains unsupported, failed and budget-excluded C definitions. Extraction may be incomplete.',
              'No original source is repaired or retranslated. Build/test/safety quality of translated outputs is not claimed to improve.',
              'Unverified functions are not described as test-uncovered: no test-coverage evidence was supplied.',
              'Function proofs do not imply repository equivalence; repository equivalence remains UNKNOWN.', '']
    return '\n'.join(lines)


def aggregate(projects):
    comparisons = [p.get('comparison', {}) for p in projects]
    valid = bool(comparisons) and all(c.get('comparison_valid') for c in comparisons)
    counts = {'all_project_comparisons_valid': valid, 'projects_measured': len(projects), 'test_coverage': None,
              'repository_equivalence': 'UNKNOWN', 'inventories_complete': False}
    if valid:
        for key in ('functions_in_inventory', 'baseline_proved_functions', 'candidate_proved_functions',
                    'baseline_unverified_functions', 'candidate_unverified_functions'):
            counts[key] = sum(c[key] for c in comparisons)
        denominator = counts['functions_in_inventory']
        for version in ('baseline', 'candidate'):
            counts[version + '_proof_coverage'] = counts[version + '_proved_functions'] / denominator if denominator else None
        counts['newly_proved_functions'] = sum(len(c['newly_proved_c_ids']) for c in comparisons)
        counts['lost_proof_functions'] = sum(len(c['lost_proof_c_ids']) for c in comparisons)
        counts['new_native_confirmed_candidate_differences'] = sum(len(c['new_native_confirmed_candidate_differences']) for c in comparisons)
    else:
        counts['accepted_coverage_delta'] = None
    return counts


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--baseline', type=Path, required=True)
    parser.add_argument('--candidate', type=Path, required=True)
    parser.add_argument('--dataset-root', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--project', action='append', choices=PROJECTS, help='Repeat for a selected probe; default is all eleven')
    for name, default in [('max-functions', 100), ('max-checks', 120), ('k', 3), ('rounds', 1),
                          ('permutations', 2), ('memory-max-elements', 1), ('timeout', 20), ('project-timeout', 1200)]:
        parser.add_argument('--' + name, type=int, default=default)
    args = parser.parse_args(argv)
    if any(getattr(args, name) < 1 for name in ('max_functions', 'max_checks', 'k', 'rounds', 'permutations', 'memory_max_elements', 'timeout', 'project_timeout')):
        parser.error('Budgets must be positive integers')
    out, dataset = args.out.expanduser().resolve(), args.dataset_root.expanduser().resolve()
    executables = {'baseline': args.baseline.expanduser().resolve(), 'candidate': args.candidate.expanduser().resolve()}
    if out.exists():
        parser.error('--out must not already exist; stale runs are never resumed or overwritten')
    if not all(p.is_file() for p in executables.values()):
        parser.error('Both standalone verifier files must exist')
    selected = list(dict.fromkeys(args.project or PROJECTS))
    try:
        projects = {name: locate_project(dataset, name) for name in selected}
    except ValueError as exc:
        parser.error(str(exc))
    if any(out == p or out.is_relative_to(p) for p in projects.values()):
        parser.error('Output must be outside every source project')
    out.mkdir(parents=True)
    hashes = {key: digest(path) for key, path in executables.items()}
    budgets = {key: getattr(args, key) for key in ('max_functions', 'max_checks', 'k', 'rounds', 'permutations', 'memory_max_elements', 'timeout', 'project_timeout')}
    data = {'schema_version': 1, 'started_at_utc': datetime.now(timezone.utc).isoformat(), 'run_status': 'INCOMPLETE',
            'selected_projects': selected, 'full_eleven_project_corpus': selected == list(PROJECTS),
            'executable_sha256': hashes, 'tools': tool_versions(), 'budgets': budgets, 'llm_requested': False,
            'manual_correspondences_supplied': False, 'test_coverage': None, 'projects': [], 'errors': []}
    frozen = {}
    try:
        for name, source in projects.items():
            frozen[name] = {language: manifest(source / language) for language in ('c', 'rust')}
            target = out / 'inputs' / name
            for language in ('c', 'rust'):
                shutil.copytree(source / language, target / language, symlinks=True,
                                ignore=shutil.ignore_patterns('target', '.git', '.DS_Store'))
                if manifest(target / language) != frozen[name][language] or manifest(source / language) != frozen[name][language]:
                    raise ValueError('Input changed during immutable snapshot: ' + name + '/' + language)
        write_json(out / 'frozen-input-manifests.json', frozen)
        for name in selected:
            project = {'project': name, 'c_flags': ['-DRECT_PACK_H_IMPL'] if name == 'rect_pack_h' else [], 'runs': {}}
            data['projects'].append(project)
            for version, executable in executables.items():
                print(f'Running {version}: {name}; identical frozen inputs and budgets', flush=True)
                destination = out / version / name
                destination.parent.mkdir(exist_ok=True)
                command = [sys.executable, str(executable), '--project', name,
                           '--c-root', str(out / 'inputs' / name / 'c'), '--rust-root', str(out / 'inputs' / name / 'rust'),
                           '--out', str(destination)]
                for key in budgets:
                    if key != 'project_timeout':
                        command += ['--' + key.replace('_', '-'), str(budgets[key])]
                command += ['--c-flag=' + flag for flag in project['c_flags']]
                environment = os.environ.copy()
                environment['AUTOMATCH_SOLVER_PYTHON'] = sys.executable
                record = run_command(command, out / version / (name + '.log'), budgets['project_timeout'], environment)
                run = inspect_run(destination, record, hashes[version], frozen[name])
                for language in ('c', 'rust'):
                    if manifest(projects[name] / language) != frozen[name][language]:
                        run['errors'].append('Original inputs changed: ' + language)
                    if manifest(out / 'inputs' / name / language) != frozen[name][language]:
                        run['errors'].append('Frozen inputs changed: ' + language)
                if digest(executable) != hashes[version]:
                    run['errors'].append('Standalone executable changed during execution')
                project['runs'][version] = run
                write_json(out / 'results.json', data)
            project['comparison'] = compare_results(project['runs']['baseline'], project['runs']['candidate'])
            print(name + ': ' + json.dumps({key: project['comparison'].get(key) for key in
                  ('comparison_valid', 'baseline_proved_functions', 'candidate_proved_functions', 'newly_proved_c_ids', 'lost_proof_c_ids')}), flush=True)
            data['aggregate'] = aggregate(data['projects'])
            write_json(out / 'results.json', data)
            (out / 'COMPARISON.md').write_text(markdown(data), encoding='utf-8')
        data['run_status'] = 'COMPLETED' if data.get('aggregate', {}).get('all_project_comparisons_valid') else 'COMPLETED_WITH_INVALID_COMPARISONS'
        return 0 if data['run_status'] == 'COMPLETED' else 1
    except KeyboardInterrupt:
        data['run_status'] = 'INTERRUPTED'
        return 130
    except (OSError, ValueError, KeyError, TypeError) as exc:
        data['run_status'] = 'FAILED'
        data['errors'].append(type(exc).__name__ + ': ' + str(exc))
        return 1
    finally:
        data['finished_at_utc'] = datetime.now(timezone.utc).isoformat()
        data['aggregate'] = aggregate(data['projects'])
        data['projects_not_measured'] = [name for name in selected if not any(p['project'] == name and 'comparison' in p for p in data['projects'])]
        for name, source in projects.items():
            if name not in frozen:
                continue
            for language in ('c', 'rust'):
                if manifest(source / language) != frozen[name][language]:
                    data['errors'].append('Final original source-integrity failure: ' + name + '/' + language)
        data['executable_inputs_unchanged'] = all(digest(path) == hashes[version] for version, path in executables.items())
        if data['errors'] or not data['executable_inputs_unchanged']:
            data['aggregate']['all_project_comparisons_valid'] = False
            data['run_status'] = 'FAILED'
        write_json(out / 'results.json', data)
        (out / 'COMPARISON.md').write_text(markdown(data), encoding='utf-8')


if __name__ == '__main__':
    raise SystemExit(main())
