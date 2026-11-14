#!/usr/bin/env python3
"""Measure local Cargo outcomes for the eleven supplied translated projects.

Python 3.11+; standard library only. Commands use copied source trees and Cargo
offline mode. Nothing is fetched, no provider is called, and no source is edited
by this script. Project build scripts and tests execute as ordinary Cargo jobs.

    python3 scripts/evaluate_translation_metrics.py \
        --dataset-root /path/to/projects --out fresh-metrics-directory

The root may contain the eleven project folders directly, or the two supplied
chorus-c2rust-samples/ and rust-ortho_samples/ collections. --dataset-root may be
repeated for separate collections. Local test-case outcomes do not measure Rust
assertions, independently held-out correctness, or semantic equivalence.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import signal
import subprocess
import sys
import time


PROJECTS = ('bzip2', 'onetrueawk', 'xxhash', 'chtrie', 'csyncmers', 'kd3',
            'lib2bit', 'libvcd', 'quadtree', 'rect_pack_h', 'rubiksolver')
COLLECTIONS = ('chorus-c2rust-samples', 'rust-ortho_samples')
TEST_SUMMARY = re.compile(
    r'^test result: (?P<status>ok|FAILED)\.\s+'
    r'(?P<passed>\d+) passed;\s+(?P<failed>\d+) failed;\s+'
    r'(?P<ignored>\d+) ignored;\s+(?P<measured>\d+) measured;\s+'
    r'(?P<filtered_out>\d+) filtered out;(?:\s+finished in .*)?$', re.MULTILINE)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write_json(path: Path, data) -> None:
    temporary = path.with_suffix(path.suffix + '.tmp')
    temporary.write_text(json.dumps(data, indent=2, allow_nan=False) + '\n', encoding='utf-8')
    temporary.replace(path)


def source_manifest(root: Path) -> dict:
    files = {}
    # Prune build directories before traversal, rather than enumerating every
    # cached Cargo object and only filtering it after recursion.
    for directory, subdirs, names in os.walk(root, followlinks=False):
        subdirs[:] = sorted(name for name in subdirs if name not in {'target', '.git'})
        symlink_dirs = [name for name in subdirs if (Path(directory) / name).is_symlink()]
        subdirs[:] = [name for name in subdirs if name not in symlink_dirs]
        for name in sorted(names + symlink_dirs):
            if name in {'target', '.git'}:
                continue
            p = Path(directory) / name
            rel = p.relative_to(root)
            if p.is_symlink():
                files[rel.as_posix()] = {'kind': 'symlink', 'target': os.readlink(p)}
            elif p.is_file():
                files[rel.as_posix()] = {'kind': 'file', 'bytes': p.stat().st_size, 'sha256': digest(p)}
    return dict(sorted(files.items()))


def manifest_changes(before: dict, after: dict) -> dict:
    return {'added': sorted(after.keys() - before.keys()),
            'removed': sorted(before.keys() - after.keys()),
            'modified': sorted(k for k in before.keys() & after.keys() if before[k] != after[k])}


def stop_process_group(process) -> None:
    try:
        if os.name == 'posix':
            os.killpg(process.pid, signal.SIGKILL)
        else:
            process.kill()
    except ProcessLookupError:
        pass


def run_command(argv: list[str], cwd: Path, log: Path, timeout: int) -> dict:
    """A timeout kills Cargo and its descendants before returning evidence."""
    started = time.monotonic()
    record = {'argv': list(map(str, argv)), 'cwd': str(cwd), 'returncode': None,
              'timed_out': False, 'log': log.name}
    process = None
    try:
        with log.open('wb') as stream:
            process = subprocess.Popen(argv, cwd=cwd, stdin=subprocess.DEVNULL,
                                       stdout=stream, stderr=subprocess.STDOUT,
                                       start_new_session=os.name == 'posix')
            try:
                record['returncode'] = process.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                record['timed_out'] = True
                stop_process_group(process)
                record['returncode'] = process.wait()
            except BaseException:
                stop_process_group(process)
                process.wait()
                raise
    except OSError as exc:
        record['execution_error'] = type(exc).__name__ + ': ' + str(exc)
    finally:
        record['seconds'] = round(time.monotonic() - started, 3)
        if log.is_file():
            record['log_sha256'] = digest(log)
    return record


def parse_test_results(text: str, returncode: int | None, timed_out: bool = False) -> dict:
    """Count completed Rust test cases from summaries, never assertion calls."""
    summaries = []
    for match in TEST_SUMMARY.finditer(text):
        summary = {k: int(match[k]) for k in ('passed', 'failed', 'ignored', 'measured', 'filtered_out')}
        summary['status'] = match['status']
        summaries.append(summary)
    totals = {k: sum(r[k] for r in summaries) for k in ('passed', 'failed', 'ignored', 'measured', 'filtered_out')}
    scored = totals['passed'] + totals['failed']
    command_passed = returncode == 0 and not timed_out
    strict = (command_passed and scored > 0 and totals['failed'] == 0
              and totals['ignored'] == 0 and totals['measured'] == 0 and totals['filtered_out'] == 0
              and all(r['status'] == 'ok' for r in summaries))
    if strict:
        status = 'LOCAL_TESTS_PASSED'
    elif command_passed and scored > 0 and totals['failed'] == 0:
        status = 'PASSED_WITH_EXCLUDED_CASES'
    elif command_passed:
        status = 'ZERO_SCORED_TEST_CASES'
    else:
        status = 'TEST_COMMAND_FAILED_OR_INCOMPLETE'
    return {'unit': 'Rust test cases, including reported doc tests; not assertions',
            'status': status, 'command_passed': command_passed, 'strict_local_project_pass': strict,
            'completed_summary_count': len(summaries), 'summaries': summaries, **totals,
            'scored_cases': scored, 'reported_case_pass_fraction': totals['passed'] / scored if scored else None,
            'counts_scope': 'completed test-binary/doctest summaries only; failures or timeouts may leave unreported cases',
            'assertion_pass_fraction': None,
            'assertion_unavailable_reason': 'The standard Rust test protocol reports test cases, not the number of evaluated assertions.'}


def compiler_diagnostics(text: str, stage: str, source: Path) -> list[dict]:
    """Keep structured Rust diagnostics; distinguish Clippy lint identifiers."""
    found = []
    for line in text.splitlines():
        try:
            message = json.loads(line)
        except (ValueError, TypeError):
            continue
        if not isinstance(message, dict) or message.get('reason') != 'compiler-message':
            continue
        diagnostic = message.get('message', {})
        level = diagnostic.get('level')
        if level not in {'warning', 'error'}:
            continue
        code = diagnostic.get('code')
        code = code.get('code') if isinstance(code, dict) else code
        family = 'clippy' if isinstance(code, str) and code.startswith('clippy::') else 'compiler'
        spans = []
        for span in diagnostic.get('spans', []):
            name = span.get('file_name', '')
            try:
                path = Path(name)
                if path.is_absolute() and path.resolve().is_relative_to(source.resolve()):
                    name = path.resolve().relative_to(source.resolve()).as_posix()
            except (OSError, ValueError):
                pass
            spans.append({k: (name if k == 'file_name' else span.get(k)) for k in
                          ('file_name', 'line_start', 'column_start', 'line_end', 'column_end', 'is_primary')})
        found.append({'family': family, 'level': level, 'code': code,
                      'message': diagnostic.get('message', ''), 'spans': spans, 'stages': [stage]})
    return found


def deduplicate_diagnostics(records: list[dict]) -> list[dict]:
    found = {}
    for record in records:
        identity = {k: v for k, v in record.items() if k not in {'stages', 'occurrences'}}
        key = json.dumps(identity, sort_keys=True)
        if key not in found:
            found[key] = {**identity, 'stages': [], 'occurrences': 0}
        found[key]['stages'] = sorted(set(found[key]['stages']) | set(record['stages']))
        found[key]['occurrences'] += record.get('occurrences', 1)
    return list(found.values())


def diagnose(record: dict, text: str, stage: str, diagnostics: list[dict]) -> str:
    if record.get('timed_out'):
        return 'timeout'
    if record.get('execution_error'):
        return 'tool_execution_unavailable'
    if record.get('returncode') == 0:
        return 'completed'
    dependency_patterns = ('no matching package named', 'no matching version found',
                           'failed to download', 'attempting to make an http request',
                           'failed to get `', 'could not find `', 'offline mode')
    lower = text.lower()
    if any(pattern in lower for pattern in dependency_patterns):
        return 'dependency_or_offline_resolution_failure'
    if 'no such command: `clippy`' in lower or 'clippy' in lower and 'is not installed' in lower:
        return 'clippy_component_unavailable'
    if any(phrase in lower for phrase in ('failed to parse manifest', 'manifest path', 'does not have these features')):
        return 'build_configuration_failure'
    if any(d['level'] == 'error' and d['family'] == 'compiler' for d in diagnostics):
        return 'compiler_diagnostic_failure'
    if stage == 'test' and ('test result: failed.' in lower or 'test failed' in lower):
        return 'local_test_failure'
    if 'linking with' in lower or 'undefined symbols' in lower:
        return 'link_failure'
    return 'unclassified_command_failure'


def locate_project(roots: list[Path], name: str) -> tuple[Path | None, str | None]:
    candidates = set()
    for root in roots:
        for parent in [root, *(root / collection for collection in COLLECTIONS)]:
            p = parent / name / 'rust'
            if (p / 'Cargo.toml').is_file():
                candidates.add(p.resolve())
    if not candidates:
        return None, 'No supplied Rust Cargo.toml found for this benchmark project'
    if len(candidates) > 1:
        return None, 'Multiple distinct source trees found; choose an unambiguous dataset root'
    return candidates.pop(), None


def unavailable_metrics() -> dict:
    return {
        'paper_strict_test_project_rate': {'value': None, 'reason': 'Per-assertion instrumentation and the paper scoring harness are absent. Local Rust test-case results do not establish the all-assertions criterion.'},
        'paper_assertion_pass_rate': {'value': None, 'reason': 'No scored assertion counters or assertion-level harness are supplied.'},
        'independent_held_out_correctness': {'value': None, 'reason': 'The sample tests were written during translation; a frozen independently held-out harness is not supplied.'},
        'c_function_coverage_CFNCov': {'value': None, 'reason': 'The paper name-normalization/non-stub correspondence evaluator is not implemented here. Structural correspondence coverage would not prove equivalence.'},
        'AST_safe_code_fraction': {'value': None, 'reason': 'The paper AST-based safety scorer/count_safe_ratio.sh is absent; textual unsafe counts are not a substitute.'},
        'AST_safe_public_API_fraction': {'value': None, 'reason': 'The paper AST-based public-API safety scorer is absent. Its build-passing-project averaging population cannot be reproduced.'},
        'AST_100_percent_safe_project_rate': {'value': None, 'reason': 'Determining zero unsafe blocks requires the missing AST safety evaluator; the paper population is build-passing projects.'},
        'CHORUS_safe_callable_function_fraction': {'value': None, 'reason': 'The required syntax-aware function declaration analysis is not implemented. Text searches for unsafe are not a safety metric.'},
        'CHORUS_lint_warnings_per_thousand_lines': {'value': None, 'reason': 'Lint diagnostics are collected, but the paper source-line denominator excluding tests, comments and blank lines is not computed here.'},
        'metamorphic_checks': {'value': None, 'reason': 'No applicable metamorphic relation catalog and evaluator are supplied.'},
        'CHORUS_all_checks_pass': {'value': None, 'reason': 'Requires build success, frozen held-out tests, zero independent differential mismatches and applicable metamorphic checks. Local tests and lint results cannot establish this conjunction.'},
        'whole_repository_equivalence': {'value': None, 'reason': 'Cargo build/test/lint outcomes do not prove semantic equivalence to C.'},
    }


def aggregate_metrics(projects: list[dict]) -> dict:
    by_name = {p['project']: p for p in projects}
    population = [by_name.get(name, {'project': name}) for name in PROJECTS]
    valid = [p for p in population if p.get('original_source_unchanged') is True]
    builds = sum(p.get('build', {}).get('returncode') == 0 and not p.get('build', {}).get('timed_out') for p in valid)
    strict = sum(p.get('test_results', {}).get('strict_local_project_pass') is True for p in valid)
    excluded = sum(p.get('test_results', {}).get('status') == 'PASSED_WITH_EXCLUDED_CASES' for p in valid)
    passed = sum(p.get('test_results', {}).get('passed', 0) for p in valid)
    failed = sum(p.get('test_results', {}).get('failed', 0) for p in valid)
    ignored = sum(p.get('test_results', {}).get('ignored', 0) for p in valid)
    measured = sum(p.get('test_results', {}).get('measured', 0) for p in valid)
    filtered = sum(p.get('test_results', {}).get('filtered_out', 0) for p in valid)
    denominator = len(PROJECTS)
    return {
        'benchmark_projects': denominator,
        'build_rate': {'numerator': builds, 'denominator': denominator, 'value': builds / denominator,
                       'definition': 'Projects with cargo build --offline exit 0 and unchanged original source, divided by all eleven supplied benchmark projects. Selected local default configuration, not a claim to reproduce published results.'},
        'strict_local_test_project_rate': {'numerator': strict, 'denominator': denominator, 'value': strict / denominator,
                                          'definition': 'cargo test exit 0, at least one scored test case, no failures, ignored, measured or filtered-out cases; all eleven projects remain in denominator. This counts local test cases, not paper assertions or held-out correctness.'},
        'projects_passing_with_excluded_test_cases': excluded,
        'reported_test_cases': {'passed': passed, 'failed': failed, 'ignored': ignored, 'measured': measured,
                                'filtered_out': filtered, 'scored_cases': passed + failed,
                                'pass_fraction': passed / (passed + failed) if passed + failed else None,
                                'definition': 'Passed/(passed+failed) cases in completed console summaries, including doc tests. Ignored/measured/filtered cases are excluded from this conditional denominator and reported separately. An incomplete command may omit further cases; this is not assertion pass rate.'},
        'unavailable': unavailable_metrics(),
    }


def evaluate_project(name: str, roots: list[Path], out: Path, cargo: str, timeout: int, skip_clippy: bool) -> dict:
    project_out = out / name
    project_out.mkdir()
    original, problem = locate_project(roots, name)
    row = {'project': name, 'status': 'UNRESOLVED', 'evidence_directory': name}
    if problem:
        return {**row, 'reason': problem, 'diagnosis': 'missing_or_ambiguous_dataset'}
    row['original_source'] = str(original)
    before = source_manifest(original)
    source = project_out / 'source'
    shutil.copytree(original, source, symlinks=True, ignore=shutil.ignore_patterns('target', '.git'))
    copied = source_manifest(source)
    write_json(project_out / 'source-before.json', {'original': before, 'copied': copied})
    require_copy = before == copied
    row['snapshot_matches_original'] = require_copy
    diagnostics = []
    try:
        if not require_copy:
            row.update(reason='Source changed during copying or snapshot could not preserve it', diagnosis='snapshot_integrity_failure')
            return row
        common = ['--offline', '--manifest-path', str(source / 'Cargo.toml'), '--target-dir', str(project_out / 'target')]
        commands = [('build', [cargo, 'build', *common, '--message-format=json']),
                    ('test', [cargo, 'test', *common])]
        for stage, command in commands:
            record = run_command(command, source, project_out / (stage + '.log'), timeout)
            text = (project_out / (stage + '.log')).read_text(encoding='utf-8', errors='replace')
            parsed = compiler_diagnostics(text, stage, source) if stage == 'build' else []
            diagnostics.extend(parsed)
            record['diagnosis'] = diagnose(record, text, stage, parsed)
            row[stage] = record
            if stage == 'test':
                row['test_results'] = parse_test_results(text, record['returncode'], record['timed_out'])
        build_passed = row['build']['returncode'] == 0 and not row['build']['timed_out']
        if not skip_clippy and build_passed:
            record = run_command([cargo, 'clippy', *common, '--message-format=json'], source,
                                 project_out / 'clippy.log', timeout)
            text = (project_out / 'clippy.log').read_text(encoding='utf-8', errors='replace')
            parsed = compiler_diagnostics(text, 'clippy', source)
            diagnostics.extend(parsed)
            record['diagnosis'] = diagnose(record, text, 'clippy', parsed)
            row['clippy'] = record
        else:
            row['clippy'] = {'status': 'NOT_RUN', 'reason': '--skip-clippy requested' if skip_clippy else 'Cargo build did not pass'}
        records = deduplicate_diagnostics(diagnostics)
        write_json(project_out / 'diagnostics.json', records)
        row['diagnostics'] = {
            'file': 'diagnostics.json', 'deduplicated_count': len(records),
            'compiler_warnings': sum(d['family'] == 'compiler' and d['level'] == 'warning' for d in records),
            'compiler_errors': sum(d['family'] == 'compiler' and d['level'] == 'error' for d in records),
            'clippy_warnings': sum(d['family'] == 'clippy' and d['level'] == 'warning' for d in records),
            'clippy_errors': sum(d['family'] == 'clippy' and d['level'] == 'error' for d in records),
            'clippy_codes': sorted({d['code'] for d in records if d['family'] == 'clippy'}),
            'scope': 'Structured compiler-message records from build and Clippy, deduplicated by family/level/code/message/source span. Test console warnings are not counted a second time. Dependency-resolution stderr is classified separately, not a code bug.',
        }
        row['status'] = 'MEASURED'
    finally:
        after = source_manifest(original)
        clone_after = source_manifest(source)
        row['original_source_unchanged'] = before == after
        row['copied_source_changes'] = manifest_changes(copied, clone_after)
        write_json(project_out / 'source-after.json', {'original': after, 'copied': clone_after})
        row['source_manifests'] = {'before': 'source-before.json', 'after': 'source-after.json',
                                   'before_sha256': digest(project_out / 'source-before.json'),
                                   'after_sha256': digest(project_out / 'source-after.json')}
        if not row['original_source_unchanged']:
            row.update(status='INVALID_SOURCE_CHANGED', reason='Original source hashes changed during measurement; results are excluded from success numerators')
    return row


def markdown_report(data: dict) -> str:
    metrics = data['metrics']
    lines = ['# Local translation metrics', '',
             'Measured on copied supplied Rust crates with Cargo offline. No source rewriting, dependency fetching or model calls. '
             'Cargo may create a lockfile or generated files in a copy; changes are recorded. Original source hashes are checked before and after.', '',
             'These results describe the selected local build configuration and supplied local tests. They do not reproduce the papers’ published numbers or establish equivalence.', '',
             '| Project | Cargo build | Local test cases (pass/fail/ignored) | Strict local test pass | Clippy |',
             '|---|---|---|---|---|']
    for p in data['projects']:
        build = p.get('build', {})
        b = 'PASS' if build.get('returncode') == 0 and not build.get('timed_out') else build.get('diagnosis', 'UNAVAILABLE')
        t = p.get('test_results', {})
        cases = f"{t.get('passed', 0)}/{t.get('failed', 0)}/{t.get('ignored', 0)}" if t else 'unavailable'
        clippy = p.get('clippy', {})
        lint = ('completed' if clippy.get('returncode') == 0 else clippy.get('diagnosis', clippy.get('status', 'unavailable')))
        lines.append(f"| {p['project']} | {b} | {cases} | {'yes' if t.get('strict_local_project_pass') else 'no'} | {lint} |")
    lines += ['', '## Measured definitions', '']
    for name in ['build_rate', 'strict_local_test_project_rate']:
        item = metrics[name]
        lines += [f"- **{name}: {item['numerator']}/{item['denominator']} ({item['value']:.2%}).** {item['definition']}"]
    cases = metrics['reported_test_cases']
    fraction = 'unavailable (zero scored cases)' if cases['pass_fraction'] is None else f"{cases['passed']}/{cases['scored_cases']} ({cases['pass_fraction']:.2%})"
    lines += [f"- **Reported test-case pass fraction: {fraction}.** {cases['definition']}",
              f"- Reported excluded cases: {cases['ignored']} ignored, {cases['measured']} measured, {cases['filtered_out']} filtered out. "
              f"{metrics['projects_passing_with_excluded_test_cases']} project(s) completed with exclusions and are not strict local passes.",
              '- Missing projects, dependency failures, configuration failures, test failures and timeouts remain in the eleven-project population. Original-source integrity failures are excluded from success numerators.',
              '- Compiler warnings and Clippy diagnostic codes are separated and deduplicated. Lint findings are descriptive and are not used as a correctness gate.',
              '', '## Metrics unavailable from these data', '', '| Metric | Value | Reason |', '|---|---|---|']
    for name, item in metrics['unavailable'].items():
        lines.append(f"| {name} | unavailable | {item['reason']} |")
    lines += ['', '## Scope and reproduction', '',
              'Each project directory contains its source copy, source manifests, command logs, command metadata and deduplicated diagnostics. '
              'results.json records command arguments, exit status, timeouts, log hashes and tool versions; it does not save environment variables.', '',
              'Build uses `cargo build --offline --message-format=json`. Tests use `cargo test --offline`. '
              'Clippy uses `cargo clippy --offline --message-format=json` after a passing build, unless disabled. '
              'The full copied Cargo manifest, modules, dependencies, local Cargo configuration and default features are retained. '
              'The default host/debug configuration is measured; alternative targets, profiles and feature combinations are not exhaustively evaluated. '
              'System toolchains, cached dependencies and inherited user Cargo configuration remain external build inputs.', '',
              'Rust-Ortho §4.1 defines build rate over benchmark projects, strict tests by all assertions, and assertion pass rate by scored assertions. '
              'Its CFnCov and AST safety metrics require their structural evaluators; safety averages use build-passing projects (§4.2). '
              'CHORUS §4.4 requires build, frozen held-out tests, independent differential checks and applicable metamorphic checks; lint is not that gate. '
              'The supplied README describes tests produced during translation, so they cannot be relabeled as independent held-out evidence.', '']
    return '\n'.join(lines)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--dataset-root', type=Path, action='append', required=True)
    parser.add_argument('--out', type=Path, required=True, help='Fresh output directory')
    parser.add_argument('--timeout', type=int, default=120, help='Seconds per Cargo command (default 120)')
    parser.add_argument('--skip-clippy', action='store_true')
    args = parser.parse_args(argv)
    if sys.version_info < (3, 11):
        parser.error('Python 3.11 or later is required')
    if args.timeout < 1:
        parser.error('--timeout must be positive')
    roots = [p.expanduser().resolve() for p in args.dataset_root]
    if any(not p.is_dir() for p in roots):
        parser.error('Every dataset root must be an existing directory')
    out = args.out.expanduser().resolve()
    if out.exists():
        parser.error('--out must be new; existing results are never overwritten')
    for name in PROJECTS:
        source, _ = locate_project(roots, name)
        if source and (out == source or out.is_relative_to(source)):
            parser.error('--out must be outside every source tree')
    out.mkdir(parents=True)
    cargo = shutil.which('cargo') or 'cargo'
    data = {'schema_version': 1, 'started_at_utc': datetime.now(timezone.utc).isoformat(),
            'run_status': 'RUNNING', 'benchmark_projects': list(PROJECTS),
            'dataset_roots': list(map(str, roots)), 'offline': True, 'provider_calls': False,
            'environment_variables_saved': False, 'timeout_seconds': args.timeout,
            'system': {'system': platform.system(), 'machine': platform.machine(), 'python': platform.python_version()},
            'tool_versions': {}, 'projects': []}
    try:
        for name, command in [('cargo', [cargo, '--version']),
                              ('rustc', [shutil.which('rustc') or 'rustc', '--version']),
                              ('clippy', [cargo, 'clippy', '--version'])]:
            record = run_command(command, out, out / (name + '-version.log'), min(args.timeout, 15))
            record['reported_version'] = (out / (name + '-version.log')).read_text(encoding='utf-8', errors='replace').strip()
            data['tool_versions'][name] = record
        for name in PROJECTS:
            print('Measuring ' + name, flush=True)
            try:
                row = evaluate_project(name, roots, out, cargo, args.timeout, args.skip_clippy)
            except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
                row = {'project': name, 'status': 'MEASUREMENT_ERROR', 'reason': type(exc).__name__ + ': ' + str(exc)}
            data['projects'].append(row)
            (out / name).mkdir(exist_ok=True)
            write_json(out / name / 'result.json', row)
            data['metrics'] = aggregate_metrics(data['projects'])
            write_json(out / 'results.json', data)
        data['run_status'] = 'COMPLETED'
        return 0
    except KeyboardInterrupt:
        data['run_status'] = 'INTERRUPTED'
        return 130
    finally:
        existing = {p['project'] for p in data['projects']}
        data['projects'] += [{'project': name, 'status': 'NOT_MEASURED'} for name in PROJECTS if name not in existing]
        data['metrics'] = aggregate_metrics(data['projects'])
        data['finished_at_utc'] = datetime.now(timezone.utc).isoformat()
        write_json(out / 'results.json', data)
        (out / 'METRICS.md').write_text(markdown_report(data), encoding='utf-8')
        print('Results: ' + str(out / 'results.json'), flush=True)


if __name__ == '__main__':
    raise SystemExit(main())
