"""Build a self-contained verifier from the readable source tree."""
import argparse
import ast
import hashlib
from pathlib import Path


def build(root):
    files = {}
    for directory, pattern in [('automatch', '*'), ('tests', '*.py'),
                               ('scripts', '*.py'), ('examples', '*'),
                               ('benchmarks/v12-suite/comp_suite', '*'),
                               ('benchmarks/v13-suite/heap_graph_suite', '*'),
                               ('benchmarks/v15-extended-suite', '*')]:
        for path in sorted((root / directory).rglob(pattern)):
            relative = path.relative_to(root)
            # Exclude local credentials and repository-only reporting tools.
            if relative.as_posix() in {'automatch/config.json', 'scripts/aggregate_formal.py',
                                       'scripts/generate_formal_verification_report_pdf.py'}:
                continue
            if any(part in {'target', '__pycache__', '.git'} for part in relative.parts):
                continue
            if path.is_file() and path.suffix in {'.py', '.c', '.h', '.rs', '.toml', '.json'}:
                files[relative.as_posix()] = path.read_text()
    for name in ['selftest_regression.py', 'selftest_integration.py', 'distribution_cli.py']:
        files[name] = (root / name).read_text()
    lines = ['# Readable, verbatim source modules. No download or external repository required.',
             'EMBEDDED_FILES = {']
    for name, content in sorted(files.items()):
        lines.append('    ' + repr(name) + ': (')
        lines.extend('        ' + repr(line) for line in content.splitlines(keepends=True))
        lines.append('    ),')
    lines.append('}')
    launcher = files['distribution_cli.py']
    marker = '# EMBEDDED_FILES_INSERTED_HERE'
    if launcher.count(marker) != 1:
        raise ValueError('expected one source insertion marker')
    output = launcher.replace(marker, '\n'.join(lines))
    ast.parse(output)
    return output.encode(), len(files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    data, count = build(Path(__file__).resolve().parents[1])
    if args.check:
        if not args.out.is_file() or args.out.read_bytes() != data:
            parser.exit(1, 'Standalone differs from current sources.\n')
    else:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(data)
    print(f'{count} embedded files, {len(data)} bytes, SHA256 {hashlib.sha256(data).hexdigest()}')


if __name__ == '__main__':
    main()
