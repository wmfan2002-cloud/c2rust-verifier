#!/usr/bin/env python3
"""Rebuild the standalone verifier from the repository's readable sources."""
from __future__ import annotations

import argparse
import ast
import hashlib
from pathlib import Path


def build(root: Path) -> tuple[str, int]:
    files = {}
    families = [
        ("automatch", "*.py"), ("tests", "*.py"),
        ("examples/structural", "*"), ("examples/crate-context", "*"),
        ("examples/buffer-context", "*"), ("examples/memory-context", "*"),
        ("examples/record-context", "*"), ("examples/linked-context", "*"),
    ]
    for directory, pattern in families:
        for path in sorted((root / directory).rglob(pattern)):
            relative = path.relative_to(root)
            if any(part in {"target", "__pycache__", ".git"} for part in relative.parts):
                continue
            if path.is_file() and path.suffix in {".py", ".c", ".rs", ".toml", ".json"}:
                files[relative.as_posix()] = path.read_text(encoding="utf-8")
    for name in ["selftest_regression.py", "selftest_integration.py", "distribution_cli.py"]:
        files[name] = (root / name).read_text(encoding="utf-8")
    lines = [
        "# Readable, verbatim source modules. No download or external repository required.",
        "EMBEDDED_FILES = {",
    ]
    for name, content in sorted(files.items()):
        lines.append("    " + repr(name) + ": (")
        lines.extend("        " + repr(line) for line in content.splitlines(keepends=True))
        lines.append("    ),")
    lines.append("}")
    launcher = files["distribution_cli.py"]
    marker = "# EMBEDDED_FILES_INSERTED_HERE"
    if launcher.count(marker) != 1:
        raise ValueError("expected exactly one source insertion marker")
    result = launcher.replace(marker, "\n".join(lines))
    ast.parse(result)
    return result, len(files)


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=root / "c2rust_verifier.py")
    parser.add_argument("--check", action="store_true", help="compare without overwriting")
    args = parser.parse_args()
    source, count = build(root)
    data = source.encode("utf-8")
    if args.check:
        if not args.out.is_file() or args.out.read_bytes() != data:
            parser.exit(1, "Standalone differs from the current source. Rebuild and revalidate.\n")
        print(f"Source/bundle consistency passed: {count} embedded files")
    else:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_bytes(data)
        print(f"Built {args.out.name}: {count} embedded files, {len(data)} bytes")
    print("SHA256:", hashlib.sha256(data).hexdigest())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
