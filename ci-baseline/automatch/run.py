"""Compatibility entry point for the integrated matching/verification pipeline.
The earlier plan-only implementation has been replaced; use --help for options.
"""
from .pipeline import main
if __name__ == '__main__':
    raise SystemExit(main())
