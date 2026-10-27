# Repository publication validation

The standalone verifier was run again from the prepared Git checkout on
27 October 2026 on the MacBook. All 184 regression tests and all seven automation
acceptance checks passed. The executable is byte-identical to the report's
version 0.7.0 artifact. `tools/build_standalone.py --check` also reproduced its
77 embedded source files exactly. No live model provider was used.

`results.json` and `results.txt` contain the complete self-test summary;
`regression.json` and `regression.log` record the test run. Personal paths have
been replaced by portable placeholders. These checks do not establish whole
repository equivalence; the saved result remains UNKNOWN at that level.
