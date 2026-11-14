# C2Rust Verifier

Version 1.0 submission edition, 14 November 2026.

Independent C/Rust correspondence proposals and scoped equivalence verification using original source, complete Rust crates, LLVM and cvc5. Optional DeepSeek assistance supports matching, diagnosis and isolated repairs. PROVED_SCOPED, DIFFERENT and UNKNOWN remain distinct. Individual function proofs do not establish repository equivalence.

## Downloads and documentation

- [Report and worked KD3 walkthrough (PDF)](docs/Verifier-Report.pdf)
- [Execution results and limitations](docs/Verifier-Report.md)
- [Configuration, verification, repair and transpiler integration](docs/DeepSeek-Integration.md)
- [Standalone Python verifier](c2rust_verifier.py)
- [Complete submission and evidence archive](https://github.com/wmfan2002-cloud/c2rust-verifier/releases/tag/v1.0-submission-20261114)

## Setup and offline verification

Requires Python 3.11+ (3.12 tested), cvc5 1.3.1, Clang and Rust/Cargo. Populate Cargo's dependency cache before offline builds.

```sh
python3.12 -m venv .venv
.venv/bin/python -m pip install cvc5==1.3.1
.venv/bin/python c2rust_verifier.py --check-env
.venv/bin/python c2rust_verifier.py --project example \
  --c-root /path/to/c --rust-root /path/to/rust-crate \
  --out /path/to/fresh-results --max-checks 120 --timeout 60
```

Use a new output directory outside both input trees. Supply the complete crate, its modules, dependencies and build configuration.

## Optional assisted verification and repair

Set DEEPSEEK_API_KEY locally. Add `--llm --authorize-source --model auto --api-budget-usd 0.50` to enable bounded source transmission. Add `--repair --repair-max-functions 1 --repair-max-patches 3` for isolated repair proposals checked by the existing proof, native replay and regression gates. Missing credentials or authorization preserve deterministic operation. API suggestions never establish proofs.

## Recorded evaluation

- 297 regression tests passed on macOS.
- All 12 matched-budget comparison runs completed with original inputs preserved.
- Assisted matching retained 7/52 scoped candidate proofs, with no improvement over the existing v1.0 baseline in this development comparison.
- Repair raised the combined count to 8/52, but the offline repair control achieved the same gain. That increase cannot be attributed to DeepSeek.
- A separate live DeepSeek-generated KD3 patch passed scoped verification and improved a post-discovery native regression suite from 165/300 to 300/300 agreement.
- No unseen labeled matching dataset or new Linux validation was available. Repository equivalence remains UNKNOWN.

These results describe the retained runs, not a newly rerun full paper evaluation. Full evidence is attached to the release. Review copies normalize local workspace paths; see [submission notes](docs/Submission-Notes.txt).

## Reproduce checks

```sh
.venv/bin/python -m unittest discover -s tests -v
.venv/bin/python scripts/build_distribution.py --out c2rust_verifier.py --check
```

The [v0.7 documentation](docs/v0.7/README.md) and pre-existing evidence are historical. Use the v1.0 report for the current submission.
