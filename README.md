# C2Rust Equivalence Verifier v2.1

**Development build 2.1.0.dev1** · Luqman Arshad

The verifier matches C functions to Rust candidates in a Cargo crate, infers observation contracts, and checks supported behavior with SMT solvers. A match is a hypothesis. Each successful result applies to the recorded inputs, observable effects, bounds, and build configuration.

## Verification architecture

[![C and Rust candidates share a relational contract. Proof checks yield scoped equivalence, a counterexample or an unresolved result.](docs/architecture-v2.1.svg)](docs/architecture-v2.1.svg)

## Run the included example

Use Python 3.11 or newer, Clang, Rust and Cargo. Run these commands from the repository root. Only run builds for source trees you trust. No model API key is needed.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install '.[families]'
python c2rust_verifier.py --check-env
python c2rust_verifier.py --project crate-example \
  --c-root examples/crate-context/c --rust-root examples/crate-context/rust \
  --cargo-manifest Cargo.toml --cargo-profile release \
  --max-functions 0 --max-checks 12 --timeout 90 --out verification-output
```

For another project, replace both source roots and choose a fresh output directory. The manifest path is relative to the Rust root. Use `--help` to review coverage input, explicit contracts, build settings and solver budgets.

## Read the results

Start with `verification/summary.json`, then inspect the candidate mapping and observation contract in `verification/results.json`. Individual checks are under `verification/checks/`.

- **PROVED_SCOPED** covers the specified pair under its recorded assumptions. Check loop limits and memory layout before reusing a result.
- **DIFFERENT** requires review of the pairing, input domain and witness before attributing a defect to a translation.
- **UNKNOWN** means an obligation remains open. A passing native test or fuzzing run provides no formal proof.

## Research snapshot

The [metrics](RELEASE_METRICS.json) record **199 of 471 C functions** with scoped proofs across a 24-repository inventory. Original Rust snapshots account for 96/245 and development or repair snapshots for 103/226. Of the 199, 137 have only block-repeat-bounded proofs. No whole-repository equivalence is claimed. These are local research results. The example above does not reproduce the private benchmark campaign.

## Development

The [Python distribution](c2rust_verifier.py) embeds the source modules. Edit [automatch](automatch/) and [the launcher](distribution_cli.py), then rebuild and check the package.

```sh
python scripts/build_distribution.py --out c2rust_verifier.py
python scripts/build_distribution.py --out c2rust_verifier.py --check
python -m unittest discover -s tests
```

Some research tests require external snapshots. [Changelog](CHANGELOG.md) records implementation changes. Earlier reports in [docs](docs/) and [archived evidence](evidence/) describe their own versions.
