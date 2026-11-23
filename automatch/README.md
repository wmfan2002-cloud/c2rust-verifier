# Automatic C-to-Rust correspondence and verification 0.8

The pipeline discovers C and Rust functions independently, proposes typed correspondences and checks supported compiled behavior. Proposed function, argument and field relations are hypotheses. Optional LLM proposals do not determine equivalence.

## Supported contracts

- Integer/Boolean scalar returns, including checked explicit input ranges and bounded control flow.
- Plain C `char` input/return object bits matched to explicit Rust `u8`/`i8`; every eight-bit representation is checked under actual C build signedness.
- Bounded typed memory regions and supported slices, with final memory observations and explicit disjointness/extent assumptions.
- Flat integer record state, and returned records containing one to eight fixed-width integer/Boolean fields. Complete field bijections allow renaming and reordering without comparing padding.
- Supported free functions and receiver-free static functions in plain inherent Rust implementations, compiled within the original Cargo module context.
- Supported bounded stack allocations, modern LLVM stack-lifetime markers and linked C translation units when the original build context is supplied.

Unsupported contracts and behavior remain `UNKNOWN`. This is a restricted LLVM interpreter/SMT backend, not a complete LLVM or Rust semantics implementation. Compiler optimization, adapters, the IR executor, solver and native ABI are trusted; no independently checked proof certificate is produced.

## Run from the source root

Python 3.11+, Clang, Rust/Cargo and cvc5 1.3.1 are required. Python 3.12 and macOS arm64 were tested in this release.

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -e '.[solver]'
python -m automatch.pipeline \
  --project example --c-root /path/to/c \
  --rust-root /path/to/crate-with-Cargo-toml \
  --out /path/to/fresh-results
```

Source trees are snapshotted. Preserve modules, dependencies, features and selected profiles using the Cargo options shown by `--help`. Cargo runs offline; declared dependencies must be cached. Use `--compile-commands` for the original C compilation database, repeatable `--c-flag` options when appropriate, and the supported `--c-link-mode` setting. Unsupported workspace layouts, inactive modules and missing symbols remain explicit failures.

`--coverage` accepts measured zero-count regions in the form `[{"file":"relative.c","start_line":1,"end_line":8,"count":0}]`. Regions only prioritize work; they do not prove caller obligations. `--provenance` accepts optional source-hash-bound hints but is not required for matching. `--max-functions`, `--max-checks`, `--k`, `--rounds`, `--permutations`, `--timeout` and extent/loop bounds control work. Per-check limits are not a total process deadline.

## Results and integration

- `PROVED_SCOPED_CANDIDATE`: at least one proposed relation satisfies its recorded contract. Intended translation identity and whole-repository equivalence are not established.
- `CANDIDATE_DIFFERENCES`: one or more proposed relations has a replayed behavioral difference. Review the correspondence, argument/field relation and intended specification before calling it a translation defect.
- `UNKNOWN`: no supported proof is established under the recorded build/search/solver configuration.

Results include inventories with exact spans and source hashes, `summary.json`, `results.json`, `verification-coverage.json`, `diagnoses.json`, source snapshots and per-check compiler/LLVM/SMT/native evidence. Unsupported functions and budget exclusions remain in the inventory denominator. Function-level proof coverage, test coverage and structural correspondence coverage are separate metrics.

`automatch.integration.post_translation_verify` supplies an asynchronous post-translation hook. Run it after a stable source snapshot, inspect individual contracts/witnesses, and re-run after a reviewed change. Whole-phase acceptance remains false. Successful process completion does not mean repository equivalence.

## Known limits from the local evaluation

The eleven supplied repositories yielded 3 scoped candidate proofs among 337 inventoried C functions; 334 remain unverified. The inventory is not claimed complete. Build/link failures and pointer/state contracts dominate the unresolved cases. A returned-record adapter currently requires unsafe exports/writes and is rejected by crates with `#![forbid(unsafe_code)]`; restrictions are preserved and the result remains UNKNOWN. An external adapter is future work.

Heap ownership/aliasing, nested pointer graphs, general receivers, global state, I/O and unsupported IR operations remain unresolved. Proofs are scoped to the compiled target, configuration, recorded input/state relation and checked termination bound.

## Optional model assistance and testing

`--llm` sends selected source to the configured compatible HTTPS provider. Credentials are read from the environment (default `DEEPSEEK_API_KEY`) and are not saved. Use `--base-url`, `--model` and `--api-key-env` to select a provider. Offline matching and all reported release tests need no API key. Review roles using the same model are not statistically independent.

```sh
python -m unittest discover -s tests -v
python scripts/build_distribution.py --out /path/to/c2rust_verifier.py
```

The self-contained distribution embeds the readable Python modules, regression tests and examples. Its release README provides evaluated commands, the measured uncovered-code demonstration and paper-metric limitations.
