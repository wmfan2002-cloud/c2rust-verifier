# Implementation and project integration

The verifier receives original C and translated Rust source trees. It does not
require function pairs or provenance from the transpiler. Candidate discovery
proposes hypotheses; the build and verification stages establish only the
recorded candidate contract. Intended correspondence and caller contract
satisfaction remain separate obligations.

## Implementation map

| Module | Responsibility |
|---|---|
| `automatch/pipeline.py` | Source snapshots, inventories, search budgets, typed preflight, DAG-wave scheduling (`--jobs N`), optional fuzzing-first stage, proof caching, and coverage |
| `automatch/extract.py` | Clang C extraction and conservative Rust source scanning |
| `automatch/correspondence.py` | Indexed retrieval using types, multiplicity, normalized operations/constants and bounded call neighborhoods |
| `automatch/contracts.py`, `string_contracts.py`, `ownership_contracts.py`, `io_contracts.py` | Scalar, C-string/byte-slice, bounded `Box`/heap ownership (`check_no_heap_leak=True`), and deterministic `Cursor` stream-I/O contracts |
| `automatch/memory.py`, `buffer.py`, `records.py`, `heap_graph.py` | Typed region relations, logical-record bijections, aliasing/nullability, and bounded heap-graph reasoning |
| `automatch/compositional.py`, `unbounded_proof.py` | Memory-aware verified function summaries, transitive invalidation, `QF_ABV` unbounded loop induction, and Verus obligation scaffold export |
| `automatch/parallel.py`, `proof_cache.py`, `adaptive_timeout.py` | Call-graph DAG-wave parallelization, SHA-256 content-addressed persistent proof cache, and complexity-aware adaptive SMT timeout planning |
| `automatch/diff_fuzz.py`, `fuzz_corpus.py`, `fuzz_repair.py` | SanitizerCoverage + ASan/UBSan C-oracle differential fuzzing, SHA-256 frozen corpora with exact `llvm-cov` coverage, and 3-gate offline/DeepSeek repair |
| `automatch/cbuild.py`, `link_c.py` | Supported compilation-database settings and separately compiled C units |
| `automatch/crate.py` | Selected complete Cargo library crate, features, dependencies, locked shared `CARGO_TARGET_DIR`, and module-local adapter |
| `automatch/verify.py` | Fixed adapters, compiler invocation, isolated workers and evidence validation |
| `automatch/vendor/` | Restricted LLVM execution (incremental `cvc5` `pre` stack, bounded UNSAT path pruning, bounded `realloc` & same-alloc pointer subtraction), PBT pre-filter, `sancov_fuzzer.c`, and native replay |
| `automatch/diagnostics.py`, `rustc_repair.py`, `repair.py` | Failure categories, function-level coverage, span-scoped `rustc` diagnostic fixing, and counterexample-guided iterative repair |
| `automatch/integration.py` | Asynchronous post-translation entry point and conservative phase status |
| `distribution_cli.py` | Standalone launcher template (`c2rust_verifier.py`), environment checks and automated acceptance checks |

## Integrate after translation

Run the standalone file using the same Python environment that has cvc5
installed. Resolve all paths and use a new output directory outside both input
trees. Check the process status and saved run status separately from candidate
verification results.

```python
import json
from pathlib import Path
import subprocess
import sys

verifier = Path("/path/to/c2rust_verifier.py")
c_root = Path("/path/to/original-c")
rust_root = Path("/path/to/translated-library-crate")
evidence = Path("/path/to/new-evidence-directory")
completed = subprocess.run([
    sys.executable, str(verifier),
    "--project", "my-project",
    "--c-root", str(c_root), "--rust-root", str(rust_root),
    "--out", str(evidence),
    "--memory-max-elements", "3", "--loop-bound", "16",
    "--timeout", "60",
], check=False)
if completed.returncode != 0:
    raise RuntimeError(f"Verifier run failed: exit {completed.returncode}")
run = json.loads((evidence / "results.json").read_text())
candidates = json.loads((evidence / "verification/results.json").read_text())
coverage = json.loads((evidence / "verification/verification-coverage.json").read_text())
print(run["run_status"], coverage)
# Inspect each candidate's observation_contract, assumptions and replay evidence.
# A completed run or scoped candidate proof cannot certify the repository.
```

Source integrations may call the asynchronous
`automatch.integration.post_translation_verify` entry point. Its signature and
docstring define the current parameters. Build roots, Cargo options, C settings,
memory bounds, linking mode and record-contract inference can be passed through.
The returned `can_accept_verified` flag remains false: the integration does not
certify an entire translation phase.

## Reading results

`PROVED_SCOPED_CANDIDATE` is a function-level aggregate; successful attempts
contain `verification.status = PROVED_SCOPED`. The saved observation contract
defines the input and final-state domain. `CANDIDATE_DIFFERENCES` requires
diagnosis of the candidate identity, argument/field relation and translation.
`UNKNOWN` retains build problems, unsupported behavior, safety/termination
failures, resource limits or invalid evidence. A difference must replay through
the native compiled artifacts before it is accepted.

Retain `verification/results.json`, `verification/verification-coverage.json`,
`verification/function-coverage.csv`, `verification/diagnoses.json`, contracts,
source/build hashes and per-check solver/native replay artifacts. Coverage
denominators include unproved inventory functions. Inventory completeness is
unestablished, and test coverage is a separate metric.

Optional coverage input is a JSON list of `{file, start_line, end_line, count}`
records. Zero-count regions receive search priority; this does not prove their
callers or discharge a whole uncovered path. Optional model assistance proposes
untrusted candidates. Set credentials only in the environment; none are needed
for the default source-analysis pipeline.

## Reproduction

The repository includes fixture sources and the release's sanitized MacBook
evidence. Personal paths in the evidence are replaced by placeholders. Embedded
raw artifact hashes identify the original unredacted artifacts; `MANIFEST.json`
hashes the actual submitted files. Native binaries are not bundled. Rebuild them
with the recorded toolchains and rerun the supplied commands. External repository
datasets are supplied separately with `--dataset-root`.

See [Verifier-Report.pdf](Verifier-Report.pdf) for measured results, exact bounds,
trusted components and limitations.
