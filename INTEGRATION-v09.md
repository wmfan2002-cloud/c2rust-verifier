# Integrating verifier 0.9 after translation

Use the standalone Python file as a subprocess, or import the readable source hook. The verifier does not require provenance or function pairs from the transpiler. Keep the original C and a complete translated Rust crate, including its build files and local dependencies.

## Standalone hook

```python
import json
from pathlib import Path
import subprocess
import sys
from uuid import uuid4

output = Path("verification-evidence") / uuid4().hex
run = subprocess.run([
    sys.executable, "c2rust_verifier.py",
    "--project", "my-project",
    "--c-root", str(c_directory),
    "--rust-root", str(rust_directory),
    "--out", str(output),
    "--timeout", "60", "--max-functions", "100", "--max-checks", "120",
], check=False)
if run.returncode != 0:
    raise RuntimeError(f"Verification did not complete: {output}")
feedback = json.loads((output / "verification/transpiler-feedback.json").read_text())
coverage = json.loads((output / "verification/verification-coverage.json").read_text())
# Store feedback with this translation; inspect each candidate and contract.
# A completed run never authorizes whole-project equivalence.
```

Add the original Cargo feature/profile selection and C build configuration to this invocation. Use `--prepare-build` only when executing the original project's build rules is appropriate. Use `--fetch-dependencies` when the local Cargo cache is empty. Subsequent verification builds are offline. Each invocation requires a fresh evidence directory outside both input trees.

## Async source API

```python
from automatch.integration import post_translation_verify

result = await post_translation_verify(
    c_root=c_directory, rust_root=rust_directory,
    out=fresh_evidence_directory, project="my-project",
    timeout_s=1800, check_timeout_s=60,
    max_functions=100, max_checks=120,
    cargo_features=("my-feature",),
    repair=False,
)
```

This hook returns structured run state and a feedback path. `can_accept_verified` remains false because candidate checks do not close caller, correspondence, or whole-phase obligations. Inputs such as transpiler names and phase targets are metadata only.

## Feedback and correction cycle

1. Run the translator, preserving complete project context and its source revision.
2. Run the verifier; retain every UNKNOWN and the failed compiler/solver log.
3. Read the source spans, candidate argument relation, observation contract, diagnosis and replayed witness from `transpiler-feedback.json`.
4. Resolve a build/configuration problem before interpreting it as a semantic defect. Treat a replayed difference as a candidate issue until correspondence and domain are justified.
5. For a correction, create a new Rust snapshot and rerun verification and the original test suite. Preserve previous proof contracts. Never make tests easier to accept a patch.

`automatch.feedback.verification_cycle` accepts async translation, verification, and proposal callbacks with a bounded number of rounds. The application supplies the actual transpiler API; this release has a tested generic hook, not a deployed modification to every transpiler.

## Optional automatic patch trial

Add `--repair --repair-max-functions 1 --repair-max-patches 6` to the standalone command. The system tries small Rust literals/operators after a confirmed native replay. It freezes extra C-native oracle vectors before patch search, proves the patch under the unchanged contract, runs Cargo tests in a separate source copy, checks proof hashes, and repeats candidate verification to preserve prior proofs. An accepted copy is listed by `repaired_rust_root` in `repair-summary.json`. Original files remain unchanged.

This is a bounded repair search, not a general repair agent. It can fail to propose the correct patch. It may also reject a C-equivalent patch that conflicts with the crate's existing tests, as the rectangle case in the report demonstrates. The extra C-oracle inputs are independent of solver witnesses but share the observation adapter; the original crate tests provide a different test mechanism. An independent unseen repository test suite remains future evaluation work.

## Metrics to collect per translation revision

Store source and toolchain hashes, build success, project test success, actual assertion counts when instrumented, test-case counts separately, extracted C inventory size, scoped proof count and contracts, reviewed counterpart count, candidate differences, confirmed defects, accepted repairs, rejected patches, regressions, wall time and timeouts. Test coverage needs a coverage tool and cannot be inferred from proof counts. Compare translation-only with translation plus feedback on the same inputs and budgets. The current real corpus has zero accepted repairs, so no translation-quality gain is claimed.

## Status handling

- `PROVED_SCOPED`: a particular candidate relation satisfies the recorded modeled contract.
- `DIFFERENT`: a counterexample was replayed; incorrect correspondence or input relation is still possible.
- `UNKNOWN`: unsupported behavior, unsafe/unestablished contract, missing build context, solver/resource limits, or invalid evidence.

Function-level summaries use `PROVED_SCOPED_CANDIDATE` and `CANDIDATE_DIFFERENCES`. Read the individual attempts, not only the summary label. Diagnostics distinguish build/configuration, incompatible relations, unsupported features, safety/termination, resource limits, replayed differences and invalid evidence. Whole-repository equivalence stays UNKNOWN.
