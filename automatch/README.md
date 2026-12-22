# `automatch` Package (v2.1)

Core Python package powering C2Rust Equivalence Verifier v2.1: repository-level differential fuzzing, Rust LLVM Ochiai SBFL localization, fail-closed executable ASan/UBSan C-oracle unit-test adjudication, dependency-coupled repair, and `cvc5`-backed bounded/compositional SMT verification.

## Quick Start

Requires Python 3.11+ (3.12 tested), Clang (`llvm-profdata`, `llvm-cov`, ASan/UBSan), Rust/Cargo, and `cvc5==1.3.1`.

```sh
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install -e '.[families]'

# Formal SMT verification with v1.5+ parallel/cache/adaptive-timeout stack
python -m automatch.pipeline \
  --project example \
  --c-root /path/to/c \
  --rust-root /path/to/crate-with-Cargo-toml \
  --out /path/to/fresh-results \
  --jobs 4 --proof-cache --adaptive-timeout \
  --compositional --advanced-memory --pbt-prefilter \
  --unbounded-induction
```

## Key Submodules

- **Fuzzing, Localization & Repair**: `diff_fuzz.py`, `fuzz_corpus.py`, `fuzz_localize.py`, `test_adjudicator.py`, `fuzz_repair.py`, `vendor/sancov_fuzzer.c`.
- **Formal SMT & Contracts**: `pipeline.py`, `verify.py`, `contracts.py`, `memory.py`, `buffer.py`, `records.py`, `heap_graph.py`, `string_contracts.py`, `ownership_contracts.py`, `io_contracts.py`, `compositional.py`, `unbounded_proof.py`.
- **Performance & Tooling**: `parallel.py`, `proof_cache.py`, `adaptive_timeout.py`, `cbuild.py`, `crate.py`, `llm.py`, `deepseek.py`.

See [`../README.md`](../README.md) and [`../docs/Architecture.md`](../docs/Architecture.md) for full architecture, evaluation results, and soundness guarantees.
