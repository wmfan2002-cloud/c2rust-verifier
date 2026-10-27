# Automatic correspondence and scoped verification

Version 0.7.0. For setup, supported contract families, exact bounds, examples and
recorded results, see the [repository README](../README.md) and
[technical report](../docs/Verifier-Report.pdf). The
[implementation and integration guide](../docs/Architecture.md) maps source
modules and describes how to use the verifier after a transpiler finishes.

## Source-package command

After installing the source package and cvc5, run:

```sh
python -m automatch.pipeline --project my-project \
  --c-root /path/to/original-c --rust-root /path/to/complete-rust-crate \
  --out /path/to/new-results --memory-max-elements 3 --loop-bound 16
```

Use a new output directory outside both source trees. This source command writes
its summary, results, coverage and diagnoses directly into the output directory;
the standalone launcher places pipeline artifacts in its `verification/` child.
A successful exit means the run completed, not that the repository is equivalent.

## Optional model assistance

Offline source analysis is the default and requires no model key. Optional
`--llm` assistance sends selected source snippets to the configured provider and
retains its proposals as untrusted matching hypotheses. Set `DEEPSEEK_API_KEY` in
the environment, or select another environment-variable name with `--api-key-env`.
Use `--base-url` for a compatible HTTPS endpoint. Do not store credentials in
source or JSON configuration. No live model provider was used in the recorded
release evaluation.

See `integration.py` for the asynchronous `post_translation_verify` signature.
The hook preserves UNKNOWN and keeps whole-phase acceptance disabled.
