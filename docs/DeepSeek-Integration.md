# DeepSeek integration for C-to-Rust verification

This optional layer proposes correspondences, selects supported relation hypotheses, explains failures and proposes localized edits. The deterministic compiler, LLVM/cvc5 backend, native replay and regression gates decide acceptance. Individual function proofs never establish repository equivalence.

## Configuration

Use Python 3.12, cvc5 1.3.1, Clang, Rust and Cargo. Credentials are read from DEEPSEEK_API_KEY. Set the environment locally without adding credentials to source files, shell scripts, reports or version control. No key is included in this release.

The default is fully offline. Source transmission requires --llm and --authorize-source. The spending budget defaults to zero. All API requests use the official HTTPS endpoint. Redirects are refused. The selected model credential is excluded from compiler/native subprocess environments and rejected if it appears in request content. The CLI supports automatic routing or --model deepseek-flash / --model deepseek-v4-pro. Discovery uses /models and checks the returned effort and context limits. An unavailable model is skipped, never silently substituted with a retired alias.

```sh
python scripts/deepseek_smoke.py --out model-capabilities.json
python scripts/deepseek_smoke.py --out smoke.json --budget 0.10
```

The first command only queries model metadata. The second sends small public JSON smoke prompts to both models. Neither transmits repository source. Use fresh output locations for verification and repair.

## Automatic verification

```sh
python -m automatch.pipeline --project example \
  --c-root /path/to/c --rust-root /path/to/rust-crate --out /path/to/fresh-results \
  --llm --authorize-source --model auto --reasoning-effort high \
  --api-budget-usd 0.50 --max-agent-calls 12 --api-max-tokens 8192 \
  --k 3 --rounds 1 --max-functions 100 --max-checks 120 --timeout 60
```

Omit --llm and --authorize-source for deterministic execution. Missing credentials or authorization preserve offline functionality and produce ai-skipped.json. API failures and budget exhaustion leave explicit unresolved proposals while deterministic candidates continue. Nonzero process exit indicates an incomplete run. Zero exit is not proof that every function passed.

Use --diagnose-unknown --max-diagnoses 2 to request bounded explanations of unresolved checks. Suggestions are recorded in agent-diagnoses.json and never change deterministic verdicts. The diagnosis step shares the same API request and spending limits.

## Automatic repair

Add --repair --repair-max-functions 1 --repair-max-patches 3 to the command above. Repair starts only from a natively replayed candidate discrepancy. The agent receives authorized source regions, the fixed contract and the solver witness. It does not receive random regression vectors, oracle outputs or external held-out fixtures. Model edits are restricted to unique substrings inside identified function bodies, on copied repositories. Signatures, contracts and tests are not editable through this interface.

Acceptance requires scoped proof under the unchanged contract, native regression agreement, passing original Cargo tests and the existing repository recheck. The recheck runs offline so it cannot restart an API budget. Unsupported operations or unresolved gates reject the candidate. A wrong correspondence remains a possible explanation for a candidate difference. Reported accepted repairs remain candidate repairs unless identity is independently adjudicated.

## Transpiler hook

The async automatch.integration.post_translation_verify hook accepts llm, model, authorize_source, api_budget_usd and reasoning_effort, alongside the existing build, contract and repair options. Run it on complete translated crates. Read feedback.json and repair-summary.json rather than assuming success from exit status. The existing verification_cycle callback interface supports bounded translation/verification rounds. A translator response is never itself an accepted repair.

## API behavior and limits

- Automatic routing uses Flash for ordinary matching and Pro for ambiguous matching, diagnosis and repair. Diagnosis and repair request max effort. Manual model selection overrides routing.
- Chat JSON output is parsed locally. Correspondences must use known inventory IDs, valid total argument relations, or an exact source-checked memory/record hypothesis. Unsupported novel contracts are not accepted.
- Read-only tool loops have a fixed allowlist, bounded turns and schema-checked arguments. No model-generated shell command is executed. Thinking history is kept in memory as required for tool calls and is excluded from usage logs.
- Large correspondence contexts use inventory-scoped function retrieval. Oversized requests fail visibly rather than silently dropping source effects. Existing inverted retrieval and call-neighborhood indexing bound repository search.
- Concurrent independent JSON jobs share a semaphore and atomic budget ledger through Client.concurrent_json. The main proof/repair pipeline remains sequential where contracts and acceptance depend on prior outcomes.
- Streaming reconstructs content and tool deltas, requires the final SSE marker and rejects truncated completions. It is available through LLMConfig.stream and Client.chat.
- Client.fim exposes the documented non-thinking /beta/completions endpoint, capped at 4096 output tokens. FIM text is only a proposal. The default repair path uses structured localized edits.
- Client.documentation exposes opt-in Search/Fetch for public documentation. Fetch uses an HTTPS domain allowlist. Search requires separately authorized public text. Documentation results cannot alter proof policy.
- Repeated prompt prefixes permit the provider's automatic context cache. Cache-hit usage is recorded. No disk cache of private prompts or reasoning is created, and no cache-hit rate is promised.
- Every HTTP attempt counts against max_requests, including retries and discovery. Retryable HTTP codes and network failures have bounded backoff. Failed attempts retain a conservative cost reservation because their billing may be unknown.
- Cost estimates use documented peak rates recorded on 11 November 2026. They are upper estimates, not invoices. A UTF-8 input-size bound plus framing reserve and the output limit determine reservations. Provider price changes require updating PRICES before a new run. Spending limits are per client/process. Multi-run evaluations must divide a single authorized total across their clients.

## Outputs and interpretation

summary.json, results.json, verification-coverage.json, diagnoses.json, feedback.json and per-check evidence retain existing meanings. deepseek-usage.json records models, request hashes, status, token/cache usage, timing and conservative cost commitments. It excludes request bodies and credentials. ai-skipped.json explains disabled assistance. Reports distinguish PROVED_SCOPED, DIFFERENT and UNKNOWN. Test agreement is never promoted to proof.

Repair may improve a local observation while leaving repository behavior unresolved. Contract assumptions, alias exclusions, bounded loops, supported IR instructions and native-adapter limitations still apply. Thinking effort or model confidence does not expand the formal backend's supported semantics.

## Reproduction and evaluation

```sh
python -m unittest discover -s tests -v
python scripts/deepseek_kd3_trial.py --c-root /path/to/kd3/c \
  --rust-root /path/to/kd3/rust --check /path/to/retained-native-confirmed-check \
  --out /path/to/fresh-trial --budget 0.50
python scripts/evaluate_deepseek.py --samples /path/to/rust-ortho_samples \
  --baseline-zip /path/to/baseline-v1-source.zip --v07-source /path/to/v07/source \
  --out /path/to/fresh-comparison --budget 0.45
```

The KD3 script intentionally selects an existing witness for reproduction. It is not an unseen discovery trial. The comparison freezes candidate source and uses identical search/check settings for v0.7, baseline v1.0, assisted matching and assisted matching plus repair. Existing samples are development data. No unseen labeled C/Rust dataset is available, so matching precision/recall and independent held-out translation-quality gains cannot be reported. Test outcomes and proof coverage use separate denominators.

## Official specifications checked

- https://api-docs.deepseek.com/api/list-models/
- https://api-docs.deepseek.com/api/create-chat-completion/
- https://api-docs.deepseek.com/guides/thinking_mode/
- https://api-docs.deepseek.com/quick_start/pricing/
- https://api-docs.deepseek.com/guides/fim_completion/
- https://api-docs.deepseek.com/guides/search/

Advanced capabilities with only mocked tests must not be described as live-validated. See the accompanying execution report for the actual model calls and benchmark results.
