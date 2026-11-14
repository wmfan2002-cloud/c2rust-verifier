# DeepSeek integration execution report

11 November 2026

The official DeepSeek integration is implemented and exercised with live model requests. The results support a validated local repair, but do not establish a general matching-accuracy or repository-equivalence improvement. No unseen labeled repositories were available.

## Implemented behavior

Official model discovery, automatic/manual routing, thinking effort, schema-checked JSON proposals, bounded read-only tool loops, inventory-scoped retrieval, retry/timeout handling, streaming assembly, concurrent independent requests, usage accounting and spending limits are implemented. Optional FIM and public Search/Fetch adapters are available. Matching and repair continue through the existing deterministic compilation, LLVM/cvc5 and native validation gates. Missing authorization or credentials preserve offline execution. Native child processes exclude the model credential.

Live validation covers model discovery, both model names, thinking-mode JSON, ordinary correspondence proposals and review, tool-assisted diagnosis, and model-generated localized repair. Streaming, concurrent transport, FIM, documentation adapters, rate limits, timeouts and malformed-response behavior have mocked tests. Their live reliability has not been established by these runs. Large-context inventory retrieval is implemented but not benchmarked at repository scale.

## Matched-budget development comparison

Three supplied repositories contribute 52 inventoried C functions. All arms use k=3, one round, two argument permutations, at most 30 functions and 24 checks per project, 20-second check timeouts and memory bound 1. Projects are chtrie, kd3 and lib2bit. v0.7 and the pre-integration v1.0 source were retained separately. This is a small development-set experiment, not the full 337-function corpus or an independent held-out evaluation.

| Arm | Pre-repair scoped candidate proofs | Functions without scoped proof | API peak-cost estimate | Sum of project wall times |
| --- | --- | --- | --- | --- |
| Archived v0.7 | 0/52 (0.00%) | 52/52 | $0.000000 | 9.1 s |
| A - existing v1.0 offline | 7/52 (13.46%) | 45/52 | $0.000000 | 163.5 s |
| B - assisted matching/contracts | 7/52 (13.46%) | 45/52 | $0.079483 | 387.9 s |
| C - assisted matching and repair | 7/52 (13.46%) | 45/52 | $0.095012 | 550.4 s |

Functions with candidate differences are included among functions without a scoped proof. A candidate difference is not automatically a confirmed translation defect. Project wall times overlap because two evaluation workers run concurrently. Test-suite pass rates and solver proof coverage are distinct metrics.

Assisted matching did not increase proof coverage in this experiment. All original input-hash comparisons and process exit codes are retained. The v0.7 versus v1.0 difference comes from the existing verifier upgrade and must not be attributed to DeepSeek.

## Repair attribution

The C arm accepted one KD3 candidate repair, but the API spending budget was exhausted before model patch generation. The accepted patch came from the deterministic NaN-comparison fallback. The repository recheck increased KD3 from 5 to 6 functions with scoped candidate proofs. This is not evidence that DeepSeek caused that coverage increase. The separate offline repair control uses the same settings to test this attribution.

Offline control accepted candidate repairs: 1.

A separate targeted live trial selected the retained KD3 witness for reproduction, retrieved/ranked the Rust candidates, selected a checked logical-state relation, and reproduced DIFFERENT with native confirmation. DeepSeek Pro then proposed a localized repair that the verifier accepted. This is a component-level development reproduction, not blind defect discovery.

```rust
// Before
self.max >= other.min && self.min <= other.max
// DeepSeek proposal accepted by verification
!(self.min > other.max || self.max < other.min)
```

The expressions differ when comparisons involve NaNs. Acceptance required PROVED_SCOPED under the unchanged observation contract, matching C-native regression observations and all 72 cases in the repair gate's cargo test --all-targets run. A separate native adapter suite subsequently improved from 165/300 to 300/300 agreement with C. Those inputs were withheld from DeepSeek, but were designed after the NaN defect was known. This is regression evidence and cannot replace unseen paper evaluation data. Original C and Rust source trees remained unchanged.

The first exploratory matching trial proposed a scalar-style argument list for a record interface and correctly remained UNKNOWN. Validation was tightened to require a supplied checked memory-state relation. The later trial selected logical_state and reproduced the discrepancy. Both trials are retained. Diagnosis text is labeled an unverified suggestion, even when a subsequent patch passes proof gates.

## Tests and reproducibility

### regression-accepted.log

```text

----------------------------------------------------------------------
Ran 297 tests in 490.890s

OK
```

### api-final-tests.log

```text

----------------------------------------------------------------------
Ran 17 tests in 2.803s

OK
```

### api-pipeline-tests.log

```text

----------------------------------------------------------------------
Ran 2 tests in 4.542s

OK
```

### distribution-compatibility.log

```text

----------------------------------------------------------------------
Ran 4 tests in 4.250s

OK
```

The standalone Python launcher was also exercised end to end on the structural example. The original evaluation-environment run failed because cvc5 was missing. Subsequent tests used the existing cvc5 1.3.1 environment. A launcher compatibility test exposed missing defaults for old callers and was fixed. Incomplete or superseded runs remain labeled separately and are excluded from headline results.

## Cost and evidence limits

Recorded usage and conservative reservations across smoke, exploratory, targeted and comparison runs total $0.506729. The authorized ceiling was $2. Rates use the documented peak schedule. This amount is not an invoice, and failed/in-flight attempts may retain upper reservations. No model key is stored in the source or evidence bundle.

No held-out matching precision, recall, false-match rate, or paper-scale translation-quality gain is reported. FIM, documentation research, concurrency and streaming are optional transports and are not evidence of stronger proofs. The LLVM/cvc5 feature restrictions, source-level mapping uncertainty, bounded contracts and incomplete repository coverage remain. No full Linux evaluation was run for this integration.

## How to run

See source/DEEPSEEK-v1.md for environment setup, verification/repair commands, the transpiler hook, model discovery, API limits and evaluation instructions. The standalone c2rust_verifier_v1_deepseek.py accepts the same verification flags. A solver and native toolchains are required. The ZIP contains complete implementation source, the standalone launcher and selected inspectable evidence. Full supplied datasets and build products are not duplicated.

Official specifications consulted: https://api-docs.deepseek.com/api/list-models/ , https://api-docs.deepseek.com/api/create-chat-completion/ , https://api-docs.deepseek.com/guides/thinking_mode/ , https://api-docs.deepseek.com/quick_start/pricing/ , https://api-docs.deepseek.com/guides/fim_completion/ , https://api-docs.deepseek.com/guides/search/ .
