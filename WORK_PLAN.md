# v0.9 implementation and evidence ledger

Baseline: v0.8 executable SHA256 5d43f3c5f3578063a2cb388c60bccb795d4117ef2a7744698521252e86df86dc.
Targets are acceptance criteria, not claimed results. Preserve UNKNOWN and original samples.

1. Build closure: C symbol provider indexing/link recovery, generated-file preparation, Cargo dependency preflight, safe external Rust observation adapters.
2. Checked finite interface contracts: enums, Result/Option, Unicode-byte mapping, interval restrictions with explicit scope; expand bounded state features only with sound tests.
3. Matching: type/result-normalized retrieval, ranked hypotheses; separately audited reference labels and precision/recall with unknown labels excluded and counts exposed.
4. Repair: counterexample-driven candidate changes on copies, frozen relation/contracts, proof and held-out/regression gates, no original mutations.
5. Pipeline feedback and diagnosis, bounded caching and resources.
6. Multi-repository controlled evaluation, macOS evidence and Linux CI/runner where available; report unmet targets explicitly.
