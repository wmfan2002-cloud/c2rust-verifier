# Structural correspondence fixture

This is a new synthetic regression case, not a result from the supplied project corpus.

- C `pack_words(high,low)` corresponds to Rust `combine(remainder,leading)` with reordered arguments and an extra private helper `elevate`.
- C `rotate_byte(value)` corresponds to Rust `byte_cycle(bits)` despite changed names and implementation.
- Rust `changed_upper_bit` deliberately omits a high-bit operation from C `flip_upper_bit`.

No mapping/adapters are supplied to the pipeline. This fixture exercises retrieval, permutation search, compilation, symbolic solving and native model replay. Multiple candidate comparisons can be different without proving that each is a translation defect.
