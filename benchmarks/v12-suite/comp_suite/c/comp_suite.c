#include <stdint.h>

/*
 * C-to-Rust Verifier v1.2 Compositional Verification Benchmark (comp_suite)
 *
 * Leaf helpers are marked noinline so the compiler preserves call boundaries
 * in LLVM IR, directly testing call-graph scheduling, summary generation,
 * multi-level summary reuse, buggy caller refutation, and unverified callee
 * rejection.
 */

#if defined(__GNUC__) || defined(__clang__)
#define V12_NOINLINE __attribute__((noinline))
#else
#define V12_NOINLINE
#endif

/* Depth 0: Leaf helper 1 */
V12_NOINLINE
int32_t clamp_scalar(int32_t x, int32_t lo, int32_t hi) {
    if (x < lo) return lo;
    if (x > hi) return hi;
    return x;
}

/* Depth 0: Leaf helper 2 */
V12_NOINLINE
uint32_t mix_step(uint32_t x) {
    uint32_t y = (x ^ (x >> 16)) * 0x45d9f3bu;
    return y ^ (y >> 16);
}

/* Depth 0: Leaf helper 3 */
V12_NOINLINE
uint32_t abs_diff(uint32_t a, uint32_t b) {
    uint32_t d = a - b;
    return (a >= b) ? d : (0u - d);
}

/* Depth 1: Calls clamp_scalar twice */
V12_NOINLINE
int32_t normalize_pair(int32_t a, int32_t b, int32_t lo, int32_t hi) {
    int32_t ca = clamp_scalar(a, lo, hi);
    int32_t cb = clamp_scalar(b, lo, hi);
    return (int32_t)((uint32_t)(ca ^ cb) + (uint32_t)(ca & cb));
}

/* Depth 1: Calls mix_step four times (tests 4x summary reuse) */
uint32_t hash_quad(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    uint32_t h1 = mix_step(a);
    uint32_t h2 = mix_step(b);
    uint32_t h3 = mix_step(c);
    uint32_t h4 = mix_step(d);
    return (h1 ^ h2) + (h3 ^ h4);
}

/* Depth 2: Calls normalize_pair and abs_diff (transitive composition) */
uint32_t manhattan_clamped(int32_t a, int32_t b, int32_t lo, int32_t hi) {
    int32_t norm = normalize_pair(a, b, lo, hi);
    uint32_t diff = abs_diff((uint32_t)a, (uint32_t)b);
    return (uint32_t)norm ^ diff;
}

/* Depth 2 diamond: Calls clamp_scalar, abs_diff, and mix_step */
uint32_t score_window(int32_t x, int32_t y, int32_t lo, int32_t hi) {
    int32_t cx = clamp_scalar(x, lo, hi);
    int32_t cy = clamp_scalar(y, lo, hi);
    uint32_t d = abs_diff((uint32_t)cx, (uint32_t)cy);
    return mix_step(d) ^ mix_step((uint32_t)cx);
}

/* Negative (EXPECTED_DIFFERENT): Calls verified clamp_scalar, buggy Rust caller */
int32_t caller_buggy_combine(int32_t x, int32_t y, int32_t lo, int32_t hi, int32_t bias) {
    int32_t cx = clamp_scalar(x, lo, hi);
    int32_t cy = clamp_scalar(y, lo, hi);
    return (int32_t)((uint32_t)cx + (uint32_t)cy + (uint32_t)bias);
}

/* Unverified helper (EXPECTED_UNKNOWN): unbounded Collatz loop */
V12_NOINLINE
uint64_t unverified_oracle(uint64_t x) {
    uint64_t steps = 0;
    while (x > 1) {
        if (x & 1u) {
            x = 3u * x + 1u;
        } else {
            x >>= 1;
        }
        steps++;
    }
    return steps;
}

/* Negative (EXPECTED_UNKNOWN): Depends on unverified_oracle */
uint64_t caller_unverified_dep(uint64_t x, uint64_t y) {
    return unverified_oracle(x) + y;
}
