#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>

/* 1. Alias-aware pointer-mutating leaf (noinline -> SMT memory summary template) */
__attribute__((noinline))
uint32_t mix_pair(uint32_t *a, uint32_t *b, int32_t k) {
    uint32_t av = *a;
    uint32_t bv = *b;
    uint32_t ku = (uint32_t)k;
    *a = av + bv + ku;
    *b = (*b) + 1u;
    return (*a) ^ (*b);
}

/* 2. Depth-1 compositional caller reusing mix_pair across disjoint & aliased calls */
__attribute__((noinline))
uint32_t double_mix(uint32_t *x, uint32_t *y, int32_t k) {
    uint32_t r1 = mix_pair(x, y, k);
    uint32_t r2 = mix_pair(x, y, (int32_t)((uint32_t)k + 2u));
    return r1 + r2;
}

/* 3. Depth-2 compositional caller reusing double_mix and mix_pair */
uint32_t triple_mix(uint32_t *x, uint32_t *y, int32_t k) {
    uint32_t r1 = double_mix(x, y, k);
    uint32_t r2 = mix_pair(x, y, (int32_t)((uint32_t)k + 5u));
    return r1 ^ r2;
}

/* 4. Compositional caller with divergence bug in Rust */
uint32_t double_mix_bug(uint32_t *x, uint32_t *y, int32_t k) {
    uint32_t r1 = mix_pair(x, y, k);
    uint32_t r2 = mix_pair(x, y, (int32_t)((uint32_t)k + 9u));
    return r1 + r2 + 1u;
}

/* 5. Disjoint-only helper (Rust uses &mut u32, &mut u32) */
__attribute__((noinline))
uint32_t disjoint_only_helper(uint32_t *a, uint32_t *b) {
    *a = *a + 3u;
    *b = *b + 5u;
    return *a + *b;
}

/* 6. SOUNDNESS NEGATIVE: calls disjoint_only_helper with aliased pointers (p, p) */
uint32_t caller_aliased_violation(uint32_t *p) {
    return disjoint_only_helper(p, p);
}

/* 7. Non-null helper (Rust uses &u32) */
__attribute__((noinline))
uint32_t nonnull_read_helper(const uint32_t *p) {
    return *p + 17u;
}

/* 8. SOUNDNESS NEGATIVE: calls nonnull_read_helper with unchecked nullable pointer */
uint32_t caller_null_violation(const uint32_t *p) {
    return nonnull_read_helper(p) + 99u;
}

/* 9. Heap allocation + write + read + free roundtrip */
uint32_t heap_roundtrip_ok(uint32_t x) {
    uint32_t *p = (uint32_t *)malloc(sizeof(uint32_t));
    if (!p) return 0u;
    *p = x ^ 0x55AAu;
    uint32_t v = *p + 7u;
    free(p);
    return v;
}

/* 10. MEMORY-SAFETY NEGATIVE: use-after-free */
uint32_t heap_uaf_bug(uint32_t x) {
    uint32_t *p = (uint32_t *)malloc(sizeof(uint32_t));
    if (!p) return 0u;
    *p = x + 3u;
    free(p);
    return *p;
}

/* 11. MEMORY-SAFETY NEGATIVE: double-free */
uint32_t heap_double_free_bug(uint32_t x) {
    uint32_t *p = (uint32_t *)malloc(sizeof(uint32_t));
    if (!p) return 0u;
    *p = x + 11u;
    uint32_t v = *p;
    free(p);
    free(p);
    return v;
}

/* 12. MEMORY-SAFETY NEGATIVE: uninitialized heap read propagated through memcpy */
uint32_t heap_uninit_memcpy_bug(uint32_t x) {
    uint32_t *p = (uint32_t *)malloc(sizeof(uint32_t));
    if (!p) return 0u;
    uint32_t local;
    memcpy(&local, p, sizeof(uint32_t));
    free(p);
    return local + x;
}
