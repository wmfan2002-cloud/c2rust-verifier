#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>

/*
 * C-to-Rust Verifier v1.2 Advanced Memory & Pointer Benchmark (mem_suite)
 *
 * Covers aliased vs disjoint updates, aliasing-bug detection, nullable single
 * and pair pointers, unguarded null dereference rejection, pointer equality
 * branching, cross-allocation pointer selection, bounded array offset
 * arithmetic, out-of-bounds read rejection, struct pointer field updates,
 * bounded heap alloc/free, and uninitialized heap read rejection.
 */

#if defined(__GNUC__) || defined(__clang__)
#define V12_NOINLINE __attribute__((noinline))
#else
#define V12_NOINLINE
#endif

typedef struct {
    int32_t first;
    int32_t second;
} Pair;

/* 1. Equivalent under BOTH disjoint (a != b) and aliased (a == b) */
void update_alias_safe(int32_t *a, int32_t *b, int32_t k) {
    *a = (int32_t)((uint32_t)*a + (uint32_t)k);
    *b = (int32_t)((uint32_t)*b + (uint32_t)*a);
}

/* 2. Negative (EXPECTED_DIFFERENT): agrees for a != b, diverges when a == b */
void update_alias_bug(int32_t *a, int32_t *b) {
    *a = (int32_t)((uint32_t)*a + (uint32_t)*b);
    *b = (int32_t)((uint32_t)*a + (uint32_t)*b);
}

/* 3. Nullable single pointer with safe NULL guard */
int32_t nullable_inc(int32_t *p, int32_t delta) {
    if (p == NULL) {
        return 0;
    }
    *p = (int32_t)((uint32_t)*p + (uint32_t)delta);
    return 1;
}

/* 4. Nullable + potentially aliased pointer pair */
int32_t nullable_pair_add(int32_t *dst, const int32_t *src) {
    if (dst == NULL || src == NULL) {
        return 0;
    }
    *dst = (int32_t)((uint32_t)*dst + (uint32_t)*src);
    return *dst;
}

/* 5. Negative (EXPECTED_UNKNOWN): unguarded NULL dereference in C */
int16_t unchecked_null_deref(const int16_t *p, int16_t fallback) {
    (void)fallback;
    return *p;
}

/* 6. Pointer equality branching (a == b fast path + value compare) */
int32_t ptr_eq_branch(const int32_t *a, const int32_t *b) {
    if (a == b) {
        return 0;
    }
    if (*a < *b) return -1;
    if (*a > *b) return 1;
    return 0;
}

/* 7. Cross-allocation conditional pointer select + write */
void select_ptr_write(int32_t flag, int32_t *a, int32_t *b, int32_t val) {
    int32_t *target = flag ? a : b;
    *target = val;
}

/* 8. Bounded array indexing and pointer offset arithmetic */
int32_t array_offset_sum(const int32_t *arr, uint32_t len) {
    uint32_t sum = 0;
    for (uint32_t i = 0; i < len; ++i) {
        sum += (uint32_t)(*(arr + i));
    }
    return (int32_t)sum;
}

/* 9. Negative (EXPECTED_UNKNOWN): off-by-one out-of-bounds read */
int16_t array_oob_read(const int16_t *arr, uint32_t len) {
    uint16_t sum = 0;
    for (uint32_t i = 0; i <= len; ++i) {
        sum = (uint16_t)(sum + (uint16_t)(*(arr + i)));
    }
    return (int16_t)sum;
}

/* 10. Struct pointer field swap (multiple memory reads/writes) */
void struct_ptr_swap(Pair *p) {
    int32_t tmp = p->first;
    p->first = p->second;
    p->second = tmp;
}

/* 11. Bounded heap allocation, write, read, and deallocation */
int32_t heap_alloc_compute_free(int32_t a, int32_t b) {
    int32_t *buf = (int32_t *)calloc(2, sizeof(int32_t));
    if (!buf) return 0;
    buf[0] = a;
    buf[1] = b;
    int32_t out = (int32_t)((uint32_t)(buf[0] ^ buf[1]) + 1u);
    free(buf);
    return out;
}

/* 12. Negative (EXPECTED_UNKNOWN): uninitialized heap read */
V12_NOINLINE
static int32_t *alloc_uninit_pair(void) {
    return (int32_t *)malloc(8);
}

int32_t heap_uninit_read(int32_t a) {
    int32_t *buf = alloc_uninit_pair();
    if (!buf) return 0;
    buf[0] = a;
    int32_t out = buf[1];
    free(buf);
    return out;
}
