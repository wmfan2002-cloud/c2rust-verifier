#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <stdbool.h>

/* === 1. Bounded realloc & heap lifecycle === */

int32_t realloc_grow_sum(int32_t a, int32_t b, int32_t c) {
    int32_t *p = (int32_t *)malloc(8);
    if (!p) return 0;
    p[0] = a;
    p[1] = b;
    int32_t *q = (int32_t *)realloc(p, 12);
    if (!q) { free(p); return 0; }
    q[2] = c;
    int32_t s = (int32_t)((uint32_t)q[0] + (uint32_t)q[1] + (uint32_t)q[2]);
    free(q);
    return s;
}

int32_t realloc_shrink_prefix(int32_t a, int32_t b, int32_t c) {
    int32_t *p = (int32_t *)malloc(12);
    if (!p) return 0;
    p[0] = a;
    p[1] = b;
    p[2] = c;
    int32_t *q = (int32_t *)realloc(p, 8);
    if (!q) { free(p); return 0; }
    int32_t s = (int32_t)((uint32_t)q[0] + (uint32_t)q[1]);
    free(q);
    return s;
}

int32_t realloc_null_alloc(int32_t x) {
    int32_t *p = (int32_t *)realloc(NULL, 4);
    if (!p) return 0;
    *p = x;
    int32_t v = (int32_t)((uint32_t)(*p) ^ 0x5Au);
    free(p);
    return v;
}

int32_t realloc_buggy_sum(int32_t a, int32_t b, int32_t c) {
    int32_t *p = (int32_t *)malloc(8);
    if (!p) return 0;
    p[0] = a;
    p[1] = b;
    int32_t *q = (int32_t *)realloc(p, 12);
    if (!q) { free(p); return 0; }
    q[2] = c;
    int32_t s = (int32_t)((uint32_t)q[0] + (uint32_t)q[1] + (uint32_t)q[2]);
    free(q);
    return s;
}

int32_t realloc_use_after_old_ptr(int32_t a, int32_t b) {
    int32_t *p = (int32_t *)malloc(8);
    if (!p) return 0;
    p[0] = a;
    p[1] = b;
    int32_t *q = (int32_t *)realloc(p, 12);
    if (!q) { free(p); return 0; }
    /* Intentional UAF: dereferences stale pointer p after realloc! */
    int32_t stale = p[0];
    free(q);
    return stale;
}

/* === 2. Bounded ownership (malloc/free <-> Box<T> / Option<Box<T>>) === */

int32_t *box_create_doubled(int32_t x) {
    int32_t *p = (int32_t *)malloc(sizeof(int32_t));
    if (!p) return NULL;
    *p = (int32_t)((uint32_t)x * 2u);
    return p;
}

int32_t *box_option_positive(int32_t x) {
    if (x <= 0) return NULL;
    int32_t *p = (int32_t *)malloc(sizeof(int32_t));
    if (!p) return NULL;
    *p = x;
    return p;
}

int32_t box_consume_and_free(int32_t *owned, int32_t delta) {
    int32_t v = (int32_t)((uint32_t)(*owned) + (uint32_t)delta);
    free(owned);
    return v;
}

int32_t box_consume_buggy_val(int32_t *owned, int32_t delta) {
    int32_t v = (int32_t)((uint32_t)(*owned) + (uint32_t)delta);
    free(owned);
    return v;
}

int32_t box_consume_memory_leak(int32_t *owned, int32_t delta) {
    int32_t v = (int32_t)((uint32_t)(*owned) + (uint32_t)delta);
    /* Intentional heap leak when delta == 0! */
    if (delta != 0) {
        free(owned);
    }
    return v;
}

/* === 3. Same-allocation pointer subtraction === */

int64_t ptr_span_diff(const uint8_t *buf, size_t len) {
    const uint8_t *p = buf;
    const uint8_t *end = buf + len;
    while (p < end && *p != 0) {
        p++;
    }
    return (int64_t)(p - buf);
}

int64_t ptr_span_diff_buggy(const uint8_t *buf, size_t len) {
    const uint8_t *p = buf;
    const uint8_t *end = buf + len;
    while (p < end && *p != 0) {
        p++;
    }
    return (int64_t)(p - buf);
}

/* === 4. Deterministic bounded stream / cursor I/O === */

int32_t stream_read_u16_le(const uint8_t *buf, size_t len, size_t *pos) {
    if (*pos + 2 > len) return -1;
    uint16_t lo = (uint16_t)buf[*pos];
    uint16_t hi = (uint16_t)buf[*pos + 1];
    *pos += 2;
    return (int32_t)(lo | (uint16_t)(hi << 8));
}

int32_t stream_skip_zeros(const uint8_t *buf, size_t len, size_t *pos) {
    int32_t skipped = 0;
    while (*pos < len && buf[*pos] == 0) {
        (*pos)++;
        skipped++;
    }
    return skipped;
}

int32_t stream_copy_transform(const uint8_t *in_buf, size_t in_len, size_t *pos, uint8_t *out_buf, size_t out_cap) {
    size_t written = 0;
    while (*pos < in_len && written < out_cap) {
        out_buf[written] = (uint8_t)(in_buf[*pos] ^ 0x55u);
        (*pos)++;
        written++;
    }
    return (int32_t)written;
}

int32_t stream_read_u16_buggy_endian(const uint8_t *buf, size_t len, size_t *pos) {
    if (*pos + 2 > len) return -1;
    uint16_t lo = (uint16_t)buf[*pos];
    uint16_t hi = (uint16_t)buf[*pos + 1];
    *pos += 2;
    return (int32_t)(lo | (uint16_t)(hi << 8));
}

int32_t stream_copy_off_by_one_pos(const uint8_t *in_buf, size_t in_len, size_t *pos, uint8_t *out_buf, size_t out_cap) {
    size_t written = 0;
    while (*pos < in_len && written < out_cap) {
        out_buf[written] = in_buf[*pos];
        (*pos)++;
        written++;
    }
    return (int32_t)written;
}

/* === 5. SMT branch-pruning stress function === */

int32_t deep_branch_prunable(int32_t x, int32_t y) {
    int32_t acc = 0;
    if (x > 10 && x < 5) {
        /* Contradictory dead subtree — pruned cleanly by SMT path check */
        if (y == 1) acc += 100;
        if (y == 2) acc += 200;
        if (y == 3) acc += 300;
    }
    if (x >= 0) {
        if (x < 0) {
            /* Dead contradiction */
            acc += 999;
        } else {
            acc += (int32_t)((uint32_t)x + (uint32_t)y);
        }
    } else {
        acc += (int32_t)((uint32_t)y - (uint32_t)x);
    }
    return acc;
}
