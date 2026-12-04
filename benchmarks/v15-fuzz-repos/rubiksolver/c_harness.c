#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "rubik_model.h"
#include "hash/hash.h"
#include "heap/heap.h"

typedef struct {
    int32_t status;
    int64_t ret_code;
    uint64_t out_hash;
    uint32_t out_len;
    uint8_t preview[64];
    char note[128];
} DiffOutcome;

static uint64_t fnv64_feed(uint64_t h, const void *p, size_t n) {
    const uint8_t *b = (const uint8_t *)p;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)b[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static unsigned int c_u32_hash(const void *e) {
    return (unsigned int)(*(const int32_t *)e) & 31u;
}
static bool c_i32_eq(const void *a, const void *b) {
    return (*(const int32_t *)a) == (*(const int32_t *)b);
}
static bool c_i32_lt(const void *a, const void *b) {
    return (*(const int32_t *)a) < (*(const int32_t *)b);
}

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    uint64_t h = 14695981039346656037ULL;
    if (size < 4) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    cube_t c1 = populate_initial();
    size_t n_moves = (size_t)(data[0] % 16u);
    if (n_moves + 1 > size) n_moves = size - 1;
    for (size_t i = 0; i < n_moves; i++) {
        uint8_t m = data[1 + i];
        color face = (color)(m % 6u);
        rotation dir = ((m / 6u) & 1u) ? CCW : CW;
        if (i == n_moves - 1) {
            cube_t c2 = new_cube_rotate_face(c1, face, dir);
            cube_free(c1);
            c1 = c2;
        } else {
            rotate_face(c1, face, dir);
        }
    }

    int32_t ent = (int32_t)find_entropy(c1);
    uint32_t chash = (uint32_t)cube_hash(c1);
    cube_t init = populate_initial();
    uint8_t eq_init = cube_compare_equal(c1, init) ? 1u : 0u;
    cube_free(init);

    h = fnv64_feed(h, &ent, sizeof(ent));
    h = fnv64_feed(h, &chash, sizeof(chash));
    h = fnv64_feed(h, &eq_init, 1);

    uint8_t pv[64];
    size_t pv_len = 0;
    for (int f = 0; f < 6; f++) {
        for (int p = 0; p < 8; p++) {
            uint8_t col = (uint8_t)c1[f][p];
            h = fnv64_feed(h, &col, 1);
            if (pv_len < 48) pv[pv_len++] = col;
        }
    }
    cube_free(c1);

    /* Exercise Hash & Heap on remaining bytes */
    hash_t ht = hash_init(32, c_u32_hash);
    heap_t hp = heap_init(4, c_i32_lt);
    int32_t vals[32];
    size_t pos = 1 + n_moves;
    size_t vi = 0;
    int64_t ops_ok = 0;
    while (pos + 2 <= size && vi < 32) {
        uint8_t op = data[pos++] & 3u;
        int32_t v = (int32_t)(int8_t)data[pos++];
        vals[vi] = v;
        if (op == 0) {
            uint8_t r = hash_insert(ht, &vals[vi]) ? 1u : 0u;
            h = fnv64_feed(h, &r, 1);
            ops_ok += r;
        } else if (op == 1) {
            uint8_t r = hash_element_exists(ht, &vals[vi], c_i32_eq) ? 1u : 0u;
            h = fnv64_feed(h, &r, 1);
            ops_ok += r;
        } else if (op == 2) {
            uint8_t r = hash_delete(ht, &vals[vi], c_i32_eq) ? 1u : 0u;
            h = fnv64_feed(h, &r, 1);
            ops_ok += r;
        } else {
            uint8_t r = heap_insert(hp, &vals[vi]) ? 1u : 0u;
            h = fnv64_feed(h, &r, 1);
            ops_ok += r;
        }
        vi++;
    }
    while (!heap_is_empty(hp)) {
        int32_t *m = (int32_t *)heap_find_min(hp);
        int32_t mv = m ? *m : -999;
        int32_t *d = (int32_t *)heap_delete_min(hp);
        int32_t dv = d ? *d : -999;
        h = fnv64_feed(h, &mv, sizeof(mv));
        h = fnv64_feed(h, &dv, sizeof(dv));
        if (pv_len < 64) pv[pv_len++] = (uint8_t)(dv & 0xff);
    }
    hash_free(ht);
    heap_free(hp);

    out->status = 0;
    out->ret_code = ((int64_t)ent << 16) | (ops_ok & 0xffff);
    out->out_hash = h;
    out->out_len = (uint32_t)pv_len;
    if (pv_len > 0) memcpy(out->preview, pv, pv_len);
}
