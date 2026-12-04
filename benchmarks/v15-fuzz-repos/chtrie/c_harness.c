#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <limits.h>
#include "chtrie.h"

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

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    uint64_t h = 14695981039346656037ULL;
    uint8_t trace[256];
    uint32_t tlen = 0;

    if (size < 3) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    uint8_t mode = data[0];
    if (mode == 250) {
        /* Test alloc(0, 0) regulation path */
        chtrie *tr = chtrie_alloc(0, 0);
        int ok = (tr != NULL) ? 1 : 0;
        if (tr) chtrie_free(tr);
        out->status = 0;
        out->ret_code = ok;
        out->out_hash = fnv64_feed(h, &ok, sizeof(ok));
        out->out_len = 1;
        out->preview[0] = (uint8_t)ok;
        return;
    }
    if (mode == 251) {
        /* Test range error (> INT_MAX) */
        chtrie *tr = chtrie_alloc((size_t)INT_MAX + 5u, 4);
        int ok = (tr != NULL) ? 1 : 0;
        if (tr) chtrie_free(tr);
        out->status = 0;
        out->ret_code = ok;
        out->out_hash = fnv64_feed(h, &ok, sizeof(ok));
        out->out_len = 1;
        out->preview[0] = (uint8_t)ok;
        return;
    }
    if (mode == 252) {
        /* Test ecap overflow check */
        chtrie *tr = chtrie_alloc((size_t)INT_MAX - 10u, 2);
        int ok = (tr != NULL) ? 1 : 0;
        if (tr) chtrie_free(tr);
        out->status = 0;
        out->ret_code = ok;
        out->out_hash = fnv64_feed(h, &ok, sizeof(ok));
        out->out_len = 1;
        out->preview[0] = (uint8_t)ok;
        return;
    }

    size_t maxn = 2u + (size_t)(data[1] % 30u);
    size_t alph = 1u + (size_t)(data[2] % 16u);
    chtrie *tr = chtrie_alloc(maxn, alph);
    if (!tr) {
        out->status = 0;
        out->ret_code = -99;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    int64_t sum = 0;
    size_t pos = 3;
    int ops = 0;
    while (pos + 2 < size && ops < 64) {
        uint8_t op = data[pos] % 3u;
        int from = (int)(data[pos + 1] % (uint8_t)maxn);
        int sym = (int)(data[pos + 2] % (uint8_t)alph);
        pos += 3;
        ops++;

        int32_t res = 0;
        if (op == 0) {
            res = chtrie_walk(tr, from, sym, 1);
        } else if (op == 1) {
            res = chtrie_walk(tr, from, sym, 0);
        } else {
            chtrie_del(tr, from, sym);
            /* Probe immediately after delete so bucket corruption is observable */
            res = chtrie_walk(tr, from, sym, 0);
        }
        sum += (int64_t)res;
        h = fnv64_feed(h, &res, sizeof(res));
        if (tlen + 4 <= sizeof(trace)) {
            memcpy(trace + tlen, &res, 4);
            tlen += 4;
        }
    }

    /* Final audit probe over small prefix of (node, sym) pairs */
    int probe_n = (int)(maxn < 8 ? maxn : 8);
    int probe_m = (int)(alph < 6 ? alph : 6);
    for (int f = 0; f < probe_n; f++) {
        for (int s = 0; s < probe_m; s++) {
            int32_t r = chtrie_walk(tr, f, s, 0);
            sum += (int64_t)r;
            h = fnv64_feed(h, &r, sizeof(r));
        }
    }

    chtrie_free(tr);

    out->status = 0;
    out->ret_code = sum;
    out->out_hash = h;
    out->out_len = tlen;
    uint32_t plen = tlen < 64u ? tlen : 64u;
    if (plen > 0) memcpy(out->preview, trace, plen);
}
