#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "kdtree.h"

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

static double decode_coord(uint8_t b) {
    return (double)((int32_t)b - 128) * 0.25;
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

    size_t n_pts = 1u + (size_t)(data[0] % 72u);
    if (3u + n_pts * 3u > size) {
        n_pts = (size - 3u) / 3u;
    }
    if (n_pts == 0) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    double xs[72], ys[72], zs[72];
    size_t pos = 1;
    for (size_t i = 0; i < n_pts; i++) {
        xs[i] = decode_coord(data[pos++]);
        ys[i] = decode_coord(data[pos++]);
        zs[i] = decode_coord(data[pos++]);
    }

    kdtree *tree = NULL;
    kdtree_build(xs, ys, zs, n_pts, &tree);
    if (!tree) {
        out->status = 0;
        out->ret_code = -1;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    kdtree_iterator *iter = NULL;
    int64_t total_hits = 0;
    uint8_t trace[256];
    uint32_t tlen = 0;

    /* Run up to 6 queries (mixing search and search_space, reusing iter as in run_test.c) */
    int q = 0;
    while (pos + 5 <= size && q < 6) {
        uint8_t qtype = data[pos++] & 1u;
        if (qtype == 0 || pos + 6 > size) {
            double cx = decode_coord(data[pos++]);
            double cy = decode_coord(data[pos++]);
            double cz = decode_coord(data[pos++]);
            double ap = (double)data[pos++] * 0.25;
            kdtree_search(tree, &iter, cx, cy, cz, ap);
        } else {
            double x0 = decode_coord(data[pos++]);
            double x1 = decode_coord(data[pos++]);
            double y0 = decode_coord(data[pos++]);
            double y1 = decode_coord(data[pos++]);
            double z0 = decode_coord(data[pos++]);
            double z1 = decode_coord(data[pos++]);
            if (x0 > x1) { double t = x0; x0 = x1; x1 = t; }
            if (y0 > y1) { double t = y0; y0 = y1; y1 = t; }
            if (z0 > z1) { double t = z0; z0 = z1; z1 = t; }
            kdtree_search_space(tree, &iter, x0, x1, y0, y1, z0, z1);
        }
        q++;

        if (iter) {
            kdtree_iterator_sort(iter);
            /* Exercise rewind + second pass on first query */
            if (q == 1) {
                (void)kdtree_iterator_get_next(iter);
                kdtree_iterator_rewind(iter);
            }
            uint32_t cnt = 0;
            size_t idx;
            while ((idx = kdtree_iterator_get_next(iter)) != KDTREE_END) {
                uint32_t v = (uint32_t)idx;
                h = fnv64_feed(h, &v, sizeof(v));
                if (tlen + 2 <= sizeof(trace)) {
                    trace[tlen++] = (uint8_t)(v & 0xff);
                    trace[tlen++] = (uint8_t)((v >> 8) & 0xff);
                }
                cnt++;
                total_hits++;
            }
            h = fnv64_feed(h, &cnt, sizeof(cnt));
        }
    }

    if (iter) kdtree_iterator_delete(&iter);
    kdtree_delete(&tree);

    out->status = 0;
    out->ret_code = total_hits;
    out->out_hash = h;
    out->out_len = tlen;
    uint32_t plen = tlen < 64u ? tlen : 64u;
    if (plen > 0) memcpy(out->preview, trace, plen);
}
