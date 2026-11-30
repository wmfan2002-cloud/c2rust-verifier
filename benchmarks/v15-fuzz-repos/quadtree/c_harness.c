#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include "quadtree.h"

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

static int32_t g_desc_cnt = 0;
static int32_t g_asc_cnt = 0;
static int32_t g_leaf_cnt = 0;
static int32_t g_ptr_cnt = 0;
static int32_t g_empty_cnt = 0;

static void on_desc(quadtree_node_t *n) {
    g_desc_cnt++;
    if (quadtree_node_isleaf(n)) g_leaf_cnt++;
    if (quadtree_node_ispointer(n)) g_ptr_cnt++;
    if (quadtree_node_isempty(n)) g_empty_cnt++;
}

static void on_asc(quadtree_node_t *n) {
    (void)n;
    g_asc_cnt++;
}

static double decode_xy(uint8_t b) {
    /* Values 0..63 in-bounds; 64..79 out-of-bounds to cover reject branches */
    int v = (int)(b % 80u);
    if (v >= 64) return (v < 72) ? -4.0 : 68.0;
    return (double)v;
}

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    uint64_t h = 14695981039346656037ULL;
    if (size < 3) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    /* Exercise bounds_new / bounds_extend / bounds_free + node_new / node_reset */
    quadtree_bounds_t *b = quadtree_bounds_new();
    quadtree_bounds_extend(b, 0.0, 0.0);
    quadtree_bounds_extend(b, (double)(1 + (data[0] % 64u)), (double)(1 + (data[1] % 64u)));
    int32_t bw = (int32_t)b->width;
    int32_t bh = (int32_t)b->height;
    h = fnv64_feed(h, &bw, sizeof(bw));
    h = fnv64_feed(h, &bh, sizeof(bh));
    quadtree_bounds_free(b);

    quadtree_t *tree = quadtree_new(0.0, 0.0, 64.0, 64.0);
    if (!tree) {
        out->status = 0;
        out->ret_code = -1;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    uint8_t trace[256];
    uint32_t tlen = 0;
    int64_t acc = 0;

    size_t pos = 2;
    int ops = 0;
    while (pos + 2 < size && ops < 48) {
        uint8_t op = data[pos] % 3u;
        double x = decode_xy(data[pos + 1]);
        double y = decode_xy(data[pos + 2]);
        pos += 3;
        ops++;

        int32_t res = 0;
        if (op != 2) {
            /* Insert (2/3 of ops to trigger deep splits + duplicate updates) */
            res = quadtree_insert(tree, x, y, NULL);
        } else {
            quadtree_point_t *found = quadtree_search(tree, x, y);
            res = found ? (1000 + (int32_t)found->x * 100 + (int32_t)found->y) : -1;
        }
        acc += (int64_t)res;
        h = fnv64_feed(h, &res, sizeof(res));
        if (tlen + 4 <= sizeof(trace)) {
            memcpy(trace + tlen, &res, 4);
            tlen += 4;
        }
    }

    g_desc_cnt = g_asc_cnt = g_leaf_cnt = g_ptr_cnt = g_empty_cnt = 0;
    quadtree_walk(tree->root, on_desc, on_asc);

    int32_t summary[6] = {
        (int32_t)tree->length,
        g_desc_cnt,
        g_asc_cnt,
        g_leaf_cnt,
        g_ptr_cnt,
        g_empty_cnt
    };
    h = fnv64_feed(h, summary, sizeof(summary));
    acc += (int64_t)tree->length * 10000 + (int64_t)g_leaf_cnt;

    quadtree_free(tree);

    out->status = 0;
    out->ret_code = acc;
    out->out_hash = h;
    out->out_len = tlen;
    uint32_t plen = tlen < 64u ? tlen : 64u;
    if (plen > 0) memcpy(out->preview, trace, plen);
}
