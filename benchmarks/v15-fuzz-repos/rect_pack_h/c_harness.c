#include <stdint.h>
#include <stddef.h>
#include <stdbool.h>
#include <stdlib.h>
#include <string.h>

#define RECT_PACK_H_IMPL
#include "rect_pack.h"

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

typedef struct {
    int32_t packed;
    int32_t page;
    int32_t x;
    int32_t y;
    int32_t w;
    int32_t h;
} CanonRect;

static int cmp_canon(const void *a, const void *b) {
    const CanonRect *ra = (const CanonRect *)a;
    const CanonRect *rb = (const CanonRect *)b;
    if (ra->packed != rb->packed) return (ra->packed < rb->packed) ? -1 : 1;
    if (ra->page != rb->page) return (ra->page < rb->page) ? -1 : 1;
    if (ra->x != rb->x) return (ra->x < rb->x) ? -1 : 1;
    if (ra->y != rb->y) return (ra->y < rb->y) ? -1 : 1;
    if (ra->w != rb->w) return (ra->w < rb->w) ? -1 : 1;
    if (ra->h != rb->h) return (ra->h < rb->h) ? -1 : 1;
    return 0;
}

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    uint64_t h = 14695981039346656037ULL;
    if (size < 3) {
        bool ok = rect_pack(16, 16, false, NULL, 0);
        int32_t r = ok ? 1 : 0;
        out->status = 0;
        out->ret_code = r;
        out->out_hash = fnv64_feed(h, &r, sizeof(r));
        out->out_len = 1;
        out->preview[0] = (uint8_t)r;
        return;
    }

    int max_w = 1 + (int)(data[0] % 64u);
    int max_h = 1 + (int)(data[1] % 64u);
    bool paging = (data[2] & 1u) != 0;

    int count = (int)((size - 3u) / 2u);
    if (count > 40) count = 40;

    rect_r rects[40];
    for (int i = 0; i < count; i++) {
        rects[i].id = i;
        rects[i].w = 1 + (int)(data[3 + 2 * i] % 48u);
        rects[i].h = 1 + (int)(data[3 + 2 * i + 1] % 48u);
        rects[i].info.x = 0;
        rects[i].info.y = 0;
        rects[i].info.packed = false;
        rects[i].info.page = -1;
    }

    bool all_ok = rect_pack(max_w, max_h, paging, rects, count);

    CanonRect canon[40];
    int32_t packed_cnt = 0;
    for (int i = 0; i < count; i++) {
        canon[i].packed = rects[i].info.packed ? 1 : 0;
        canon[i].page = rects[i].info.packed ? rects[i].info.page : -1;
        canon[i].x = rects[i].info.packed ? rects[i].info.x : 0;
        canon[i].y = rects[i].info.packed ? rects[i].info.y : 0;
        canon[i].w = rects[i].w;
        canon[i].h = rects[i].h;
        if (rects[i].info.packed) packed_cnt++;
    }
    if (count > 1) {
        qsort(canon, (size_t)count, sizeof(CanonRect), cmp_canon);
    }

    int32_t header[2] = { all_ok ? 1 : 0, packed_cnt };
    h = fnv64_feed(h, header, sizeof(header));
    if (count > 0) {
        h = fnv64_feed(h, canon, (size_t)count * sizeof(CanonRect));
    }

    out->status = 0;
    out->ret_code = ((int64_t)(all_ok ? 1 : 0) << 16) | (int64_t)packed_cnt;
    out->out_hash = h;
    out->out_len = (uint32_t)(count * 4);
    uint32_t plen = (uint32_t)(count * 4);
    if (plen > 64) plen = 64;
    for (int i = 0; i < count && (i * 4 + 3) < 64; i++) {
        out->preview[i * 4 + 0] = (uint8_t)canon[i].packed;
        out->preview[i * 4 + 1] = (uint8_t)(canon[i].page & 0xff);
        out->preview[i * 4 + 2] = (uint8_t)(canon[i].x & 0xff);
        out->preview[i * 4 + 3] = (uint8_t)(canon[i].y & 0xff);
    }
}
