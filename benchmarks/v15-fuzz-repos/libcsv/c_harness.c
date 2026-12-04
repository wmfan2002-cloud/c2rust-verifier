#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "csv.h"

typedef struct {
    int32_t status;
    int64_t ret_code;
    uint64_t out_hash;
    uint32_t out_len;
    uint8_t preview[64];
    char note[128];
} DiffOutcome;

typedef struct {
    uint64_t h;
    uint32_t total_len;
    uint32_t prev_len;
    uint8_t preview[64];
} HashCtx;

static void ctx_feed(HashCtx *ctx, const uint8_t *b, size_t n) {
    for (size_t i = 0; i < n; i++) {
        ctx->h ^= (uint64_t)b[i];
        ctx->h *= 1099511628211ULL;
        if (ctx->prev_len < 64) {
            ctx->preview[ctx->prev_len++] = b[i];
        }
        ctx->total_len++;
    }
}

static void ctx_feed_u32(HashCtx *ctx, uint32_t v) {
    uint8_t b[4] = { (uint8_t)(v & 0xff), (uint8_t)((v >> 8) & 0xff), (uint8_t)((v >> 16) & 0xff), (uint8_t)((v >> 24) & 0xff) };
    ctx_feed(ctx, b, 4);
}

static void cb1_field(void *s, size_t len, void *data) {
    HashCtx *ctx = (HashCtx *)data;
    uint8_t tag = (s == NULL) ? 0x00u : 0x01u;
    ctx_feed(ctx, &tag, 1);
    ctx_feed_u32(ctx, (uint32_t)len);
    if (s != NULL && len > 0) {
        ctx_feed(ctx, (const uint8_t *)s, len);
    }
}

static void cb2_row(int c, void *data) {
    HashCtx *ctx = (HashCtx *)data;
    uint8_t tag = 0x02u;
    ctx_feed(ctx, &tag, 1);
    ctx_feed_u32(ctx, (uint32_t)(int32_t)c);
}

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    HashCtx ctx;
    ctx.h = 14695981039346656037ULL;
    ctx.total_len = 0;
    ctx.prev_len = 0;
    memset(ctx.preview, 0, sizeof(ctx.preview));

    if (size < 3) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = ctx.h;
        out->out_len = 0;
        return;
    }

    uint8_t opts = data[0] & 0x1Fu; /* CSV_STRICT | REPALL_NL | STRICT_FINI | APPEND_NULL | EMPTY_IS_NULL */
    uint8_t mode = (data[0] >> 5) & 7u;
    uint8_t delim = (data[1] == 0) ? CSV_COMMA : data[1];
    uint8_t quote = (data[2] == 0) ? CSV_QUOTE : data[2];
    const uint8_t *payload = data + 3;
    size_t plen = size - 3;

    if (mode == 7u) {
        /* Test csv_write and csv_write2 */
        uint8_t dest[1024];
        size_t cap = (plen & 1u) ? (plen + 4) : sizeof(dest);
        if (cap > sizeof(dest)) cap = sizeof(dest);
        size_t w1 = csv_write(dest, cap, payload, plen);
        ctx_feed_u32(&ctx, (uint32_t)w1);
        ctx_feed(&ctx, dest, w1 < cap ? w1 : cap);
        size_t w2 = csv_write2(dest, cap, payload, plen, quote);
        ctx_feed_u32(&ctx, (uint32_t)w2);
        ctx_feed(&ctx, dest, w2 < cap ? w2 : cap);
        out->status = 0;
        out->ret_code = (int64_t)(w1 + w2);
        out->out_hash = ctx.h;
        out->out_len = ctx.total_len;
        memcpy(out->preview, ctx.preview, 64);
        return;
    }

    struct csv_parser p;
    if (csv_init(&p, opts) != 0) {
        out->status = 2;
        return;
    }
    if (mode & 1u) {
        csv_set_delim(&p, delim);
    }
    if (mode & 2u) {
        csv_set_quote(&p, quote);
    }

    size_t parsed = 0;
    if ((mode & 4u) && plen >= 2) {
        /* Two-chunk streaming feed */
        size_t mid = plen / 2;
        size_t p1 = csv_parse(&p, payload, mid, cb1_field, cb2_row, &ctx);
        parsed += p1;
        if (csv_error(&p) == CSV_SUCCESS) {
            size_t p2 = csv_parse(&p, payload + mid, plen - mid, cb1_field, cb2_row, &ctx);
            parsed += p2;
        }
    } else {
        parsed = csv_parse(&p, payload, plen, cb1_field, cb2_row, &ctx);
    }
    int err_after_parse = csv_error(&p);
    int fini_rc = csv_fini(&p, cb1_field, cb2_row, &ctx);
    int err_after_fini = csv_error(&p);

    ctx_feed_u32(&ctx, (uint32_t)parsed);
    ctx_feed_u32(&ctx, (uint32_t)err_after_parse);
    ctx_feed_u32(&ctx, (uint32_t)(int32_t)fini_rc);
    ctx_feed_u32(&ctx, (uint32_t)err_after_fini);
    csv_free(&p);

    out->status = 0;
    out->ret_code = (int64_t)((err_after_fini != 0) ? -err_after_fini : (int64_t)parsed);
    out->out_hash = ctx.h;
    out->out_len = ctx.total_len;
    memcpy(out->preview, ctx.preview, 64);
}
