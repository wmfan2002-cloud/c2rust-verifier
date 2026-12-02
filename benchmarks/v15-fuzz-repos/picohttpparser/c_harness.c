#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "picohttpparser.h"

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

static void ctx_feed_headers(HashCtx *ctx, const struct phr_header *hdrs, size_t n) {
    ctx_feed_u32(ctx, (uint32_t)n);
    for (size_t i = 0; i < n; i++) {
        uint8_t has_name = hdrs[i].name != NULL ? 1u : 0u;
        ctx_feed(ctx, &has_name, 1);
        if (has_name) {
            ctx_feed_u32(ctx, (uint32_t)hdrs[i].name_len);
            if (hdrs[i].name_len > 0) ctx_feed(ctx, (const uint8_t *)hdrs[i].name, hdrs[i].name_len);
        }
        ctx_feed_u32(ctx, (uint32_t)hdrs[i].value_len);
        if (hdrs[i].value_len > 0 && hdrs[i].value != NULL) {
            ctx_feed(ctx, (const uint8_t *)hdrs[i].value, hdrs[i].value_len);
        }
    }
}

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    HashCtx ctx;
    ctx.h = 14695981039346656037ULL;
    ctx.total_len = 0;
    ctx.prev_len = 0;
    memset(ctx.preview, 0, sizeof(ctx.preview));

    if (size < 2) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = ctx.h;
        out->out_len = 0;
        return;
    }

    uint8_t flags = data[0];
    uint8_t mode = flags & 3u;
    uint8_t aux = data[1];
    const uint8_t *payload = data + 2;
    size_t plen = size - 2;
    size_t last_len = 0;
    if ((flags & 4u) && plen > 1) {
        last_len = (size_t)(aux % plen);
    }

    int64_t ret_code = 0;
    struct phr_header hdrs[16];
    size_t num_hdrs = 16;

    if (mode == 0u) {
        const char *method = NULL, *path = NULL;
        size_t method_len = 0, path_len = 0;
        int minor = -1;
        int rc = phr_parse_request(
            (const char *)payload, plen, &method, &method_len, &path, &path_len,
            &minor, hdrs, &num_hdrs, last_len
        );
        ret_code = (int64_t)rc;
        if (rc > 0) {
            ctx_feed_u32(&ctx, (uint32_t)minor);
            ctx_feed_u32(&ctx, (uint32_t)method_len);
            if (method && method_len > 0) ctx_feed(&ctx, (const uint8_t *)method, method_len);
            ctx_feed_u32(&ctx, (uint32_t)path_len);
            if (path && path_len > 0) ctx_feed(&ctx, (const uint8_t *)path, path_len);
            ctx_feed_headers(&ctx, hdrs, num_hdrs);
        }
    } else if (mode == 1u) {
        int minor = -1, status = -1;
        const char *msg = NULL;
        size_t msg_len = 0;
        int rc = phr_parse_response(
            (const char *)payload, plen, &minor, &status, &msg, &msg_len,
            hdrs, &num_hdrs, last_len
        );
        ret_code = (int64_t)rc;
        if (rc > 0) {
            ctx_feed_u32(&ctx, (uint32_t)minor);
            ctx_feed_u32(&ctx, (uint32_t)status);
            ctx_feed_u32(&ctx, (uint32_t)msg_len);
            if (msg && msg_len > 0) ctx_feed(&ctx, (const uint8_t *)msg, msg_len);
            ctx_feed_headers(&ctx, hdrs, num_hdrs);
        }
    } else if (mode == 2u) {
        int rc = phr_parse_headers((const char *)payload, plen, hdrs, &num_hdrs, last_len);
        ret_code = (int64_t)rc;
        if (rc > 0) {
            ctx_feed_headers(&ctx, hdrs, num_hdrs);
        }
    } else {
        struct phr_chunked_decoder dec;
        memset(&dec, 0, sizeof(dec));
        dec.consume_trailer = (char)((flags >> 3) & 1u);
        char *buf = (char *)malloc(plen + 1);
        if (!buf) {
            out->status = 2;
            return;
        }
        if (plen > 0) memcpy(buf, payload, plen);
        buf[plen] = '\0';

        if ((flags & 4u) && plen >= 4) {
            /* Two-step incremental chunked decode */
            size_t split = 1 + (size_t)(aux % (plen - 1));
            size_t sz1 = split;
            ssize_t r1 = phr_decode_chunked(&dec, buf, &sz1);
            ctx_feed_u32(&ctx, (uint32_t)(int32_t)r1);
            ctx_feed_u32(&ctx, (uint32_t)phr_decode_chunked_is_in_data(&dec));
            if (r1 == -2) {
                ctx_feed_u32(&ctx, (uint32_t)sz1);
                if (sz1 > 0) ctx_feed(&ctx, (const uint8_t *)buf, sz1);
                size_t sz2 = plen - split;
                memmove(buf, payload + split, sz2);
                ssize_t r2 = phr_decode_chunked(&dec, buf, &sz2);
                ret_code = (int64_t)r2;
                ctx_feed_u32(&ctx, (uint32_t)phr_decode_chunked_is_in_data(&dec));
                if (r2 >= 0 || r2 == -2) {
                    ctx_feed_u32(&ctx, (uint32_t)sz2);
                    if (sz2 > 0) ctx_feed(&ctx, (const uint8_t *)buf, sz2);
                }
            } else {
                ret_code = (int64_t)r1;
                if (r1 >= 0) {
                    ctx_feed_u32(&ctx, (uint32_t)sz1);
                    if (sz1 > 0) ctx_feed(&ctx, (const uint8_t *)buf, sz1);
                }
            }
        } else {
            size_t sz = plen;
            ssize_t rc = phr_decode_chunked(&dec, buf, &sz);
            ret_code = (int64_t)rc;
            ctx_feed_u32(&ctx, (uint32_t)phr_decode_chunked_is_in_data(&dec));
            if (rc >= 0 || rc == -2) {
                ctx_feed_u32(&ctx, (uint32_t)sz);
                if (sz > 0) ctx_feed(&ctx, (const uint8_t *)buf, sz);
            }
        }
        free(buf);
    }

    out->status = 0;
    out->ret_code = ret_code;
    out->out_hash = ctx.h;
    out->out_len = ctx.total_len;
    memcpy(out->preview, ctx.preview, 64);
}
