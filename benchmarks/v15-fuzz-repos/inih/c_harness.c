#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include "ini.h"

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

/* Matches upstream fuzzing/inihfuzz.c callback contract */
static int fuzz_handler(void *user, const char *section, const char *name, const char *value) {
    HashCtx *ctx = (HashCtx *)user;
    const uint8_t sep = 0x1F;
    const uint8_t nl = 0x0A;
    if (section) ctx_feed(ctx, (const uint8_t *)section, strlen(section));
    ctx_feed(ctx, &sep, 1);
    if (name) ctx_feed(ctx, (const uint8_t *)name, strlen(name));
    ctx_feed(ctx, &sep, 1);
    if (value) ctx_feed(ctx, (const uint8_t *)value, strlen(value));
    ctx_feed(ctx, &nl, 1);
    if (name && value && strcmp(name, "user") == 0 && strcmp(value, "parse_error") == 0) {
        return 0;
    }
    return 1;
}

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    HashCtx ctx;
    ctx.h = 14695981039346656037ULL;
    ctx.total_len = 0;
    ctx.prev_len = 0;
    memset(ctx.preview, 0, sizeof(ctx.preview));

    if (size == 0) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = ctx.h;
        out->out_len = 0;
        return;
    }

    uint8_t mode = data[0] & 3u;
    const uint8_t *payload = data + 1;
    size_t plen = size - 1;
    int rc = 0;

    if (mode == 0u) {
        rc = ini_parse_string_length((const char *)payload, plen, fuzz_handler, &ctx);
    } else if (mode == 1u) {
        /* NUL-terminated string API */
        char *buf = (char *)malloc(plen + 1);
        if (!buf) {
            out->status = 2;
            return;
        }
        if (plen > 0) memcpy(buf, payload, plen);
        buf[plen] = '\0';
        rc = ini_parse_string(buf, fuzz_handler, &ctx);
        free(buf);
    } else if (mode == 2u) {
        char path[128];
        snprintf(path, sizeof(path), "/tmp/c2rust_v17_inih_c_%d.ini", (int)getpid());
        FILE *fp = fopen(path, "wb");
        if (!fp) {
            out->status = 2;
            return;
        }
        if (plen > 0) fwrite(payload, 1, plen, fp);
        fclose(fp);
        rc = ini_parse(path, fuzz_handler, &ctx);
        unlink(path);
    } else {
        if (plen <= 1) {
            rc = ini_parse("/tmp/c2rust_v17_inih_definitely_missing_file_xyz.ini", fuzz_handler, &ctx);
        } else {
            rc = ini_parse_string_length((const char *)payload, plen, fuzz_handler, &ctx);
        }
    }

    out->status = 0;
    out->ret_code = (int64_t)rc;
    out->out_hash = ctx.h;
    out->out_len = ctx.total_len;
    memcpy(out->preview, ctx.preview, 64);
}
