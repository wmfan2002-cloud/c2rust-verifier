#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <stdio.h>
#include <unistd.h>
#define QOI_IMPLEMENTATION
#include "qoi.h"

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

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    HashCtx ctx;
    ctx.h = 14695981039346656037ULL;
    ctx.total_len = 0;
    ctx.prev_len = 0;
    memset(ctx.preview, 0, sizeof(ctx.preview));

    if (size < 4) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = ctx.h;
        out->out_len = 0;
        return;
    }

    uint8_t mode = data[0] & 3u;
    if (mode == 0u || mode == 1u) {
        /* Mode 0: encode RGB/RGBA pixels -> exact QOI bytes;
           Mode 1: encode -> write/read file -> decode with forced channel conversion! */
        uint32_t w = 1u + (uint32_t)(data[1] % 9u);
        uint32_t h = 1u + (uint32_t)(data[2] % 9u);
        uint8_t ch = (data[3] & 1u) ? 4u : 3u;
        uint8_t cs = (data[3] & 2u) ? QOI_LINEAR : QOI_SRGB;
        size_t need = (size_t)w * (size_t)h * (size_t)ch;
        uint8_t *pixels = (uint8_t *)calloc(need, 1);
        if (!pixels) { out->status = 2; return; }
        const uint8_t *src = data + 4;
        size_t slen = size - 4;
        for (size_t i = 0; i < need; i++) {
            pixels[i] = slen ? src[i % slen] : (uint8_t)(i * 17u);
        }
        qoi_desc desc = { w, h, ch, cs };
        int enc_len = 0;
        void *enc = qoi_encode(pixels, &desc, &enc_len);
        int64_t rc = enc ? (int64_t)enc_len : -1;
        if (enc && enc_len > 0) {
            ctx_feed(&ctx, (const uint8_t *)enc, (size_t)enc_len);
            if (mode == 1u) {
                char path[128];
                snprintf(path, sizeof(path), "/tmp/c2rust_v17_qoi_c_%d.qoi", (int)getpid());
                int written = qoi_write(path, pixels, &desc);
                ctx_feed_u32(&ctx, (uint32_t)written);
                qoi_desc d2;
                memset(&d2, 0, sizeof(d2));
                int req_ch = (data[3] & 4u) ? (ch == 4 ? 3 : 4) : 0;
                void *dec = qoi_read(path, &d2, req_ch);
                unlink(path);
                if (dec) {
                    ctx_feed_u32(&ctx, d2.width);
                    ctx_feed_u32(&ctx, d2.height);
                    ctx_feed(&ctx, &d2.channels, 1);
                    ctx_feed(&ctx, &d2.colorspace, 1);
                    size_t dsz = (size_t)d2.width * (size_t)d2.height * (size_t)(req_ch ? req_ch : d2.channels);
                    ctx_feed(&ctx, (const uint8_t *)dec, dsz);
                    free(dec);
                }
            }
            free(enc);
        }
        free(pixels);
        out->status = 0;
        out->ret_code = rc;
        out->out_hash = ctx.h;
        out->out_len = ctx.total_len;
        memcpy(out->preview, ctx.preview, 64);
        return;
    }

    if (mode == 2u) {
        /* Mode 2: raw adversarial QOI bitstream into qoi_decode (clamping huge W*H to <= 4096 pixels) */
        uint8_t buf[260];
        size_t blen = (size - 1 > sizeof(buf)) ? sizeof(buf) : (size - 1);
        memcpy(buf, data + 1, blen);
        if (blen >= 12 && memcmp(buf, "qoif", 4) == 0) {
            /* Bound width & height <= 32 so fuzzer never OOMs on valid magic */
            uint32_t w = ((uint32_t)buf[4] << 24) | ((uint32_t)buf[5] << 16) | ((uint32_t)buf[6] << 8) | buf[7];
            uint32_t h = ((uint32_t)buf[8] << 24) | ((uint32_t)buf[9] << 16) | ((uint32_t)buf[10] << 8) | buf[11];
            if (w > 32u) { w = (w % 32u) + 1u; buf[4]=0; buf[5]=0; buf[6]=0; buf[7]=(uint8_t)w; }
            if (h > 32u) { h = (h % 32u) + 1u; buf[8]=0; buf[9]=0; buf[10]=0; buf[11]=(uint8_t)h; }
        }
        int req_ch = (data[0] & 4u) ? 4 : ((data[0] & 8u) ? 3 : 0);
        qoi_desc desc;
        memset(&desc, 0, sizeof(desc));
        void *dec = qoi_decode(buf, (int)blen, &desc, req_ch);
        int64_t rc = -1;
        if (dec) {
            size_t out_ch = req_ch ? (size_t)req_ch : (size_t)desc.channels;
            size_t dsz = (size_t)desc.width * (size_t)desc.height * out_ch;
            rc = (int64_t)dsz;
            ctx_feed_u32(&ctx, desc.width);
            ctx_feed_u32(&ctx, desc.height);
            ctx_feed(&ctx, &desc.channels, 1);
            ctx_feed(&ctx, &desc.colorspace, 1);
            ctx_feed(&ctx, (const uint8_t *)dec, dsz);
            free(dec);
        }
        out->status = 0;
        out->ret_code = rc;
        out->out_hash = ctx.h;
        out->out_len = ctx.total_len;
        memcpy(out->preview, ctx.preview, 64);
        return;
    }

    /* Mode 3: invalid descriptor validation */
    qoi_desc bad = { (uint32_t)(data[1] & 3u), (uint32_t)(data[2] & 3u), (uint8_t)(data[3] & 7u), (uint8_t)((data[3] >> 3) & 3u) };
    uint8_t dummy[64] = {0};
    int out_len = 0;
    void *enc = qoi_encode(dummy, &bad, &out_len);
    int64_t rc = enc ? (int64_t)out_len : -1;
    if (enc) {
        ctx_feed(&ctx, (const uint8_t *)enc, (size_t)out_len);
        free(enc);
    }
    out->status = 0;
    out->ret_code = rc;
    out->out_hash = ctx.h;
    out->out_len = ctx.total_len;
    memcpy(out->preview, ctx.preview, 64);
}
