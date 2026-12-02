#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "heatshrink_encoder.h"
#include "heatshrink_decoder.h"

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

    uint8_t mode = data[0] & 3u;
    uint8_t win_sz2 = (uint8_t)(4u + (data[1] % 6u));       /* 4..9 */
    uint8_t la_sz2 = (uint8_t)(3u + (data[2] % (win_sz2 - 3u))); /* 3..win_sz2-1 */
    size_t poll_chunk = (data[0] & 4u) ? 7u : 64u;
    const uint8_t *payload = data + 3;
    size_t plen = size - 3;

    if (mode == 0u || mode == 1u) {
        /* Mode 0: encode only (exact compressed bitstream comparison);
           Mode 1: encode then decode round-trip! */
        heatshrink_encoder *hse = heatshrink_encoder_alloc(win_sz2, la_sz2);
        if (!hse) {
            out->status = 0;
            out->ret_code = -1;
            out->out_hash = ctx.h;
            out->out_len = 0;
            return;
        }
        uint8_t comp[1024];
        size_t comp_len = 0;
        size_t sunk_total = 0;
        uint8_t tmp[64];
        int guard = 0;
        while (sunk_total < plen && guard++ < 512) {
            size_t sunk = 0;
            size_t step = (plen - sunk_total > 19u) ? 19u : (plen - sunk_total);
            heatshrink_encoder_sink(hse, (uint8_t *)(payload + sunk_total), step, &sunk);
            sunk_total += sunk;
            HSE_poll_res pres;
            do {
                size_t got = 0;
                pres = heatshrink_encoder_poll(hse, tmp, poll_chunk, &got);
                if (got > 0 && comp_len + got <= sizeof(comp)) {
                    memcpy(comp + comp_len, tmp, got);
                    comp_len += got;
                }
            } while (pres == HSER_POLL_MORE && guard++ < 512);
        }
        int fguard = 0;
        while (heatshrink_encoder_finish(hse) == HSER_FINISH_MORE && fguard++ < 256) {
            size_t got = 0;
            heatshrink_encoder_poll(hse, tmp, poll_chunk, &got);
            if (got > 0 && comp_len + got <= sizeof(comp)) {
                memcpy(comp + comp_len, tmp, got);
                comp_len += got;
            }
        }
        heatshrink_encoder_free(hse);

        ctx_feed(&ctx, comp, comp_len);
        if (mode == 1u) {
            uint16_t ibuf = (uint16_t)(16u + (data[0] & 0x38u));
            heatshrink_decoder *hsd = heatshrink_decoder_alloc(ibuf, win_sz2, la_sz2);
            if (hsd) {
                size_t dsunk = 0;
                int dguard = 0;
                while (dsunk < comp_len && dguard++ < 512) {
                    size_t s = 0;
                    heatshrink_decoder_sink(hsd, comp + dsunk, comp_len - dsunk, &s);
                    dsunk += s;
                    HSD_poll_res pr;
                    do {
                        size_t got = 0;
                        pr = heatshrink_decoder_poll(hsd, tmp, poll_chunk, &got);
                        if (got > 0) ctx_feed(&ctx, tmp, got);
                    } while (pr == HSDR_POLL_MORE && dguard++ < 512);
                }
                int dfg = 0;
                while (heatshrink_decoder_finish(hsd) == HSDR_FINISH_MORE && dfg++ < 256) {
                    size_t got = 0;
                    heatshrink_decoder_poll(hsd, tmp, poll_chunk, &got);
                    if (got > 0) ctx_feed(&ctx, tmp, got);
                }
                heatshrink_decoder_free(hsd);
            }
        }
        out->status = 0;
        out->ret_code = (int64_t)comp_len;
        out->out_hash = ctx.h;
        out->out_len = ctx.total_len;
        memcpy(out->preview, ctx.preview, 64);
        return;
    }

    if (mode == 2u) {
        /* Mode 2: raw adversarial bitstream directly into decoder */
        uint16_t ibuf = (uint16_t)(16u + (data[0] & 0x38u));
        heatshrink_decoder *hsd = heatshrink_decoder_alloc(ibuf, win_sz2, la_sz2);
        if (!hsd) {
            out->status = 0;
            out->ret_code = -1;
            out->out_hash = ctx.h;
            out->out_len = 0;
            return;
        }
        uint8_t tmp[64];
        size_t dsunk = 0;
        size_t dec_total = 0;
        int guard = 0;
        while (dsunk < plen && dec_total < 2048 && guard++ < 512) {
            size_t s = 0;
            heatshrink_decoder_sink(hsd, (uint8_t *)(payload + dsunk), plen - dsunk, &s);
            dsunk += s;
            HSD_poll_res pr;
            do {
                size_t got = 0;
                pr = heatshrink_decoder_poll(hsd, tmp, poll_chunk, &got);
                if (got > 0) {
                    size_t take = (dec_total + got > 2048) ? (2048 - dec_total) : got;
                    ctx_feed(&ctx, tmp, take);
                    dec_total += take;
                }
            } while (pr == HSDR_POLL_MORE && dec_total < 2048 && guard++ < 512);
        }
        int dfg = 0;
        while (heatshrink_decoder_finish(hsd) == HSDR_FINISH_MORE && dec_total < 2048 && dfg++ < 256) {
            size_t got = 0;
            heatshrink_decoder_poll(hsd, tmp, poll_chunk, &got);
            if (got > 0) {
                size_t take = (dec_total + got > 2048) ? (2048 - dec_total) : got;
                ctx_feed(&ctx, tmp, take);
                dec_total += take;
            }
        }
        heatshrink_decoder_free(hsd);
        out->status = 0;
        out->ret_code = (int64_t)dec_total;
        out->out_hash = ctx.h;
        out->out_len = ctx.total_len;
        memcpy(out->preview, ctx.preview, 64);
        return;
    }

    /* Mode 3: invalid parameter validation + reset() behavior */
    uint8_t bad_w = data[1] & 0x1Fu;
    uint8_t bad_l = data[2] & 0x1Fu;
    heatshrink_encoder *e = heatshrink_encoder_alloc(bad_w, bad_l);
    heatshrink_decoder *d = heatshrink_decoder_alloc((uint16_t)(data[0] & 3u ? 32 : 0), bad_w, bad_l);
    int64_t code = (e ? 1 : 0) + (d ? 2 : 0);
    if (e) { heatshrink_encoder_reset(e); heatshrink_encoder_free(e); }
    if (d) { heatshrink_decoder_reset(d); heatshrink_decoder_free(d); }
    uint8_t tag = (uint8_t)code;
    ctx_feed(&ctx, &tag, 1);
    out->status = 0;
    out->ret_code = code;
    out->out_hash = ctx.h;
    out->out_len = ctx.total_len;
    memcpy(out->preview, ctx.preview, 64);
}
