#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#ifndef BZ_NO_STDIO
#define BZ_NO_STDIO
#endif
#include "bzlib.h"

void bz_internal_error(int errcode) {
    (void)errcode;
    abort();
}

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
    if (size < 3) {
        /* Test version + invalid parameter branches */
        const char *ver = BZ2_bzlibVersion();
        h = fnv64_feed(h, ver, strlen(ver));
        char dst[16];
        unsigned int dlen = sizeof(dst);
        int rc1 = BZ2_bzBuffToBuffCompress(dst, &dlen, (char *)"a", 1, 0, 0, 0);
        int rc2 = BZ2_bzBuffToBuffDecompress(dst, &dlen, (char *)"bad", 3, 2, 0);
        h = fnv64_feed(h, &rc1, sizeof(rc1));
        h = fnv64_feed(h, &rc2, sizeof(rc2));
        out->status = 0;
        out->ret_code = (int64_t)(rc1 * 100 + rc2);
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    uint8_t mode = data[0] % 3u;
    int block_sz = 1 + (int)(data[1] % 2u); /* 1 or 2 (fast & exercises param check) */
    int expand_large = ((data[1] & 4u) != 0 && mode == 0) ? 1 : 0;
    int work_factor = (data[2] % 5u == 0) ? 1 : (int)(data[2] % 60u);
    const uint8_t *payload = data + 3;
    size_t plen = size - 3;
    if (plen > 3500) plen = 3500;

    static uint8_t large_buf[14000];
    if (expand_large && plen > 0) {
        /* Deterministically expand payload > 10,000 bytes to exercise bzip2 mainSort/mainQSort3 */
        size_t target = 11500u + (size_t)(data[2] * 9u);
        if (target > sizeof(large_buf)) target = sizeof(large_buf);
        uint32_t mix = (uint32_t)data[1] * 2654435761u + (uint32_t)data[2];
        int add_jitter = ((data[1] & 8u) != 0) ? 1 : 0;
        for (size_t i = 0; i < target; i++) {
            uint8_t b = payload[i % plen];
            if (add_jitter) {
                mix = mix * 1664525u + 1013904223u;
                b ^= (uint8_t)((mix >> 24) & 0x3fu);
            }
            large_buf[i] = b;
        }
        payload = large_buf;
        plen = target;
    }

    static char comp_buf[24576];
    static char decomp_buf[24576];

    if (mode == 0) {
        /* Mode 0: BuffToBuff compress -> decompress (small=0 and small=1) + small-outbuf test */
        unsigned int clen = sizeof(comp_buf);
        int rc_c = BZ2_bzBuffToBuffCompress(
            comp_buf, &clen, (char *)payload, (unsigned int)plen,
            block_sz, 0, work_factor
        );
        h = fnv64_feed(h, &rc_c, sizeof(rc_c));
        h = fnv64_feed(h, &clen, sizeof(clen));
        if (rc_c == BZ_OK) {
            h = fnv64_feed(h, comp_buf, clen);
            /* Fast decompress (small=0) */
            unsigned int dlen0 = sizeof(decomp_buf);
            int rc_d0 = BZ2_bzBuffToBuffDecompress(decomp_buf, &dlen0, comp_buf, clen, 0, 0);
            h = fnv64_feed(h, &rc_d0, sizeof(rc_d0));
            h = fnv64_feed(h, &dlen0, sizeof(dlen0));
            if (rc_d0 == BZ_OK) h = fnv64_feed(h, decomp_buf, dlen0);

            /* Small-memory decompress (small=1) */
            unsigned int dlen1 = sizeof(decomp_buf);
            int rc_d1 = BZ2_bzBuffToBuffDecompress(decomp_buf, &dlen1, comp_buf, clen, 1, 0);
            h = fnv64_feed(h, &rc_d1, sizeof(rc_d1));
            h = fnv64_feed(h, &dlen1, sizeof(dlen1));
            if (rc_d1 == BZ_OK) h = fnv64_feed(h, decomp_buf, dlen1);

            /* Outbuff-full edge test when payload > 0 */
            if (plen > 0) {
                unsigned int tiny = 1;
                char tbuf[4];
                int rc_full = BZ2_bzBuffToBuffDecompress(tbuf, &tiny, comp_buf, clen, 0, 0);
                h = fnv64_feed(h, &rc_full, sizeof(rc_full));
            }

            out->status = 0;
            out->ret_code = ((int64_t)rc_c << 24) | ((int64_t)rc_d0 << 12) | (int64_t)clen;
            out->out_hash = h;
            out->out_len = clen;
            uint32_t pv = clen < 64u ? clen : 64u;
            memcpy(out->preview, comp_buf, pv);
            return;
        }
        out->status = 0;
        out->ret_code = rc_c;
        out->out_hash = h;
        out->out_len = 0;
        return;
    } else if (mode == 1) {
        /* Mode 1: Raw / mutated decompression oracle (small=0 and small=1) */
        unsigned int dlen0 = sizeof(decomp_buf);
        int rc_d0 = BZ2_bzBuffToBuffDecompress(decomp_buf, &dlen0, (char *)payload, (unsigned int)plen, 0, 0);
        h = fnv64_feed(h, &rc_d0, sizeof(rc_d0));
        if (rc_d0 == BZ_OK) {
            h = fnv64_feed(h, &dlen0, sizeof(dlen0));
            h = fnv64_feed(h, decomp_buf, dlen0);
        }
        unsigned int dlen1 = sizeof(decomp_buf);
        int rc_d1 = BZ2_bzBuffToBuffDecompress(decomp_buf, &dlen1, (char *)payload, (unsigned int)plen, 1, 0);
        h = fnv64_feed(h, &rc_d1, sizeof(rc_d1));
        if (rc_d1 == BZ_OK) {
            h = fnv64_feed(h, &dlen1, sizeof(dlen1));
            h = fnv64_feed(h, decomp_buf, dlen1);
        }
        out->status = 0;
        out->ret_code = (int64_t)rc_d0 * 1000 + (int64_t)rc_d1;
        out->out_hash = h;
        out->out_len = (rc_d0 == BZ_OK) ? dlen0 : 0u;
        if (rc_d0 == BZ_OK) {
            uint32_t pv = dlen0 < 64u ? dlen0 : 64u;
            memcpy(out->preview, decomp_buf, pv);
        }
        return;
    } else {
        /* Mode 2: Streaming BZ2_bzCompress (BZ_RUN + BZ_FLUSH + BZ_FINISH) + streaming BZ2_bzDecompress */
        bz_stream cs;
        memset(&cs, 0, sizeof(cs));
        int rci = BZ2_bzCompressInit(&cs, block_sz, 0, work_factor);
        h = fnv64_feed(h, &rci, sizeof(rci));
        size_t clen = 0;
        if (rci == BZ_OK) {
            size_t half = plen / 2;
            size_t in_off = 0;
            /* Phase 1: feed first half with BZ_RUN */
            while (in_off < half && clen < sizeof(comp_buf)) {
                size_t step = half - in_off;
                if (step > 37) step = 37;
                cs.next_in = (char *)(payload + in_off);
                cs.avail_in = (unsigned int)step;
                cs.next_out = comp_buf + clen;
                cs.avail_out = (unsigned int)(sizeof(comp_buf) - clen < 32 ? sizeof(comp_buf) - clen : 32);
                int r = BZ2_bzCompress(&cs, BZ_RUN);
                in_off += step - cs.avail_in;
                clen = (size_t)(cs.next_out - comp_buf);
                h = fnv64_feed(h, &r, sizeof(r));
                if (r != BZ_RUN_OK) break;
            }
            /* Phase 2: BZ_FLUSH */
            for (int guard = 0; guard < 256 && clen < sizeof(comp_buf); guard++) {
                cs.next_in = (char *)(payload + half);
                cs.avail_in = 0;
                cs.next_out = comp_buf + clen;
                cs.avail_out = (unsigned int)(sizeof(comp_buf) - clen < 24 ? sizeof(comp_buf) - clen : 24);
                int r = BZ2_bzCompress(&cs, BZ_FLUSH);
                clen = (size_t)(cs.next_out - comp_buf);
                if (r == BZ_RUN_OK) break;
                if (r != BZ_FLUSH_OK) break;
            }
            /* Phase 3: feed second half + BZ_FINISH */
            in_off = half;
            for (int guard = 0; guard < 512 && clen < sizeof(comp_buf); guard++) {
                cs.next_in = (char *)(payload + in_off);
                cs.avail_in = (unsigned int)(plen - in_off);
                cs.next_out = comp_buf + clen;
                cs.avail_out = (unsigned int)(sizeof(comp_buf) - clen < 29 ? sizeof(comp_buf) - clen : 29);
                int r = BZ2_bzCompress(&cs, BZ_FINISH);
                in_off = plen - cs.avail_in;
                clen = (size_t)(cs.next_out - comp_buf);
                if (r == BZ_STREAM_END) break;
                if (r != BZ_FINISH_OK) break;
            }
            int rce = BZ2_bzCompressEnd(&cs);
            h = fnv64_feed(h, &rce, sizeof(rce));
        }

        /* Now streaming decompress in small chunks */
        bz_stream ds;
        memset(&ds, 0, sizeof(ds));
        int small_flag = (int)(data[1] & 1u);
        int rdi = BZ2_bzDecompressInit(&ds, 0, small_flag);
        size_t dlen = 0;
        int last_rd = rdi;
        if (rdi == BZ_OK) {
            size_t in_off = 0;
            for (int guard = 0; guard < 1024 && dlen < sizeof(decomp_buf); guard++) {
                size_t in_step = clen - in_off;
                if (in_step > 19) in_step = 19;
                size_t out_step = sizeof(decomp_buf) - dlen;
                if (out_step > 23) out_step = 23;
                ds.next_in = comp_buf + in_off;
                ds.avail_in = (unsigned int)in_step;
                ds.next_out = decomp_buf + dlen;
                ds.avail_out = (unsigned int)out_step;
                last_rd = BZ2_bzDecompress(&ds);
                in_off += in_step - ds.avail_in;
                dlen = (size_t)(ds.next_out - decomp_buf);
                if (last_rd != BZ_OK) break;
            }
            int rde = BZ2_bzDecompressEnd(&ds);
            h = fnv64_feed(h, &rde, sizeof(rde));
        }
        uint32_t dlen32 = (uint32_t)dlen;
        h = fnv64_feed(h, &last_rd, sizeof(last_rd));
        h = fnv64_feed(h, &dlen32, sizeof(dlen32));
        if (dlen > 0) h = fnv64_feed(h, decomp_buf, dlen);

        out->status = 0;
        out->ret_code = ((int64_t)last_rd << 20) | (int64_t)dlen;
        out->out_hash = h;
        out->out_len = dlen32;
        uint32_t pv = dlen32 < 64u ? dlen32 : 64u;
        if (pv > 0) memcpy(out->preview, decomp_buf, pv);
    }
}
