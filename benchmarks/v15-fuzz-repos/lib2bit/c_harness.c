#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <math.h>
#include "2bit.h"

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

static void put_u32_le(uint8_t *buf, size_t *off, uint32_t v) {
    buf[(*off)++] = (uint8_t)(v & 0xffu);
    buf[(*off)++] = (uint8_t)((v >> 8) & 0xffu);
    buf[(*off)++] = (uint8_t)((v >> 16) & 0xffu);
    buf[(*off)++] = (uint8_t)((v >> 24) & 0xffu);
}

static size_t build_2bit_bytes(const uint8_t *data, size_t size, uint8_t *out_buf, size_t cap) {
    if (size < 4 || cap < 2048) return 0;
    uint8_t mode = data[0];
    uint32_t magic = (mode == 250) ? 0xDEADBEEFu : 0x1A412743u;
    uint32_t version = (mode == 251) ? 1u : 0u;
    uint32_t n_chroms = 1u + (uint32_t)(data[1] % 2u); /* 1 or 2 chroms: chr1, chr2 */

    size_t off = 0;
    put_u32_le(out_buf, &off, magic);
    put_u32_le(out_buf, &off, version);
    put_u32_le(out_buf, &off, n_chroms);
    put_u32_le(out_buf, &off, 0u);

    size_t offset_pos[2];
    const char *names[2] = { "chr1", "chr2" };
    for (uint32_t c = 0; c < n_chroms; c++) {
        out_buf[off++] = 4u;
        memcpy(out_buf + off, names[c], 4);
        off += 4;
        offset_pos[c] = off;
        put_u32_le(out_buf, &off, 0u);
    }

    size_t pos = 4;
    for (uint32_t c = 0; c < n_chroms; c++) {
        /* Patch chromosome offset */
        uint32_t coff = (uint32_t)off;
        size_t p = offset_pos[c];
        put_u32_le(out_buf, &p, coff);

        uint8_t b_len = (pos < size) ? data[pos++] : 24u;
        uint32_t dna_size = 4u + (uint32_t)(b_len % 96u);
        uint32_t n_blocks = (pos < size) ? (uint32_t)(data[pos++] % 3u) : 0u;
        uint32_t m_blocks = (pos < size) ? (uint32_t)(data[pos++] % 3u) : 0u;

        put_u32_le(out_buf, &off, dna_size);
        /* N-blocks (sorted non-overlapping inside [0, dna_size)) */
        put_u32_le(out_buf, &off, n_blocks);
        uint32_t nb_starts[3], nb_sizes[3];
        uint32_t cur = 0;
        for (uint32_t i = 0; i < n_blocks; i++) {
            uint8_t s = (pos < size) ? data[pos++] : (uint8_t)(i * 5u);
            uint8_t l = (pos < size) ? data[pos++] : 2u;
            uint32_t start = cur + (uint32_t)(s % 8u);
            if (start >= dna_size) start = dna_size - 1u;
            uint32_t len = 1u + (uint32_t)(l % 6u);
            if (start + len > dna_size) len = dna_size - start;
            nb_starts[i] = start;
            nb_sizes[i] = len;
            cur = start + len;
        }
        for (uint32_t i = 0; i < n_blocks; i++) put_u32_le(out_buf, &off, nb_starts[i]);
        for (uint32_t i = 0; i < n_blocks; i++) put_u32_le(out_buf, &off, nb_sizes[i]);

        /* Mask blocks (sorted non-overlapping) */
        put_u32_le(out_buf, &off, m_blocks);
        uint32_t mb_starts[3], mb_sizes[3];
        cur = 0;
        for (uint32_t i = 0; i < m_blocks; i++) {
            uint8_t s = (pos < size) ? data[pos++] : (uint8_t)(i * 7u);
            uint8_t l = (pos < size) ? data[pos++] : 3u;
            uint32_t start = cur + (uint32_t)(s % 10u);
            if (start >= dna_size) start = dna_size - 1u;
            uint32_t len = 1u + (uint32_t)(l % 8u);
            if (start + len > dna_size) len = dna_size - start;
            mb_starts[i] = start;
            mb_sizes[i] = len;
            cur = start + len;
        }
        for (uint32_t i = 0; i < m_blocks; i++) put_u32_le(out_buf, &off, mb_starts[i]);
        for (uint32_t i = 0; i < m_blocks; i++) put_u32_le(out_buf, &off, mb_sizes[i]);

        put_u32_le(out_buf, &off, 0u); /* reserved */
        uint32_t nbytes = (dna_size + 3u) / 4u;
        for (uint32_t i = 0; i < nbytes; i++) {
            out_buf[off++] = (pos < size) ? data[pos++] : (uint8_t)(i * 37u + c);
        }
    }
    return off;
}

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    uint64_t h = 14695981039346656037ULL;
    if (size < 6) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    uint8_t buf[2048];
    size_t flen = build_2bit_bytes(data, size, buf, sizeof(buf));
    char path[128];
    snprintf(path, sizeof(path), "/tmp/c2rust_v15_c_%d.2bit", (int)getpid());
    FILE *fp = fopen(path, "wb");
    if (!fp) {
        out->status = 2;
        return;
    }
    fwrite(buf, 1, flen, fp);
    fclose(fp);

    int store_masked = (data[2] & 1u) ? 1 : 0;
    TwoBit *tb = twobitOpen(path, store_masked);
    if (!tb) {
        unlink(path);
        int32_t open_ok = 0;
        h = fnv64_feed(h, &open_ok, sizeof(open_ok));
        out->status = 0;
        out->ret_code = -1;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    int32_t open_ok = 1;
    h = fnv64_feed(h, &open_ok, sizeof(open_ok));

    uint32_t len1 = twobitChromLen(tb, (char *)"chr1");
    uint32_t len_miss = twobitChromLen(tb, (char *)"chrX");
    h = fnv64_feed(h, &len1, sizeof(len1));
    h = fnv64_feed(h, &len_miss, sizeof(len_miss));

    /* Full sequence of chr1 */
    char *seq_full = twobitSequence(tb, (char *)"chr1", 0, 0);
    uint32_t full_len = 0;
    if (seq_full) {
        full_len = (uint32_t)strlen(seq_full);
        h = fnv64_feed(h, seq_full, full_len);
    }

    /* Sub-range sequence */
    uint32_t qstart = (len1 > 1) ? ((uint32_t)data[3] % len1) : 0u;
    uint32_t qend = qstart + 1u + (uint32_t)(data[2] % 20u);
    if (qend > len1) qend = len1;
    char *seq_sub = twobitSequence(tb, (char *)"chr1", qstart, qend);
    if (seq_sub) {
        h = fnv64_feed(h, seq_sub, strlen(seq_sub));
    }

    /* Base counts (fraction=0) and base fractions (fraction=1) */
    uint32_t *cnts = (uint32_t *)twobitBases(tb, (char *)"chr1", qstart, qend, 0);
    if (cnts) {
        h = fnv64_feed(h, cnts, 4 * sizeof(uint32_t));
        free(cnts);
    }
    double *fracs = (double *)twobitBases(tb, (char *)"chr1", 0, 0, 1);
    if (fracs) {
        int32_t qf[4];
        for (int i = 0; i < 4; i++) qf[i] = (int32_t)llround(fracs[i] * 100000.0);
        h = fnv64_feed(h, qf, sizeof(qf));
        free(fracs);
    }

    out->status = 0;
    out->ret_code = (int64_t)len1 * 1000 + (int64_t)full_len;
    out->out_hash = h;
    out->out_len = full_len;
    if (seq_full) {
        uint32_t pv = full_len < 64u ? full_len : 64u;
        memcpy(out->preview, seq_full, pv);
        free(seq_full);
    }
    if (seq_sub) free(seq_sub);
    twobitClose(tb);
    unlink(path);
}
