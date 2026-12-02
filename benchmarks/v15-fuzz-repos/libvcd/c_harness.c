#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include "vcd.h"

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

/* Deterministic byte-to-VCD generator safe against C fscanf buffer overflows */
static size_t build_vcd_text(const uint8_t *data, size_t size, char *buf, size_t cap) {
    if (size < 4 || cap < 4096) return 0;
    uint8_t flags = data[0];
    size_t off = 0;
    const char *units[4] = { "ps", "ns", "us", "ms" };
    const char *sig_names[4] = { "clk", "data", "rst", "bus" };
    const char sig_ids[4] = { '!', '"', '#', '$' }; /* note: use ! " % & to avoid # and $ tokens */
    (void)sig_ids;
    const char safe_ids[4] = { '!', '"', '%', '&' };

    if (flags & 1u) {
        off += (size_t)snprintf(buf + off, cap - off, "$date\n  2026-01-%02u\n$end\n", (unsigned)(1u + (data[1] % 28u)));
    }
    if (flags & 2u) {
        off += (size_t)snprintf(buf + off, cap - off, "$version\n  vcd_sim_%u\n$end\n", (unsigned)(data[1] & 7u));
    }
    if (flags & 4u) {
        unsigned scale = (data[2] & 1u) ? 10u : 1u;
        off += (size_t)snprintf(buf + off, cap - off, "$timescale\n\t%u%s\n$end\n", scale, units[(data[2] >> 1) & 3u]);
    }
    if (flags & 8u) {
        off += (size_t)snprintf(buf + off, cap - off, "$comment\n  fuzz_hdr\n$end\n");
    }

    /* Top module scope */
    off += (size_t)snprintf(buf + off, cap - off, "$scope module top $end\n");
    unsigned n_sigs = 1u + (unsigned)(data[2] % 3u);
    if (n_sigs > 3u) n_sigs = 3u;
    for (unsigned s = 0; s < n_sigs; s++) {
        unsigned width = (s == 1u) ? 4u : 1u;
        off += (size_t)snprintf(buf + off, cap - off, "$var wire %u %c %s $end\n", width, safe_ids[s], sig_names[s]);
    }
    /* Optional inner module scope (ignored by C parser) */
    if (flags & 16u) {
        off += (size_t)snprintf(buf + off, cap - off, "$scope module sub $end\n$var wire 1 ( inner $end\n$upscope $end\n");
    }
    off += (size_t)snprintf(buf + off, cap - off, "$upscope $end\n$enddefinitions $end\n");

    if (flags & 32u) {
        off += (size_t)snprintf(buf + off, cap - off, "$dumpvars\n0!\n$end\n");
    }

    /* Optional unknown instruction or bad char to test error handling */
    if ((flags & 192u) == 192u) {
        off += (size_t)snprintf(buf + off, cap - off, "$bogus\n$end\n");
        return off;
    }

    uint32_t ts = 0;
    size_t pos = 3;
    unsigned events = 0;
    while (pos + 2 <= size && events < 16u && off + 64 < cap) {
        uint8_t step = data[pos++];
        uint8_t valb = data[pos++];
        if (step & 1u) {
            ts += (uint32_t)(1u + ((step >> 1) & 15u));
            off += (size_t)snprintf(buf + off, cap - off, "#%u\n", ts);
        }
        unsigned sidx = (unsigned)((step >> 5) % n_sigs);
        if (sidx == 1u) {
            /* 4-bit vector value */
            char bits[5];
            for (int b = 0; b < 4; b++) {
                uint8_t nib = (valb >> (b * 2)) & 3u;
                bits[b] = (nib == 0) ? '0' : (nib == 1) ? '1' : (nib == 2) ? 'x' : 'z';
            }
            bits[4] = '\0';
            off += (size_t)snprintf(buf + off, cap - off, "b%s %c\n", bits, safe_ids[sidx]);
        } else {
            const char sval[4] = { '0', '1', 'x', 'z' };
            off += (size_t)snprintf(buf + off, cap - off, "%c%c\n", sval[valb & 3u], safe_ids[sidx]);
        }
        events++;
    }
    return off;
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

    char vcd_buf[4096];
    size_t vlen = build_vcd_text(data, size, vcd_buf, sizeof(vcd_buf));
    char path[128];
    snprintf(path, sizeof(path), "/tmp/c2rust_v16_vcd_c_%d.vcd", (int)getpid());
    FILE *fp = fopen(path, "wb");
    if (!fp) {
        out->status = 2;
        return;
    }
    fwrite(vcd_buf, 1, vlen, fp);
    fclose(fp);

    vcd_t *vcd = vcd_read_from_path(path);
    unlink(path);
    if (!vcd) {
        int32_t ok = 0;
        h = fnv64_feed(h, &ok, sizeof(ok));
        out->status = 0;
        out->ret_code = -1;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    int32_t ok = 1;
    h = fnv64_feed(h, &ok, sizeof(ok));
    uint32_t sc = (uint32_t)vcd->signals_count;
    h = fnv64_feed(h, &sc, sizeof(sc));
    h = fnv64_feed(h, vcd->date, strlen(vcd->date));
    h = fnv64_feed(h, vcd->version, strlen(vcd->version));
    uint32_t tscale = (uint32_t)vcd->timescale.scale;
    h = fnv64_feed(h, &tscale, sizeof(tscale));
    h = fnv64_feed(h, vcd->timescale.unit, strlen(vcd->timescale.unit));

    char summary[64];
    size_t slen = 0;
    const char *qnames[4] = { "clk", "data", "rst", "missing" };
    uint32_t qts[4] = { 0u, 5u, 20u, 100u };
    int64_t hits = 0;
    for (int i = 0; i < 4; i++) {
        signal_t *sig = vcd_get_signal_by_name(vcd, qnames[i]);
        uint8_t present = sig ? 1u : 0u;
        h = fnv64_feed(h, &present, 1);
        if (sig) {
            uint32_t sz = (uint32_t)sig->size;
            uint32_t cc = (uint32_t)sig->changes_count;
            h = fnv64_feed(h, &sz, sizeof(sz));
            h = fnv64_feed(h, &cc, sizeof(cc));
            for (int t = 0; t < 4; t++) {
                char *val = vcd_signal_get_value_at_timestamp(sig, qts[t]);
                if (val) {
                    size_t vl = strlen(val);
                    uint8_t tag = 1u;
                    h = fnv64_feed(h, &tag, 1);
                    h = fnv64_feed(h, val, vl);
                    hits++;
                    if (slen + vl + 1 < sizeof(summary)) {
                        memcpy(summary + slen, val, vl);
                        slen += vl;
                        summary[slen++] = ';';
                    }
                } else {
                    uint8_t tag = 0u;
                    h = fnv64_feed(h, &tag, 1);
                }
            }
        }
    }

    free(vcd);
    out->status = 0;
    out->ret_code = (int64_t)sc * 100 + hits;
    out->out_hash = h;
    out->out_len = (uint32_t)slen;
    if (slen > 0) memcpy(out->preview, summary, slen < 64 ? slen : 64);
}
