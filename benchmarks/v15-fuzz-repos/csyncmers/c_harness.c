#include <stdint.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include "closed_syncmers.h"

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
    if (size < 4) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    int s_val = 2 + (int)(data[0] % 10u);        /* 2..11 */
    int k_val = s_val + 1 + (int)(data[1] % 12u); /* s+1 .. s+12 */
    int slen = (int)(size - 2u);
    if (slen > 200) slen = 200;

    static const char alphabet[10] = { 'A', 'C', 'G', 'T', 'a', 'c', 'g', 't', 'N', 'A' };
    char seq[208];
    for (int i = 0; i < slen; i++) {
        uint8_t b = data[2 + i];
        seq[i] = alphabet[b % 10u];
    }
    seq[slen] = '\0';

    MinimizerResult results[256];
    int num_results = 0;
    compute_closed_syncmers(seq, slen, k_val, s_val, results, &num_results);

    uint32_t nr = (uint32_t)num_results;
    h = fnv64_feed(h, &nr, sizeof(nr));
    uint8_t pv[64];
    size_t pv_len = 0;
    for (int i = 0; i < num_results; i++) {
        uint64_t lo = (uint64_t)results[i].minimizer_hash;
        uint64_t hi = (uint64_t)(results[i].minimizer_hash >> 64);
        uint32_t kp = (uint32_t)results[i].kmer_position;
        uint32_t sp = (uint32_t)results[i].smer_position;
        h = fnv64_feed(h, &lo, sizeof(lo));
        h = fnv64_feed(h, &hi, sizeof(hi));
        h = fnv64_feed(h, &kp, sizeof(kp));
        h = fnv64_feed(h, &sp, sizeof(sp));
        if (pv_len + 4 <= 64) {
            pv[pv_len++] = (uint8_t)(kp & 0xff);
            pv[pv_len++] = (uint8_t)(sp & 0xff);
            pv[pv_len++] = (uint8_t)(lo & 0xff);
            pv[pv_len++] = (uint8_t)((lo >> 8) & 0xff);
        }
    }

    out->status = 0;
    out->ret_code = (int64_t)num_results;
    out->out_hash = h;
    out->out_len = (uint32_t)pv_len;
    if (pv_len > 0) memcpy(out->preview, pv, pv_len);
}
