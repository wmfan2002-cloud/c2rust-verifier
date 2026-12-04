#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include "re.h"

typedef struct {
    int32_t status;
    int64_t ret_code;
    uint64_t out_hash;
    uint32_t out_len;
    uint8_t preview[64];
    char note[128];
} DiffOutcome;

static uint64_t fnv64_u32(uint64_t h, uint32_t v) {
    for (int i = 0; i < 4; i++) {
        h ^= (uint64_t)((v >> (i * 8)) & 0xffu);
        h *= 1099511628211ULL;
    }
    return h;
}

/* Map raw byte into printable ASCII (0x09..0x7E) so C isdigit/isalpha/isspace have zero signed-char UB */
static char to_safe_ascii(uint8_t b) {
    uint8_t m = b & 0x7Fu;
    if (m == 0) return 'a';
    if (m < 0x20 && m != '\t' && m != '\n' && m != '\r') return (char)(0x20 + (m & 0x1F));
    if (m == 0x7F) return '~';
    return (char)m;
}

void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    uint64_t h = 14695981039346656037ULL;
    if (size < 2) {
        out->status = 0;
        out->ret_code = 0;
        out->out_hash = h;
        out->out_len = 0;
        return;
    }

    size_t pat_len = (size_t)(data[0] % 26u);
    if (pat_len > size - 1) pat_len = size - 1;
    size_t txt_len = size - 1 - pat_len;
    if (txt_len > 64) txt_len = 64;

    char pat[32];
    char txt[80];
    for (size_t i = 0; i < pat_len; i++) pat[i] = to_safe_ascii(data[1 + i]);
    pat[pat_len] = '\0';
    for (size_t i = 0; i < txt_len; i++) txt[i] = to_safe_ascii(data[1 + pat_len + i]);
    txt[txt_len] = '\0';

    /* Avoid catastrophic backtracking from stacked quantifiers (** / ++ / *+) */
    for (size_t i = 1; i < pat_len; i++) {
        char prev = pat[i - 1], cur = pat[i];
        if ((prev == '*' || prev == '+' || prev == '?') && (cur == '*' || cur == '+' || cur == '?')) {
            pat[i] = 'a';
        }
    }

    int mlen = 0;
    int idx = re_match(pat, txt, &mlen);

    /* Compare (idx, effective_len) where effective_len is mlen if idx >= 0 else -1 */
    int eff_len = (idx >= 0) ? mlen : -1;
    h = fnv64_u32(h, (uint32_t)(int32_t)idx);
    h = fnv64_u32(h, (uint32_t)(int32_t)eff_len);

    out->status = 0;
    out->ret_code = (int64_t)idx;
    out->out_hash = h;
    out->out_len = 8;
    int32_t v0 = (int32_t)idx, v1 = (int32_t)eff_len;
    memcpy(out->preview, &v0, 4);
    memcpy(out->preview + 4, &v1, 4);
}
