#include <stdint.h>
#include <stddef.h>
#include <string.h>
#define XXH_STATIC_LINKING_ONLY
#include "xxhash.h"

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
    uint64_t seed64 = 0;
    uint32_t seed32 = 0;
    const uint8_t *payload = data;
    size_t plen = size;
    size_t chunk_step = 17;

    if (size >= 9) {
        memcpy(&seed64, data, 8);
        seed32 = (uint32_t)(seed64 & 0xffffffffu);
        chunk_step = 1u + (size_t)(data[8] % 97u);
        payload = data + 9;
        plen = size - 9;
    }

    uint8_t secret[192];
    for (size_t i = 0; i < sizeof(secret); i++) {
        uint8_t b = (plen > 0) ? payload[i % plen] : (uint8_t)i;
        secret[i] = (uint8_t)(b ^ (uint8_t)(i * 31u + 7u));
    }

    /* 1. XXH32 one-shot + canonical + streaming + copyState */
    XXH32_hash_t h32 = XXH32(payload, plen, seed32);
    XXH32_canonical_t c32;
    XXH32_canonicalFromHash(&c32, h32);
    XXH32_hash_t h32_rt = XXH32_hashFromCanonical(&c32);

    XXH32_state_t *s32 = XXH32_createState();
    XXH32_state_t *s32_copy = XXH32_createState();
    XXH32_reset(s32, seed32);
    for (size_t off = 0; off < plen; ) {
        size_t take = (plen - off < chunk_step) ? (plen - off) : chunk_step;
        XXH32_update(s32, payload + off, take);
        off += take;
    }
    XXH32_copyState(s32_copy, s32);
    XXH32_hash_t h32_st = XXH32_digest(s32_copy);
    XXH32_freeState(s32);
    XXH32_freeState(s32_copy);

    /* 2. XXH64 one-shot + canonical + streaming + copyState */
    XXH64_hash_t h64 = XXH64(payload, plen, seed64);
    XXH64_canonical_t c64;
    XXH64_canonicalFromHash(&c64, h64);
    XXH64_hash_t h64_rt = XXH64_hashFromCanonical(&c64);

    XXH64_state_t *s64 = XXH64_createState();
    XXH64_state_t *s64_copy = XXH64_createState();
    XXH64_reset(s64, seed64);
    for (size_t off = 0; off < plen; ) {
        size_t take = (plen - off < chunk_step) ? (plen - off) : chunk_step;
        XXH64_update(s64, payload + off, take);
        off += take;
    }
    XXH64_copyState(s64_copy, s64);
    XXH64_hash_t h64_st = XXH64_digest(s64_copy);
    XXH64_freeState(s64);
    XXH64_freeState(s64_copy);

    /* 3. XXH3 64-bit: default, seed, secret, secret+seed, streaming */
    XXH64_hash_t x3_def = XXH3_64bits(payload, plen);
    XXH64_hash_t x3_seed = XXH3_64bits_withSeed(payload, plen, seed64);
    XXH64_hash_t x3_sec = XXH3_64bits_withSecret(payload, plen, secret, sizeof(secret));
    XXH64_hash_t x3_ss = XXH3_64bits_withSecretandSeed(payload, plen, secret, sizeof(secret), seed64);

    XXH3_state_t *s3 = XXH3_createState();
    XXH3_state_t *s3_copy = XXH3_createState();
    uint8_t st_mode = (size > 0) ? (data[0] & 3u) : 0u;
    if (st_mode == 0) XXH3_64bits_reset(s3);
    else if (st_mode == 1) XXH3_64bits_reset_withSeed(s3, seed64);
    else if (st_mode == 2) XXH3_64bits_reset_withSecret(s3, secret, sizeof(secret));
    else XXH3_64bits_reset_withSecretandSeed(s3, secret, sizeof(secret), seed64);
    for (size_t off = 0; off < plen; ) {
        size_t take = (plen - off < chunk_step) ? (plen - off) : chunk_step;
        XXH3_64bits_update(s3, payload + off, take);
        off += take;
    }
    XXH3_copyState(s3_copy, s3);
    XXH64_hash_t x3_st = XXH3_64bits_digest(s3_copy);

    /* 4. XXH3 128-bit: default, seed, secret, secret+seed, streaming, canonical, cmp */
    XXH128_hash_t x128_def = XXH3_128bits(payload, plen);
    XXH128_hash_t x128_seed = XXH3_128bits_withSeed(payload, plen, seed64);
    XXH128_hash_t x128_sec = XXH3_128bits_withSecret(payload, plen, secret, sizeof(secret));
    XXH128_hash_t x128_ss = XXH3_128bits_withSecretandSeed(payload, plen, secret, sizeof(secret), seed64);
    XXH128_canonical_t c128;
    XXH128_canonicalFromHash(&c128, x128_seed);
    XXH128_hash_t x128_rt = XXH128_hashFromCanonical(&c128);
    int32_t eq128 = XXH128_isEqual(x128_seed, x128_rt);
    int32_t cmp128 = XXH128_cmp(&x128_def, &x128_seed);

    if (st_mode == 0) XXH3_128bits_reset(s3);
    else if (st_mode == 1) XXH3_128bits_reset_withSeed(s3, seed64);
    else if (st_mode == 2) XXH3_128bits_reset_withSecret(s3, secret, sizeof(secret));
    else XXH3_128bits_reset_withSecretandSeed(s3, secret, sizeof(secret), seed64);
    for (size_t off = 0; off < plen; ) {
        size_t take = (plen - off < chunk_step) ? (plen - off) : chunk_step;
        XXH3_128bits_update(s3, payload + off, take);
        off += take;
    }
    XXH128_hash_t x128_st = XXH3_128bits_digest(s3);
    XXH3_freeState(s3);
    XXH3_freeState(s3_copy);

    uint64_t results[18] = {
        (uint64_t)h32, (uint64_t)h32_rt, (uint64_t)h32_st,
        h64, h64_rt, h64_st,
        x3_def, x3_seed, x3_sec, x3_ss, x3_st,
        x128_def.low64, x128_def.high64,
        x128_seed.low64, x128_seed.high64,
        x128_sec.low64 ^ x128_ss.low64 ^ x128_rt.low64,
        x128_st.low64 ^ x128_st.high64,
        (uint64_t)(uint32_t)eq128 ^ ((uint64_t)(uint32_t)cmp128 << 32)
    };
    h = fnv64_feed(h, results, sizeof(results));
    h = fnv64_feed(h, c32.digest, sizeof(c32.digest));
    h = fnv64_feed(h, c64.digest, sizeof(c64.digest));
    h = fnv64_feed(h, c128.digest, sizeof(c128.digest));

    out->status = 0;
    out->ret_code = (int64_t)(h32 ^ (uint32_t)(h64 ^ x3_def ^ x128_st.low64));
    out->out_hash = h;
    out->out_len = 64;
    memcpy(out->preview, results, 64);
}
