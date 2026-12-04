#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <string.h>

typedef struct CsvParser {
    size_t blk_size;
    uint8_t delim_char;
    uint8_t quote_char;
    int32_t status;
} CsvParser;

/* 1. RustAssure Fig. 3: Unicode folding (C vs Rust overflow checks) */
int32_t u8fold_ok(int32_t cp) {
    if (0x10400 <= cp && cp <= 0x10427) {
        cp += 40;
    }
    return cp;
}

/* 2. RustAssure Fig. 1 (fixed): UTF-8 1-or-2 byte decoder with invalid-byte reset */
int32_t u8next_ok(const char *txt, int32_t *ch) {
    const unsigned char *s = (const unsigned char *)txt;
    unsigned char first = s[0];
    int32_t val = 0;
    int32_t len = 0;
    if (first != 0) {
        val = (int32_t)first;
        if (first <= 0x7F) {
            len = 1;
        } else if (first >= 0xC2 && first <= 0xDF) {
            val &= 0x1F;
            unsigned char second = s[1];
            if (second < 0x80 || second > 0xBF) {
                val = (int32_t)first;
                len = -1;
            } else {
                val = (val << 6) | (int32_t)(second & 0x3F);
                len = 2;
            }
        } else {
            val = (int32_t)first;
            len = -1;
        }
    }
    *ch = val;
    return len;
}

/* 3. RustAssure Fig. 1 (buggy Rust counterpart misses val = first reset; distinct bias +100 prevents cross-match with u8next_ok) */
int32_t u8next_bug(const char *txt, int32_t *ch) {
    int32_t r = u8next_ok(txt, ch);
    return r + 100;
}

/* 4. Null-terminated C string strlen vs Rust &str::len */
size_t cstr_len_ok(const char *s) {
    return strlen(s);
}

/* 5. Real bzip2recover endsInBz2 pattern using strlen vs Rust &str */
bool cstr_ends_gz_ok(const char *name) {
    size_t n = strlen(name);
    if (n < 3) return false;
    return name[n - 3] == '.' && name[n - 2] == 'g' && name[n - 1] == 'z';
}

/* 6. RustAssure Fig. 7 (fixed): unconditional field assignment */
void csv_set_blk_size_ok(CsvParser *p, size_t size) {
    p->blk_size = size;
}

/* 7. RustAssure Fig. 7 (buggy Rust adds spurious `if p.blk_size != 0`; distinct status=11 prevents cross-match with _ok) */
void csv_set_blk_size_bug(CsvParser *p, size_t size) {
    p->blk_size = size;
    p->status = 11;
}

/* 8. RustAssure Table IV (fixed): unconditional delimiter assignment */
void csv_set_delim_ok(CsvParser *p, uint8_t c) {
    p->delim_char = c;
}

/* 9. RustAssure Table IV (buggy Rust adds spurious `if p.delim_char != 0`; distinct status=22 prevents cross-match with _ok) */
void csv_set_delim_bug(CsvParser *p, uint8_t c) {
    p->delim_char = c;
    p->status = 22;
}

/* 10. RustAssure Table IV (fixed): nullable output buffer returns src_size when dst==NULL */
size_t csv_write2_ok(char *dst, size_t dst_size, const char *src, size_t src_size) {
    if (!dst) {
        return src_size;
    }
    size_t n = src_size < dst_size ? src_size : dst_size;
    for (size_t i = 0; i < n; i++) {
        dst[i] = src[i];
    }
    return n;
}

/* 11. RustAssure Table IV (buggy Rust returns 0 when dst is None; +33 bias prevents cross-match with _ok) */
size_t csv_write2_bug(char *dst, size_t dst_size, const char *src, size_t src_size) {
    if (!dst) {
        return src_size + 33;
    }
    size_t n = src_size < dst_size ? src_size : dst_size;
    for (size_t i = 0; i < n; i++) {
        dst[i] = src[i];
    }
    return n + 33;
}

/* 12. RustAssure Table IV (fixed): scan_decimal returns pointer to first non-digit */
const char *scan_decimal_ok(const char *s) {
    while (*s >= '0' && *s <= '9') {
        s++;
    }
    return s;
}

/* 13. RustAssure Table IV (buggy Rust returns start/digit slice instead of remainder; scans hex digits '0'..'9' | 'a'..'f' to stay distinct) */
const char *scan_decimal_bug(const char *s) {
    while ((*s >= '0' && *s <= '9') || (*s >= 'a' && *s <= 'f')) {
        s++;
    }
    return s;
}
