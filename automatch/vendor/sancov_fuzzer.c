/*
 * Portable SanitizerCoverage-Guided Differential Fuzzing Runtime (C-to-Rust Verifier v1.5)
 *
 * Works natively on macOS (Apple Clang) and Linux (Clang/GCC) using ONLY standard
 * `-fsanitize-coverage=trace-pc-guard` + `-fsanitize=address,undefined` (no external
 * libFuzzer archive required).
 *
 * Modes:
 *   1. Corpus Generation (`--generate-corpus <dir> --seed-dir <dir> --iters <N> ...`):
 *      Runs coverage-guided mutational fuzzing against the C oracle (`diff_c_oracle`),
 *      recording every coverage-expanding input into `<dir>` (deduplicated by FNV-1a-64
 *      content hash) while safely skipping C-oracle UB/crashes via sigsetjmp.
 *   2. Held-Out Differential Evaluation (`--eval-corpus <dir> --out <json> ...`):
 *      Executes every fixed, deduplicated input in `<dir>` side-by-side through
 *      `diff_c_oracle` and `diff_rust_candidate`, strictly classifying:
 *        - PASS (0): C ok, Rust ok, exact observable output & digest match
 *        - SEMANTIC_MISMATCH (1): C ok, Rust ok, observable output/digest differs
 *        - RUST_MEMORY_OR_PANIC (2): C ok, Rust panicked/crashed/OOB/ASan
 *        - C_ORACLE_UB_SKIPPED (3): C crashed/UB/explicit C-UB (never blamed on Rust)
 *
 * Harness ABI (implemented by the linked C + Rust differential harness):
 *   typedef struct {
 *       int32_t  status;      // 0 = OK, 1 = panic/crash, 2 = C UB/invalid input
 *       int64_t  ret_code;    // primary return code / length / scalar value
 *       uint64_t out_hash;    // FNV-1a-64 hash of full observable output buffer/state
 *       uint32_t out_len;     // length of observable output bytes
 *       uint8_t  preview[64]; // first 64 bytes of observable output for diagnostics
 *       char     note[128];   // optional short error/panic diagnostic
 *   } DiffOutcome;
 *
 *   void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out);
 *   void diff_rust_candidate(const uint8_t *data, size_t size, DiffOutcome *out);
 */

#include <dirent.h>
#include <errno.h>
#include <inttypes.h>
#include <setjmp.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define DIFF_OK 0
#define DIFF_CRASH_OR_PANIC 1
#define DIFF_C_UB_SKIP 2

typedef struct {
    int32_t status;
    int64_t ret_code;
    uint64_t out_hash;
    uint32_t out_len;
    uint8_t preview[64];
    char note[128];
} DiffOutcome;

extern void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out);
#ifdef DIFF_C_ONLY_STUB
void diff_rust_candidate(const uint8_t *data, size_t size, DiffOutcome *out) {
    (void)data;
    (void)size;
    if (out) memset(out, 0, sizeof(*out));
}
#else
extern void diff_rust_candidate(const uint8_t *data, size_t size, DiffOutcome *out);
#endif

/* -------- SanitizerCoverage 8-bit edge-hit feedback -------- */
#define COV_MAP_SIZE 65536u
static uint32_t g_num_guards = 0;
static uint8_t g_run_hits[COV_MAP_SIZE];
static uint8_t g_global_cov[COV_MAP_SIZE];
static bool g_cov_recording = false;

static inline uint8_t hit_bucket(uint8_t c) {
    if (c == 0) return 0;
    if (c == 1) return 1;
    if (c == 2) return 2;
    if (c == 3) return 4;
    if (c <= 7) return 8;
    if (c <= 15) return 16;
    if (c <= 31) return 32;
    if (c <= 127) return 64;
    return 128;
}

void __sanitizer_cov_trace_pc_guard_init(uint32_t *start, uint32_t *stop) {
    if (start == stop || *start) return;
    for (uint32_t *x = start; x < stop; x++) {
        uint32_t id = ++g_num_guards;
        *x = (id < COV_MAP_SIZE) ? id : (id % (COV_MAP_SIZE - 1u)) + 1u;
    }
}

void __sanitizer_cov_trace_pc_guard(uint32_t *guard) {
    if (!g_cov_recording) return;
    uint32_t idx = *guard;
    if (idx > 0 && idx < COV_MAP_SIZE) {
        if (g_run_hits[idx] < 255) g_run_hits[idx]++;
    }
}

static uint32_t commit_coverage(uint32_t *total_edges_out) {
    uint32_t new_bits = 0;
    uint32_t total_edges = 0;
    uint32_t limit = g_num_guards < COV_MAP_SIZE ? g_num_guards + 1u : COV_MAP_SIZE;
    for (uint32_t i = 1; i < limit; i++) {
        uint8_t b = hit_bucket(g_run_hits[i]);
        if (b && (g_global_cov[i] & b) == 0) {
            g_global_cov[i] |= b;
            new_bits++;
        }
        if (g_global_cov[i]) total_edges++;
    }
    if (total_edges_out) *total_edges_out = total_edges;
    return new_bits;
}

/* -------- Signal recovery guard for crashes -------- */
static sigjmp_buf g_jmp_env;
static volatile sig_atomic_t g_in_target = 0;
static volatile sig_atomic_t g_last_sig = 0;

static void crash_handler(int sig) {
    if (g_in_target) {
        g_last_sig = sig;
        g_in_target = 0;
        siglongjmp(g_jmp_env, sig ? sig : 1);
    }
    _exit(128 + sig);
}

static void install_signal_handlers(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = crash_handler;
    sigemptyset(&sa.sa_mask);
    sa.sa_flags = SA_NODEFER;
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    sigaction(SIGFPE, &sa, NULL);
    sigaction(SIGILL, &sa, NULL);
    sigaction(SIGABRT, &sa, NULL);
}

static int run_guarded(void (*fn)(const uint8_t *, size_t, DiffOutcome *),
                       const uint8_t *data, size_t size, DiffOutcome *out) {
    memset(out, 0, sizeof(*out));
    int sig = sigsetjmp(g_jmp_env, 1);
    if (sig != 0) {
        out->status = DIFF_CRASH_OR_PANIC;
        snprintf(out->note, sizeof(out->note), "signal_%d", sig);
        return sig;
    }
    g_in_target = 1;
    fn(data, size, out);
    g_in_target = 0;
    return 0;
}

/* -------- Fast FNV-1a-64 & SplitMix64 PRNG -------- */
static uint64_t fnv1a_64(const uint8_t *buf, size_t n) {
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)buf[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t g_rng = 0x9e3779b97f4a7c15ULL;
static inline uint64_t rng_next(void) {
    uint64_t z = (g_rng += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

/* -------- Corpus Storage -------- */
typedef struct {
    uint8_t *data;
    size_t len;
    uint64_t hash;
    char name[128];
} InputEntry;

typedef struct {
    InputEntry *items;
    size_t count;
    size_t cap;
} Corpus;

static bool corpus_has_hash(const Corpus *c, uint64_t h) {
    for (size_t i = 0; i < c->count; i++) {
        if (c->items[i].hash == h) return true;
    }
    return false;
}

static bool corpus_add(Corpus *c, const uint8_t *data, size_t len, const char *name) {
    uint64_t h = fnv1a_64(data, len);
    if (corpus_has_hash(c, h)) return false;
    if (c->count == c->cap) {
        size_t ncap = c->cap ? c->cap * 2 : 256;
        InputEntry *nitems = (InputEntry *)realloc(c->items, ncap * sizeof(InputEntry));
        if (!nitems) return false;
        c->items = nitems;
        c->cap = ncap;
    }
    uint8_t *copy = (uint8_t *)malloc(len ? len : 1);
    if (!copy) return false;
    if (len) memcpy(copy, data, len);
    InputEntry *e = &c->items[c->count++];
    e->data = copy;
    e->len = len;
    e->hash = h;
    if (name) {
        snprintf(e->name, sizeof(e->name), "%s", name);
    } else {
        snprintf(e->name, sizeof(e->name), "id_%05zu_%016" PRIx64 ".bin", c->count - 1, h);
    }
    return true;
}

static int cmp_entry_name(const void *a, const void *b) {
    return strcmp(((const InputEntry *)a)->name, ((const InputEntry *)b)->name);
}

static void load_dir(Corpus *c, const char *dir_path, size_t max_len) {
    DIR *d = opendir(dir_path);
    if (!d) return;
    struct dirent *ent;
    char full[1024];
    while ((ent = readdir(d)) != NULL) {
        if (ent->d_name[0] == '.') continue;
        snprintf(full, sizeof(full), "%s/%s", dir_path, ent->d_name);
        struct stat st;
        if (stat(full, &st) != 0 || !S_ISREG(st.st_mode)) continue;
        size_t sz = (size_t)st.st_size;
        if (sz > max_len) sz = max_len;
        FILE *f = fopen(full, "rb");
        if (!f) continue;
        uint8_t *buf = (uint8_t *)malloc(sz ? sz : 1);
        size_t rd = sz ? fread(buf, 1, sz, f) : 0;
        fclose(f);
        corpus_add(c, buf, rd, ent->d_name);
        free(buf);
    }
    closedir(d);
    if (c->count > 1) qsort(c->items, c->count, sizeof(InputEntry), cmp_entry_name);
}

static void write_file_bytes(const char *path, const uint8_t *buf, size_t len) {
    FILE *f = fopen(path, "wb");
    if (!f) return;
    if (len) fwrite(buf, 1, len, f);
    fclose(f);
}

/* -------- Mutational Engine (AFL/libFuzzer-style havoc + splice) -------- */
static const int8_t INTERESTING_8[] = {-128, -1, 0, 1, 16, 32, 64, 100, 127};
static const int16_t INTERESTING_16[] = {-32768, -129, 128, 255, 256, 512, 1000, 1024, 4096, 32767};
static const int32_t INTERESTING_32[] = {-2147483648, -100663046, -32769, 32768, 65535, 65536, 100663045, 2147483647};

static size_t mutate_buffer(uint8_t *buf, size_t len, size_t max_len, const Corpus *corpus) {
    uint32_t ops = 1u + (uint32_t)(rng_next() % 6u);
    for (uint32_t op = 0; op < ops; op++) {
        uint32_t kind = (uint32_t)(rng_next() % 11u);
        if (len == 0) {
            size_t add = 1u + (size_t)(rng_next() % (max_len < 32 ? max_len : 32));
            for (size_t i = 0; i < add; i++) buf[i] = (uint8_t)(rng_next() & 0xFFu);
            len = add;
            continue;
        }
        switch (kind) {
            case 0: { /* bit flip */
                size_t pos = rng_next() % len;
                buf[pos] ^= (uint8_t)(1u << (rng_next() & 7u));
                break;
            }
            case 1: { /* byte flip / random byte */
                size_t pos = rng_next() % len;
                buf[pos] = (uint8_t)(rng_next() & 0xFFu);
                break;
            }
            case 2: { /* arithmetic +-1..35 */
                size_t pos = rng_next() % len;
                int delta = 1 + (int)(rng_next() % 35u);
                if (rng_next() & 1u) buf[pos] = (uint8_t)(buf[pos] + delta);
                else buf[pos] = (uint8_t)(buf[pos] - delta);
                break;
            }
            case 3: { /* interesting 8-bit */
                size_t pos = rng_next() % len;
                buf[pos] = (uint8_t)INTERESTING_8[rng_next() % (sizeof(INTERESTING_8) / sizeof(INTERESTING_8[0]))];
                break;
            }
            case 4: { /* interesting 16-bit */
                if (len >= 2) {
                    size_t pos = rng_next() % (len - 1);
                    int16_t v = INTERESTING_16[rng_next() % (sizeof(INTERESTING_16) / sizeof(INTERESTING_16[0]))];
                    memcpy(buf + pos, &v, 2);
                }
                break;
            }
            case 5: { /* interesting 32-bit */
                if (len >= 4) {
                    size_t pos = rng_next() % (len - 3);
                    int32_t v = INTERESTING_32[rng_next() % (sizeof(INTERESTING_32) / sizeof(INTERESTING_32[0]))];
                    memcpy(buf + pos, &v, 4);
                }
                break;
            }
            case 6: { /* erase chunk */
                if (len > 1) {
                    size_t del = 1u + (size_t)(rng_next() % (len > 32 ? 32 : len));
                    if (del >= len) { len = 0; break; }
                    size_t pos = rng_next() % (len - del + 1);
                    memmove(buf + pos, buf + pos + del, len - pos - del);
                    len -= del;
                }
                break;
            }
            case 7: { /* insert random or repeated bytes */
                if (len < max_len) {
                    size_t room = max_len - len;
                    size_t ins = 1u + (size_t)(rng_next() % (room > 64 ? 64 : room));
                    size_t pos = rng_next() % (len + 1);
                    memmove(buf + pos + ins, buf + pos, len - pos);
                    if (rng_next() & 1u) {
                        uint8_t fill = (uint8_t)(rng_next() & 0xFFu);
                        memset(buf + pos, fill, ins);
                    } else {
                        for (size_t i = 0; i < ins; i++) buf[pos + i] = (uint8_t)(rng_next() & 0xFFu);
                    }
                    len += ins;
                }
                break;
            }
            case 8: { /* clone internal chunk */
                if (len >= 2 && len < max_len) {
                    size_t chunk = 1u + (size_t)(rng_next() % (len > 32 ? 32 : len));
                    if (len + chunk > max_len) chunk = max_len - len;
                    size_t src = rng_next() % (len - chunk + 1);
                    size_t dst = rng_next() % (len + 1);
                    uint8_t tmp[64];
                    size_t copy_n = chunk < 64 ? chunk : 64;
                    memcpy(tmp, buf + src, copy_n);
                    memmove(buf + dst + copy_n, buf + dst, len - dst);
                    memcpy(buf + dst, tmp, copy_n);
                    len += copy_n;
                }
                break;
            }
            case 9: { /* splice with another corpus input */
                if (corpus->count >= 2) {
                    const InputEntry *other = &corpus->items[rng_next() % corpus->count];
                    if (other->len > 0) {
                        size_t cut_a = rng_next() % (len + 1);
                        size_t cut_b = rng_next() % other->len;
                        size_t tail = other->len - cut_b;
                        if (cut_a + tail > max_len) tail = max_len - cut_a;
                        if (tail > 0) {
                            memcpy(buf + cut_a, other->data + cut_b, tail);
                            len = cut_a + tail;
                        }
                    }
                }
                break;
            }
            case 10: { /* truncate to boundary length (0, 1, 4, 16, 32, 64, 128, 256) */
                static const size_t BOUNDS[] = {0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 64, 128, 240, 256};
                size_t target = BOUNDS[rng_next() % (sizeof(BOUNDS) / sizeof(BOUNDS[0]))];
                if (target > max_len) target = max_len;
                if (target < len) {
                    len = target;
                } else if (target > len) {
                    for (size_t i = len; i < target; i++) buf[i] = (uint8_t)(rng_next() & 0xFFu);
                    len = target;
                }
                break;
            }
        }
    }
    return len;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static void json_escape(FILE *f, const char *s) {
    fputc('"', f);
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        if (*p == '"' || *p == '\\') { fputc('\\', f); fputc(*p, f); }
        else if (*p == '\n') fputs("\\n", f);
        else if (*p == '\r') fputs("\\r", f);
        else if (*p < 32 || *p > 126) fprintf(f, "\\u%04x", *p);
        else fputc(*p, f);
    }
    fputc('"', f);
}

static void write_hex(FILE *f, const uint8_t *b, size_t n) {
    fputc('"', f);
    size_t lim = n < 32 ? n : 32;
    for (size_t i = 0; i < lim; i++) fprintf(f, "%02x", b[i]);
    fputc('"', f);
}

int main(int argc, char **argv) {
    const char *mode = NULL;
    const char *corpus_dir = NULL;
    const char *seed_dir = NULL;
    const char *out_json = NULL;
    const char *mismatch_dir = NULL;
    const char *per_test_out = NULL;
    size_t iters = 5000;
    size_t max_len = 4096;
    size_t max_corpus = 2000;
    uint64_t rng_seed = 0xC257F02215ULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--generate-corpus") == 0 && i + 1 < argc) { mode = "gen"; corpus_dir = argv[++i]; }
        else if (strcmp(argv[i], "--eval-corpus") == 0 && i + 1 < argc) { mode = "eval"; corpus_dir = argv[++i]; }
        else if (strcmp(argv[i], "--seed-dir") == 0 && i + 1 < argc) { seed_dir = argv[++i]; }
        else if (strcmp(argv[i], "--out") == 0 && i + 1 < argc) { out_json = argv[++i]; }
        else if (strcmp(argv[i], "--mismatch-dir") == 0 && i + 1 < argc) { mismatch_dir = argv[++i]; }
        else if (strcmp(argv[i], "--per-test-out") == 0 && i + 1 < argc) { per_test_out = argv[++i]; }
        else if (strcmp(argv[i], "--iters") == 0 && i + 1 < argc) { iters = (size_t)strtoull(argv[++i], NULL, 10); }
        else if (strcmp(argv[i], "--max-len") == 0 && i + 1 < argc) { max_len = (size_t)strtoull(argv[++i], NULL, 10); }
        else if (strcmp(argv[i], "--max-corpus") == 0 && i + 1 < argc) { max_corpus = (size_t)strtoull(argv[++i], NULL, 10); }
        else if (strcmp(argv[i], "--rng-seed") == 0 && i + 1 < argc) { rng_seed = strtoull(argv[++i], NULL, 10); }
    }
    if (!mode || !corpus_dir) {
        fprintf(stderr, "Usage: %s --generate-corpus <dir> | --eval-corpus <dir> [--seed-dir <dir>] [--out <json>]\n", argv[0]);
        return 2;
    }

    install_signal_handlers();
    g_rng = rng_seed;
    double t0 = now_sec();

    if (strcmp(mode, "gen") == 0) {
        Corpus corpus = {0};
        if (seed_dir) load_dir(&corpus, seed_dir, max_len);
        /* Always seed minimal boundary inputs (empty, 1-byte, 16-byte, 64-byte) */
        uint8_t zero = 0;
        corpus_add(&corpus, &zero, 0, "seed_empty.bin");
        corpus_add(&corpus, &zero, 1, "seed_zero1.bin");
        uint8_t ramp[64];
        for (int k = 0; k < 64; k++) ramp[k] = (uint8_t)k;
        corpus_add(&corpus, ramp, 16, "seed_ramp16.bin");
        corpus_add(&corpus, ramp, 64, "seed_ramp64.bin");

        uint32_t total_edges = 0;
        size_t c_ub_skips = 0;
        size_t saved_count = 0;
        char pathbuf[1024];

        /* First evaluate initial seeds and record their coverage */
        for (size_t i = 0; i < corpus.count; i++) {
            memset(g_run_hits, 0, sizeof(g_run_hits));
            g_cov_recording = true;
            DiffOutcome co;
            run_guarded(diff_c_oracle, corpus.items[i].data, corpus.items[i].len, &co);
            g_cov_recording = false;
            if (co.status != DIFF_OK) {
                c_ub_skips++;
                continue;
            }
            commit_coverage(&total_edges);
            snprintf(pathbuf, sizeof(pathbuf), "%s/%s", corpus_dir, corpus.items[i].name);
            write_file_bytes(pathbuf, corpus.items[i].data, corpus.items[i].len);
            saved_count++;
        }

        uint8_t *work = (uint8_t *)malloc(max_len + 16);
        for (size_t it = 0; it < iters; it++) {
            const InputEntry *base = &corpus.items[rng_next() % corpus.count];
            size_t cur_len = base->len;
            if (cur_len > max_len) cur_len = max_len;
            if (cur_len) memcpy(work, base->data, cur_len);
            cur_len = mutate_buffer(work, cur_len, max_len, &corpus);

            memset(g_run_hits, 0, sizeof(g_run_hits));
            g_cov_recording = true;
            DiffOutcome co;
            run_guarded(diff_c_oracle, work, cur_len, &co);
            g_cov_recording = false;
            if (co.status != DIFF_OK) {
                c_ub_skips++;
                continue;
            }
            uint32_t gained = commit_coverage(&total_edges);
            /* Keep every coverage-expanding input, plus deterministic periodic diversity samples */
            bool keep = (gained > 0) || (saved_count < 250 && (it % 29 == 0));
            if (keep && corpus.count < max_corpus) {
                if (corpus_add(&corpus, work, cur_len, NULL)) {
                    const InputEntry *added = &corpus.items[corpus.count - 1];
                    snprintf(pathbuf, sizeof(pathbuf), "%s/%s", corpus_dir, added->name);
                    write_file_bytes(pathbuf, added->data, added->len);
                    saved_count++;
                }
            }
        }
        free(work);
        double elapsed = now_sec() - t0;
        FILE *jf = out_json ? fopen(out_json, "w") : stdout;
        if (jf) {
            fprintf(jf,
                    "{\n"
                    "  \"mode\": \"generate_corpus\",\n"
                    "  \"iterations\": %zu,\n"
                    "  \"saved_corpus_size\": %zu,\n"
                    "  \"total_guards\": %u,\n"
                    "  \"edges_covered\": %u,\n"
                    "  \"c_oracle_ub_skips\": %zu,\n"
                    "  \"seconds\": %.4f,\n"
                    "  \"execs_per_sec\": %.1f\n"
                    "}\n",
                    iters, saved_count, g_num_guards, total_edges, c_ub_skips,
                    elapsed, elapsed > 0.0 ? (double)(iters + corpus.count) / elapsed : 0.0);
            if (out_json) fclose(jf);
        }
        return 0;
    }

    /* Mode 2: Differential evaluation on fixed, deduplicated held-out corpus */
    Corpus corpus = {0};
    load_dir(&corpus, corpus_dir, max_len);
    size_t passed = 0, mismatches = 0, rust_violations = 0, c_ub_skips = 0;
    uint32_t total_edges = 0;
    size_t logged_failures = 0;
    const size_t MAX_LOGGED = 25;

    typedef struct {
        char name[128];
        char kind[32];
        size_t input_len;
        DiffOutcome c_out;
        DiffOutcome r_out;
    } FailureRecord;
    FailureRecord failures[25];
    FILE *ptf = per_test_out ? fopen(per_test_out, "w") : NULL;

    for (size_t i = 0; i < corpus.count; i++) {
        const InputEntry *inp = &corpus.items[i];
        memset(g_run_hits, 0, sizeof(g_run_hits));
        g_cov_recording = true;
        DiffOutcome c_out;
        run_guarded(diff_c_oracle, inp->data, inp->len, &c_out);
        g_cov_recording = false;

        if (c_out.status != DIFF_OK) {
            c_ub_skips++;
            if (ptf) {
                fprintf(ptf, "{\"file\": ");
                json_escape(ptf, inp->name);
                fprintf(ptf, ", \"verdict\": \"C_ORACLE_UB_SKIPPED\", \"input_len\": %zu}\n", inp->len);
            }
            continue;
        }
        commit_coverage(&total_edges);

        DiffOutcome r_out;
        run_guarded(diff_rust_candidate, inp->data, inp->len, &r_out);

        const char *verdict_str = "PASS";
        if (r_out.status != DIFF_OK) {
            verdict_str = "RUST_MEMORY_OR_PANIC";
            rust_violations++;
            if (logged_failures < MAX_LOGGED) {
                FailureRecord *fr = &failures[logged_failures++];
                snprintf(fr->name, sizeof(fr->name), "%s", inp->name);
                snprintf(fr->kind, sizeof(fr->kind), "RUST_MEMORY_OR_PANIC");
                fr->input_len = inp->len;
                fr->c_out = c_out;
                fr->r_out = r_out;
            }
            if (mismatch_dir && rust_violations <= 10) {
                char p[1024];
                snprintf(p, sizeof(p), "%s/rust_violation_%s", mismatch_dir, inp->name);
                write_file_bytes(p, inp->data, inp->len);
            }
        } else if (c_out.ret_code != r_out.ret_code || c_out.out_len != r_out.out_len || c_out.out_hash != r_out.out_hash) {
            verdict_str = "SEMANTIC_MISMATCH";
            mismatches++;
            if (logged_failures < MAX_LOGGED) {
                FailureRecord *fr = &failures[logged_failures++];
                snprintf(fr->name, sizeof(fr->name), "%s", inp->name);
                snprintf(fr->kind, sizeof(fr->kind), "SEMANTIC_MISMATCH");
                fr->input_len = inp->len;
                fr->c_out = c_out;
                fr->r_out = r_out;
            }
            if (mismatch_dir && mismatches <= 10) {
                char p[1024];
                snprintf(p, sizeof(p), "%s/mismatch_%s", mismatch_dir, inp->name);
                write_file_bytes(p, inp->data, inp->len);
            }
        } else {
            passed++;
        }

        if (ptf) {
            fprintf(ptf, "{\"file\": ");
            json_escape(ptf, inp->name);
            fprintf(ptf, ", \"verdict\": \"%s\", \"input_len\": %zu, \"c_ret\": %" PRId64 ", \"r_ret\": %" PRId64
                         ", \"c_out_len\": %u, \"r_out_len\": %u",
                    verdict_str, inp->len, c_out.ret_code, r_out.ret_code, c_out.out_len, r_out.out_len);
            if (strcmp(verdict_str, "PASS") != 0) {
                fprintf(ptf, ", \"c_preview\": ");
                write_hex(ptf, c_out.preview, c_out.out_len);
                fprintf(ptf, ", \"r_preview\": ");
                write_hex(ptf, r_out.preview, r_out.out_len);
                fprintf(ptf, ", \"r_note\": ");
                json_escape(ptf, r_out.note);
            }
            fprintf(ptf, "}\n");
        }
    }
    if (ptf) fclose(ptf);

    double elapsed = now_sec() - t0;
    size_t valid_tests = passed + mismatches + rust_violations;
    FILE *jf = out_json ? fopen(out_json, "w") : stdout;
    if (jf) {
        fprintf(jf, "{\n");
        fprintf(jf, "  \"mode\": \"eval_corpus\",\n");
        fprintf(jf, "  \"total_corpus_files\": %zu,\n", corpus.count);
        fprintf(jf, "  \"valid_c_oracle_tests\": %zu,\n", valid_tests);
        fprintf(jf, "  \"passed_tests\": %zu,\n", passed);
        fprintf(jf, "  \"semantic_mismatches\": %zu,\n", mismatches);
        fprintf(jf, "  \"rust_memory_or_panic_violations\": %zu,\n", rust_violations);
        fprintf(jf, "  \"c_oracle_ub_skips\": %zu,\n", c_ub_skips);
        fprintf(jf, "  \"pass_rate_pct\": %.4f,\n", valid_tests ? (100.0 * (double)passed / (double)valid_tests) : 0.0);
        fprintf(jf, "  \"total_guards\": %u,\n", g_num_guards);
        fprintf(jf, "  \"edges_covered\": %u,\n", total_edges);
        fprintf(jf, "  \"seconds\": %.4f,\n", elapsed);
        fprintf(jf, "  \"tests_per_sec\": %.1f,\n", elapsed > 0.0 ? (double)corpus.count / elapsed : 0.0);
        fprintf(jf, "  \"failures\": [\n");
        for (size_t i = 0; i < logged_failures; i++) {
            FailureRecord *fr = &failures[i];
            fprintf(jf, "    {\"file\": ");
            json_escape(jf, fr->name);
            fprintf(jf, ", \"kind\": ");
            json_escape(jf, fr->kind);
            fprintf(jf, ", \"input_len\": %zu, \"c_ret\": %" PRId64 ", \"r_ret\": %" PRId64
                        ", \"c_out_len\": %u, \"r_out_len\": %u"
                        ", \"c_hash\": \"%016" PRIx64 "\", \"r_hash\": \"%016" PRIx64 "\""
                        ", \"c_preview\": ",
                    fr->input_len, fr->c_out.ret_code, fr->r_out.ret_code,
                    fr->c_out.out_len, fr->r_out.out_len,
                    fr->c_out.out_hash, fr->r_out.out_hash);
            write_hex(jf, fr->c_out.preview, fr->c_out.out_len);
            fprintf(jf, ", \"r_preview\": ");
            write_hex(jf, fr->r_out.preview, fr->r_out.out_len);
            fprintf(jf, ", \"r_note\": ");
            json_escape(jf, fr->r_out.note);
            fprintf(jf, "}%s\n", (i + 1 < logged_failures) ? "," : "");
        }
        fprintf(jf, "  ]\n}\n");
        if (out_json) fclose(jf);
    }
    return 0;
}
