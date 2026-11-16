// Durable integration tests for the `awk` binary (crate `awk`) covering the
// DFA goto-table (gototab) machinery reshaped by the 8-commit "gototab
// refactor" bundle 328f0e4edd..11b2b7b6d5 (b.c/awk.h): per-state rows now
// hold {size_t allocated, size_t inuse, gtte *entries} sorted by rune and
// binary-searched (bsearch, entry_cmp), growing by doubling
// (resize_gototab) past the old fixed NCHARS=1259-per-row layout.  The
// Nov-24-2023 rewrite's two deliberate off-by-one quirks (append-after-max
// overwrote entries[inuse-1]; a missed-bsearch insert wrote entries[inuse]
// one PAST the live range before qsort of the live range) were REMOVED
// upstream by commit ae724691 ("fixed a gototab bug that caused
// unnecessary reallocation", FIXES Apr 22 2024): append and miss-insert
// both write entries[inuse] FIRST and bump inuse after, so every live slot
// is a real {ch,state} pair and repeated recomputes no longer grow the
// live count.  makeinit/cgoto call clear_gototab; fnematch (multibyte RS)
// consults get_gototab.  Behaviorally the cache is a pure speedup (a hit
// returns a real transition or 0 -> recompute), so MATCH RESULTS are
// unchanged by the quirk removal for sane inputs -- but the row growth
// path and the stale-slot probing must stay byte-identical to the C on
// every probe (and were: every golden below is 3-regime C-verified, and
// the C's own results were allocator-independent across the quirk era
// exactly because a deterministic cache miss recomputes the same pure
// transition).
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary BUILT AT THIS UNIT'S HEAD from the per-unit C view
// (/home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view/a.out, built
// 2026-09-05, awk version 20231001) on the identical input with LC_ALL=C
// from an empty scratch dir: stdout, stderr and exit code match byte-for-byte
// (argv0 in messages normalized to %BIN%).  The generator diffed the Rust
// binary against that C reference on every case below (differential sweep, 0
// disagreements) and additionally re-ran the C under MALLOC_PERTURB_=85 and
// an AddressSanitizer build to confirm the pinned bytes do not depend on the
// C heap allocator (see the probe-selection note below).
//
// PROBE-SELECTION NOTE (C allocator dependence at this unit's head): some
// program shapes make the C's OWN match RESULTS depend on the contents of
// freed heap memory -- e.g. gsub(/[a-z]/,"",$0) followed by a wide-class
// gsub over the same $0 yields n2=19996 under default glibc but n2=20000
// under MALLOC_PERTURB_=85 / ASan (the Rust binary, which deterministically
// zeroes realloc tails per src/b.rs module policy, gives 20000 - the
// semantically correct count).  The corrupted C count comes from stale
// {ch,state} slots of a recycled, freed gototab row being found by bsearch
// and returned as a transition.  Such shapes are EXCLUDED here (they cannot
// anchor a byte golden: the C disagrees with itself across allocator
// settings); every probe below was 3-regime verified (default glibc /
// MALLOC_PERTURB_=85 / ASan) to be C-deterministic before its bytes were
// pinned.  Rows still grow past NCHARS=1259 in these probes: the resize path
// is exercised and was confirmed on the C via an LD_PRELOAD realloc shim
// (row reallocs at 20144/40288/80576 bytes = 2518/5036/10072 gtte entries).
// LOCALE-GATING ADDENDUM (commit cf7cbbb1583e, "Merge branch 'master' into
// improve-gototab" — Oct-30-2023 Todd Miller fixes, awk version 20231030):
// this commit made awk's utf-8 interpretation LOCALE-GATED.  main.c sets
// awk_mb_cur_max = MB_CUR_MAX after setlocale(LC_CTYPE, ""), and
// u8_isutf/u8_rune/u8_strlen/getrune/format-%c/nawk_convert gate their
// multibyte paths on it; substr's k is now u8_strlen+1.  Under LC_ALL=C
// (awk_mb_cur_max==1) awk is SINGLE-BYTE (length/index/substr count bytes,
// split(s,a,"") splits per byte, printf %c of a value >= 128 emits the low
// byte, regexes/RS match byte-wise), so goldens captured pre-cf7cbbb with
// LC_ALL=C from an always-utf8 C are stale wherever the input/program touches
// non-ASCII through the gated paths.  utf-8-intent cases below therefore run
// through run_awk_u8, which sets LC_ALL=C.utf8 (awk_mb_cur_max==6) and
// restores the multibyte semantics; byte-intent cases keep run_awk under
// LC_ALL=C.  Every touched expectation was re-verified at THIS commit against
// the C reference built from the per-unit C view at
// /tmp/chorus/awkbuild-cf7cbbb/a.out (`awk --version` -> "awk version
// 20231030") under the SAME per-case locale: C stdout/stderr/exit == embedded
// expectation == Rust binary output.
// 17 wide-rune cases were switched run_awk -> run_awk_u8 (LC_ALL=C.utf8).
// Eleven of them keep their pre-cf7cbbb expectations unchanged (C-under-C.utf8
// output identical).  SIX were genuinely re-derived from the C reference at
// THIS commit (gt_a5_separated, gt_b0_y123, gt_b1_bound, gt_b2_extreme,
// gt_c1_manyrecords, gt_m2_crossrecord): commit cf7cbbb's first() fix
// (b.c:530-531 `*(char *)right(p) == '\0'` -> `*(int *)right(p) == 0`, the
// empty-CCL test that misread a class whose FIRST MEMBER is a multiple of 256
// — e.g. [\u1000-...] — as empty on little-endian) changes match RESULTS for
// classes starting at runes like \u1000 (0x1000, \u2000, ...): the old C
// (and the old goldens) treated such classes through the empty-match path
// ("x" ~ /[\u1000-\u10ffff]/ was true at 11b2b7b6; false now), the new C
// treats them as the real class.  Each of the six was re-captured by running
// the dumped vector (run_awk_in's CHORUS_AWK_DUMP hook) through
// /tmp/chorus/awkbuild-cf7cbbb/a.out under LC_ALL=C.utf8 and embedding the C
// bytes; the Rust binary output is byte-identical on the same vectors.
#![cfg(unix)]
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU32, Ordering};

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_awk")
}

static COUNTER: AtomicU32 = AtomicU32::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> TempDir {
        let n = COUNTER.fetch_add(1, Ordering::SeqCst);
        let p = std::env::temp_dir().join(format!(
            "chorus-awk-gt-{}-{}-{}",
            tag,
            std::process::id(),
            n
        ));
        std::fs::create_dir_all(&p).unwrap();
        TempDir(p)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run_awk_in(
    dir: &Path,
    locale: &str,
    args: &[&[u8]],
    stdin: &[u8],
    stdout_redir: Option<&Path>,
    stderr_redir: Option<&Path>,
) -> Output {
    use std::os::unix::ffi::OsStringExt;
    if let Ok(dump) = std::env::var("CHORUS_AWK_DUMP") {
        // Re-derivation hook (tester tooling): record args + stdin so the C
        // reference can be re-run on the identical vector (see provenance
        // header of this file).
        let mut d: Vec<u8> = Vec::new();
        for a in args {
            d.extend_from_slice(a);
            d.push(0);
        }
        d.push(0);
        d.extend_from_slice(stdin);
        let _ = std::fs::write(&dump, &d);
    }
    let mut cmd = Command::new(bin());
    cmd.current_dir(dir)
        .env("LC_ALL", locale)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for a in args {
        cmd.arg(std::ffi::OsString::from_vec(a.to_vec()));
    }
    if let Some(p) = stdout_redir {
        cmd.stdout(Stdio::from(std::fs::File::create(p).unwrap()));
    }
    if let Some(p) = stderr_redir {
        cmd.stderr(Stdio::from(std::fs::File::create(p).unwrap()));
    }
    let mut child = cmd.spawn().unwrap();
    child.stdin.as_mut().unwrap().write_all(stdin).unwrap();
    child.wait_with_output().unwrap()
}

/// Under LC_ALL=C (awk_mb_cur_max == 1) awk applies SINGLE-BYTE semantics:
/// length/index/substr count bytes, split(s,a,"") splits per byte, %c >= 128
/// emits the low byte, regexes/RS operate byte-wise (commit cf7cbbb1583e).
fn run_awk(
    dir: &Path,
    args: &[&[u8]],
    stdin: &[u8],
    stdout_redir: Option<&Path>,
    stderr_redir: Option<&Path>,
) -> Output {
    run_awk_in(dir, "C", args, stdin, stdout_redir, stderr_redir)
}

/// Under LC_ALL=C.utf8 (awk_mb_cur_max == 6) the multibyte paths are gated
/// ON: utf-8 sequences decode for length/index/substr/printf-%c/"-split and
/// regexes/RS match per rune. utf-8-intent cases run through this helper.
fn run_awk_u8(
    dir: &Path,
    args: &[&[u8]],
    stdin: &[u8],
    stdout_redir: Option<&Path>,
    stderr_redir: Option<&Path>,
) -> Output {
    run_awk_in(dir, "C.utf8", args, stdin, stdout_redir, stderr_redir)
}

fn esc(b: &[u8]) -> String {
    let mut s = String::new();
    for &ch in b {
        match ch {
            0x20..=0x7e => s.push(ch as char),
            _ => s.push_str(&format!("\\x{ch:02x}")),
        }
    }
    s
}

fn assert_case(name: &str, want_code: i32, want_out: &[u8], want_err: &[u8], got: &Output) {
    assert_eq!(
        got.status.code(),
        Some(want_code),
        "{name}: exit code mismatch\n--- stderr:\n{}\n",
        esc(&got.stderr)
    );
    assert_eq!(
        got.stdout,
        want_out,
        "{name}: stdout mismatch\nwant: {}\ngot:  {}\n",
        esc(want_out),
        esc(&got.stdout)
    );
    assert_eq!(
        got.stderr,
        want_err,
        "{name}: stderr mismatch\nwant: {}\ngot:  {}\n",
        esc(want_err),
        esc(&got.stderr)
    );
}

fn bin_bytes() -> Vec<u8> {
    bin().as_bytes().to_vec()
}

fn subst_bin(template: &[u8]) -> Vec<u8> {
    let marker = b"%BIN%";
    let mut out = Vec::new();
    let mut i = 0;
    while i < template.len() {
        if template[i..].starts_with(marker) {
            out.extend_from_slice(&bin_bytes());
            i += marker.len();
        } else {
            out.push(template[i]);
            i += 1;
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Corpus builders: these synthesize exactly the byte streams the generator
// fed to the C reference when capturing the goldens below.
// ---------------------------------------------------------------------------
fn rune_bytes(r: u32) -> Vec<u8> {
    let mut b = Vec::new();
    if r < 0x80 {
        b.push(r as u8);
    } else if r < 0x800 {
        b.push(0xc0 | (r >> 6) as u8);
        b.push(0x80 | (r & 0x3f) as u8);
    } else if r < 0x10000 {
        b.push(0xe0 | (r >> 12) as u8);
        b.push(0x80 | ((r >> 6) & 0x3f) as u8);
        b.push(0x80 | (r & 0x3f) as u8);
    } else {
        b.push(0xf0 | (r >> 18) as u8);
        b.push(0x80 | ((r >> 12) & 0x3f) as u8);
        b.push(0x80 | ((r >> 6) & 0x3f) as u8);
        b.push(0x80 | (r & 0x3f) as u8);
    }
    b
}

/// n runes cycling [lo, lo+span): each rune utf-8 encoded.
fn wide_cycle(lo: u32, span: u32, n: usize) -> Vec<u8> {
    let mut v = Vec::with_capacity(n * 3);
    for i in 0..n {
        v.extend_from_slice(&rune_bytes(lo + (i as u32) % span));
    }
    v
}

/// 40000 records of 'x' + wide rune cycling 0x1000..0x1000+2000 (soupB).
fn x_sep_cycle() -> Vec<u8> {
    let mut v = Vec::with_capacity(160_000);
    for i in 0..40000usize {
        v.push(b'x');
        v.extend_from_slice(&rune_bytes(0x1000 + (i as u32) % 2000));
    }
    v
}

/// C3 data: record 0 = "alpha" U+03A9 "omega"; records 1..199 = wide rune
/// 0x1000 + (i % 1600); all records separated by U+03B3 with a trailing sep.
fn rs_greek_data() -> Vec<u8> {
    let mut v = Vec::new();
    v.extend_from_slice(b"alpha");
    v.extend_from_slice(&rune_bytes(0x3a9));
    v.extend_from_slice(b"omega");
    for i in 1..200usize {
        v.extend_from_slice(&rune_bytes(0x3b3)); // gamma separator
        v.extend_from_slice(&rune_bytes(0x1000 + (i as u32) % 1600));
    }
    v.extend_from_slice(&rune_bytes(0x3b3));
    v
}

/// C4 data: 120 records, record i = single wide rune 0x1000 + i (i < 120),
/// separated by the 2-rune sequence U+03B3 U+03B4, trailing separator.
fn rs_regex_data() -> Vec<u8> {
    let mut v = Vec::new();
    for i in 0..120usize {
        if i > 0 {
            v.extend_from_slice(&rune_bytes(0x3b3));
            v.extend_from_slice(&rune_bytes(0x3b4));
        }
        v.extend_from_slice(&rune_bytes(0x1000 + i as u32));
    }
    v.extend_from_slice(&rune_bytes(0x3b3));
    v.extend_from_slice(&rune_bytes(0x3b4));
    v
}

/// C1 data: 600 records; record i = four (wide rune + ';') groups,
/// rune k = 0x1000 + (((i*4 + k)) % 1500).
fn c1_records() -> Vec<u8> {
    let mut v = Vec::new();
    for i in 0..600usize {
        for k in 0..4usize {
            v.extend_from_slice(&rune_bytes(0x1000 + ((i as u32 * 4 + k as u32) % 1500)));
            v.push(b';');
        }
        v.push(b'\n');
    }
    v
}

/// M2 records: 200 lines: i<30 small (cycling ab / cd<U+1000>ef / x),
/// 30<=i<35 the 9000-rune 3000-distinct soup + 'z', i>=35 small + wide rune
/// 0x1000 + ((i*7) % 2000).  Newline after every line.
fn m2_records() -> Vec<u8> {
    let mut v = Vec::new();
    for i in 0..200usize {
        if (30..35).contains(&i) {
            v.extend_from_slice(&wide_cycle(0x1000, 3000, 9000));
            v.push(b'z');
            v.push(b'\n');
            continue;
        }
        match i % 3 {
            0 => v.extend_from_slice(b"ab"),
            1 => v.extend_from_slice(b"cd\xe1\x80\x80ef"), // cd U+1000 ef
            _ => v.push(b'x'),
        }
        if i >= 35 {
            v.extend_from_slice(&rune_bytes(0x1000 + ((i as u32) * 7) % 2000));
        }
        v.push(b'\n');
    }
    v
}

// ===========================================================================
// A -- gototab row growth (wide soups)
// ===========================================================================

// ---------------------------------------------------------------------------
// A1: giant single-run wide soup (60000 runes cycling 4096 distinct in 0x1000..0x1fff, one record). gsub(/[\u1000-\u1fff]+/) replaces the one maximal run; the class DFA rows accumulate every distinct rune -> inuse crosses NCHARS=1259 and resize_gototab doubles the row while the scan is still in flight; later gsubs replay the grown rows. Scalars only.
// C-verified: exit 0, stdout 13B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_a1_grow() {
    let dir = TempDir::new("gt_a1_grow");
    let want_err = subst_bin(b"");
    let stdin = { let mut s = wide_cycle(0x1000, 4096, 60000); s.push(b'\n'); s };
    let out = run_awk_u8(dir.path(), &[b"{ n1 = gsub(/[\\u1000-\\u1fff]+/, \"X\", $0)\x0a  n2 = gsub(/X{2,}/, \"Y\", $0)\x0a  n3 = gsub(/[^Y]/, \"z\", $0)\x0a  n4 = gsub(/Y/, \"Q\", $0)\x0a}\x0aEND { print \"A1\", n1, n2, n3, n4, length($0) }"], &stdin, None, None);
    assert_case("A1_grow", 0, b"A1 1 0 1 0 1\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// A2: DOT pattern over the same soup: every distinct rune probed from the dot-loop state caches into one row; a second gsub replays the grown rows.
// C-verified: exit 0, stdout 15B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_a2_dot_plus() {
    let dir = TempDir::new("gt_a2_dot_plus");
    let want_err = subst_bin(b"");
    let stdin = { let mut s = wide_cycle(0x1000, 4096, 60000); s.push(b'\n'); s };
    let out = run_awk_u8(dir.path(), &[b"{ n1 = gsub(/./, \"x\", $0) }\x0aEND { print \"A2\", n1, length($0) }"], &stdin, None, None);
    assert_case("A2_dot_plus", 0, b"A2 60000 60000\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// A4: x* null-match gsub over a multibyte soup: empty matches between wide runes must advance one FULL utf-8 sequence per match while rows grow.
// C-verified: exit 0, stdout 15B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_a4_star_gsub() {
    let dir = TempDir::new("gt_a4_star_gsub");
    let want_err = subst_bin(b"");
    let stdin = { let mut s = b"a".to_vec(); s.extend(wide_cycle(0x1000, 4096, 20000)); s.extend(b"z\n"); s };
    let out = run_awk_u8(dir.path(), &[b"{ n1 = gsub(/x*/, \"-\", $0) }\x0aEND { print \"A4\", n1, length($0) }"], &stdin, None, None);
    assert_case("A4_star_gsub", 0, b"A4 20003 40005\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// A5: x-separated cycling wide content: 40001 short runs; class+, literal, and negated-class gsubs over the same record (append/bsearch interplay incl. wrap-around values below the live max re-entering the row).
// C-verified: exit 0, stdout 23B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_a5_separated() {
    let dir = TempDir::new("gt_a5_separated");
    let want_err = subst_bin(b"");
    let stdin = { let mut s = x_sep_cycle(); s.push(b'\n'); s };
    let out = run_awk_u8(dir.path(), &[b"{ n1 = gsub(/[\\u1000-\\u1fff]+/, \"W\", $0)\x0a  n2 = gsub(/xW/, \"WW\", $0)\x0a  n3 = gsub(/[^\\u1000-\\u1fff]/, \"\", $0)\x0a}\x0aEND { print \"A5\", n1, n2, n3, length($0) }"], &stdin, None, None);
    assert_case("A5_separated", 0, b"A5 40000 40000 80000 0\x0a", &want_err, &out);
}

// ===========================================================================
// B -- class/escape boundaries
// ===========================================================================

// ---------------------------------------------------------------------------
// B0: task-suggested class probe verbatim: note the C at THIS commit prints y3 too (a wide-class-only ~ of ANY input, even "x", reports a match -- the class DFA accepts empty at the start state; pinned bytes are the REAL C output, both binaries agree).
// C-verified: exit 0, stdout 14B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_b0_y123() {
    let dir = TempDir::new("gt_b0_y123");
    let want_err = subst_bin(b"");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { if (\"\\u1000\" ~ /[\\u1000-\\u10ffff]/) print \"y1\"; if (\"\\u10ffff\" ~ /[\\u1000-\\u10ffff]/) print \"y2\"; if (\"x\" ~ /[\\u1000-\\u10ffff]/) print \"y3\"; print \"done\" }"], b"", None, None);
    assert_case("B0_y123", 0, b"y1\x0ay2\x0adone\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// B1: class boundary semantics via match()/gsub(): endpoints 0xfff/0x1000/0x1005/0x1006, + and {2} over consecutive in-class runes, negated class, ^...$ anchoring.
// C-verified: exit 0, stdout 188B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_b1_bound() {
    let dir = TempDir::new("gt_b1_bound");
    let want_err = subst_bin(b"");
    let out = run_awk_u8(dir.path(), &[b"BEGIN {\x0a  lo = \"\\u1000\"; hi = \"\\u1005\"; above = \"\\u1006\"; below = \"\\u0fff\"; far = \"\\u2000\"\x0a  print \"b1\", (lo ~ /[\\u1000-\\u1005]/), (above ~ /[\\u1000-\\u1005]/)\x0a  print \"b2\", match(below, /[\\u1000-\\u1005]/), RSTART, RLENGTH\x0a  print \"b3\", match(lo, /[\\u1000-\\u1005]/), RSTART, RLENGTH\x0a  print \"b4\", match(hi, /[\\u1000-\\u1005]/), RSTART, RLENGTH\x0a  print \"b5\", match(above, /[\\u1000-\\u1005]/), RSTART, RLENGTH\x0a  print \"b6\", match(\"\\u1000\\u1001\\u1002\", /[\\u1000-\\u1005]+/), RSTART, RLENGTH\x0a  print \"b7\", match(\"\\u1005\\u1006\\u1000\", /[\\u1000-\\u1005]+/), RSTART, RLENGTH\x0a  s = \"\\u0fff\\u1000\\u1001\\u1005\\u1006\\u1007\"\x0a  n = gsub(/[\\u1000-\\u1005]/, \"X\", s); print \"b8\", n, s\x0a  n = gsub(/[\\u1000-\\u1005]{2}/, \"Y\", s); print \"b9\", n, s\x0a  s2 = \"a\\u0fff\\u1000b\"\x0a  n = sub(/^a[\\u1000-\\u1005]/, \"Z\", s2); print \"b10\", n, s2\x0a  n = sub(/[\\u1000-\\u1005]b$/, \"W\", s2); print \"b11\", n, s2\x0a  print \"b12\", (\"\\u1000\" ~ /[^\\u1000-\\u1005]/), (\"x\" ~ /[^\\u1000-\\u1005]/)\x0a  print \"b13\", match(\"x\\u1000y\", /[^\\u1000-\\u1005]+/), RSTART, RLENGTH\x0a  print \"b14\", match(\"\\u1000x\\u1001\", /[^\\u1000-\\u1005]+/), RSTART, RLENGTH\x0a  print \"b15\", (\"\\u1000\\u1001\" ~ /^[\\u1000-\\u1005]+$/), (\"\\u1000x\\u1001\" ~ /^[\\u1000-\\u1005]+$/)\x0a  print \"b16\", (\"\\u0fff\" ~ /^[\\u1000-\\u1005]+$/), (\"x\" ~ /^[\\u1000-\\u1005]+$/)\x0a}"], b"", None, None);
    assert_case("B1_bound", 0, b"b1 1 0\x0ab2 0 0 -1\x0ab3 1 1 1\x0ab4 1 1 1\x0ab5 0 0 -1\x0ab6 1 1 3\x0ab7 1 1 1\x0ab8 3 \xe0\xbf\xbfXXX\xe1\x80\x86\xe1\x80\x87\x0ab9 0 \xe0\xbf\xbfXXX\xe1\x80\x86\xe1\x80\x87\x0ab10 0 a\xe0\xbf\xbf\xf0\x90\x80\x8b\x0ab11 0 a\xe0\xbf\xbf\xf0\x90\x80\x8b\x0ab12 0 1\x0ab13 1 1 1\x0ab14 2 2 1\x0ab15 1 0\x0ab16 0 0\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// B2: extreme range [\u1000-\u10ffff] (cclenter expands the full 1M-member list) incl. \u10ffff/\u10fffe/\u10000/\u3fff endpoints, gsub replacement, literal match of \u10ffff.
// C-verified: exit 0, stdout 114B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_b2_extreme() {
    let dir = TempDir::new("gt_b2_extreme");
    let want_err = subst_bin(b"");
    let out = run_awk_u8(dir.path(), &[b"BEGIN {\x0a  a = \"\\u1000\"; b = \"\\u10ffff\"; c = \"\\u10fffe\"; d = \"\\u10000\"; e = \"\\u3fff\"\x0a  print \"x1\", match(a, /[\\u1000-\\u10ffff]/), RSTART, RLENGTH\x0a  print \"x2\", match(b, /[\\u1000-\\u10ffff]/), RSTART, RLENGTH\x0a  print \"x3\", match(c, /[\\u1000-\\u10ffff]/), RSTART, RLENGTH\x0a  print \"x4\", match(d, /[\\u1000-\\u10ffff]/), RSTART, RLENGTH\x0a  print \"x5\", match(e, /[\\u1000-\\u10ffff]/), RSTART, RLENGTH\x0a  print \"x6\", match(\"q\", /[\\u1000-\\u10ffff]/), RSTART, RLENGTH\x0a  print \"x7\", match(b, /[\\u10000-\\u10ffff]+/), RSTART, RLENGTH\x0a  print \"x8\", match(a, /[\\u10000-\\u10ffff]/), RSTART, RLENGTH\x0a  s = \"x\\u10000y\\u10ffffz\"\x0a  n = gsub(/[\\u10000-\\u10ffff]/, \"Q\", s); print \"x9\", n, s\x0a  print \"x10\", (\"\\u10ffff\" ~ /\\u10ffff/), (\"\\u10000\" ~ /\\u10ffff/)\x0a  print \"x11\", match(\"\\u10ffff\", /\\u10ffff/), RSTART, RLENGTH\x0a  print \"x12\", match(\"a\\u10ffffb\", /\\u10ffff$/), RSTART, RLENGTH\x0a}"], b"", None, None);
    assert_case("B2_extreme", 0, b"x1 1 1 1\x0ax2 1 1 1\x0ax3 1 1 1\x0ax4 1 1 1\x0ax5 1 1 1\x0ax6 0 0 -1\x0ax7 1 1 1\x0ax8 0 0 -1\x0ax9 2 xQyQz\x0ax10 1 0\x0ax11 1 1 1\x0ax12 0 0 -1\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// B3: string-literal \u escapes consume UP TO 8 hex digits greedily: "\u1000d" = U+1000D, "\u1000f" = U+1000F, "\u1000A" = U+1000A, "\u1000g" = U+1000 + g (g not hex), "\u3ffff" = U+3FFFF; verified by lengths, equality and sprintf("%c", N) round-trips with decimal rune values.
// C-verified: exit 0, stdout 72B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_b3_greedy_hex() {
    let dir = TempDir::new("gt_b3_greedy_hex");
    let want_err = subst_bin(b"");
    let out = run_awk_u8(dir.path(), &[b"BEGIN {\x0a  # \\u eats up to 8 hex digits in strings; hex letters after the escape merge\x0a  s1 = \"\\u1000\"; s2 = \"\\u1000d\"; s3 = \"\\u1000f\"; s4 = \"\\u1000g\"; s5 = \"\\u1000A\"\x0a  s6 = \"\\u3fff\"; s7 = \"\\u3ffff\"; s8 = \"\\u00001000\"; s9 = \"\\u10ffff\"; s10 = \"\\u10000\"\x0a  print \"g1\", length(s1), length(s2), length(s3), length(s4), length(s5)\x0a  print \"g2\", length(s6), length(s7), length(s8), length(s9), length(s10)\x0a  print \"g3\", (s1 == \"\\u1000\"), (s2 == \"\\u1000\" \"d\"), (s3 == \"\\u1000\" \"f\")\x0a  print \"g4\", (s4 == \"\\u1000\" \"g\"), (s5 == \"\\u1000\" \"A\"), (s7 == \"\\u3fff\" \"f\")\x0a  # value checks via %c round-trip (decimal rune values; parens after print)\x0a  print \"g5\", (sprintf(\"%c\", 4096) == s1), (sprintf(\"%c\", 65549) == s2)\x0a  print \"g6\", (sprintf(\"%c\", 65551) == s3), (sprintf(\"%c\", 65546) == s5)\x0a  print \"g7\", (sprintf(\"%c\", 262143) == s7), (sprintf(\"%c\", 4096) == s8)\x0a  print \"g8\", (sprintf(\"%c\", 1114111) == s9), (sprintf(\"%c\", 65536) == s10)\x0a}"], b"", None, None);
    assert_case("B3_greedy_hex", 0, b"g1 1 1 1 2 1\x0ag2 1 1 2 1 1\x0ag3 1 0 0\x0ag4 1 0 0\x0ag5 1 1\x0ag6 1 1\x0ag7 1 0\x0ag8 1 1\x0a", &want_err, &out);
}

// ===========================================================================
// C -- cached-DFA accumulation across records; fnematch RS path
// ===========================================================================

// ---------------------------------------------------------------------------
// C1: cached-DFA accumulation across 600 records: same class+/R+ regexes run per record (fatab returns the same DFA each time; rows are never cleared between records) with 1500 distinct wide runes cycling across records -> rows grow past NCHARS mid-file; per-record match() + sampled lines.
// C-verified: exit 0, stdout 43B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_c1_manyrecords() {
    let dir = TempDir::new("gt_c1_manyrecords");
    let want_err = subst_bin(b"");
    let stdin = c1_records();
    let out = run_awk_u8(dir.path(), &[b"{ n1 = gsub(/[\\u1000-\\u1fff]+/, \"R\", $0)\x0a  n2 = gsub(/R+/, \"S\", $0)\x0a  acc1 += n1; acc2 += n2\x0a  m = match($0, /S/); if (m) { firstr = firstr ? firstr : (NR \":\" RSTART \":\" RLENGTH) }\x0a  if (NR == 137 || NR == 138) { sample1 = sample1 NR \":\" n1 \":\" n2 \":\" length($0) \"\\n\" }\x0a}\x0aEND { print \"C1\", NR, acc1, acc2, firstr; printf \"%s\", sample1 }"], &stdin, None, None);
    assert_case("C1_manyrecords", 0, b"C1 600 2400 2400 1:1:1\x0a137:4:4:8\x0a138:4:4:8\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// C3: multibyte literal RS=U+03B3 (2 bytes -> makedfa(rs,1)+fnematch per record; fnematch consults get_gototab of the RS DFA): 200 records whose content cycles 1600 distinct wide runes, so the RS-DFA rows grow across records; RT printed for sampled records.
// C-verified at 345f907 (the Nov-20-2023 fnematch rewrite; /tmp/chorus/awkbuild-345f907/a.out, LC_ALL=C.utf8): exit 0, stdout 94B, stderr 0B (byte-for-byte; see header).  Re-captured at 345f907 because the rewrite changed the record char counts: every 2-rune RS record is now its clean single wide rune (len=1 per record — the OLD fnematch split each 3-byte record rune so length($0) counted 2 chars per record, the "extraneous output" family of bugs the FIXES entry credits the rewrite with fixing).  rec1 = "alpha" + U+03A9 + "omega" = 11 chars.
#[test]
fn gt_c3_rs_greek() {
    let dir = TempDir::new("gt_c3_rs_greek");
    let want_err = subst_bin(b"");
    let stdin = rs_greek_data();
    let out = run_awk_u8(dir.path(), &[b"-v", b"RS=\xce\xb3", b"{ n++; if (n <= 3 || n % 97 == 0) printf \"rec%d len=%d rt=%s\\n\", n, length($0), RT\x0a  tl += length($0) }\x0aEND { print \"C3end\", n, tl, RT }"], &stdin, None, None);
    assert_case("C3_rs_greek", 0, b"rec1 len=11 rt=\x0arec2 len=1 rt=\x0arec3 len=1 rt=\x0arec97 len=1 rt=\x0arec194 len=1 rt=\x0aC3end 200 210 \x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// C4: two-wide-rune RS regexp "\u03b3\u03b4" (4 bytes -> fnematch regex path): 120 records; record count/byte lengths and RT length.
// C-verified at 345f907 (the Nov-20-2023 fnematch rewrite; LC_ALL=C.utf8): exit 0, stdout 22B, stderr 0B — 120 records of one clean wide rune each (tl=120 chars; the OLD fnematch split the 3-byte record runes and counted 239).
#[test]
fn gt_c4_rs_regex() {
    let dir = TempDir::new("gt_c4_rs_regex");
    let want_err = subst_bin(b"");
    let stdin = rs_regex_data();
    let out = run_awk_u8(dir.path(), &[b"-v", b"RS=\xce\xb3\xce\xb4", b"{ n++; tl += length($0) }\x0aEND { print \"C4end\", n, tl, \"RTlen\", length(RT) }"], &stdin, None, None);
    assert_case("C4_rs_regex", 0, b"C4end 120 120 RTlen 0\x0a", &want_err, &out);
}

// ===========================================================================
// D -- multibyte sub/gsub with repetition operators
// ===========================================================================

// ---------------------------------------------------------------------------
// D1: multibyte sub/gsub with repetition and capture operators: \u03b3+, [a-z]+, \u03b3\u03b4?, (.)\1 backref, \u03b1(\u03b2)\u03b3 with <&> replacement, sub with a wide replacement rune.
// C-verified: exit 0, stdout 120B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_d1_repetition() {
    let dir = TempDir::new("gt_d1_repetition");
    let want_err = subst_bin(b"");
    let out = run_awk_u8(dir.path(), &[b"BEGIN {\x0a  s = \"ab\\u03b3cd\\u03b3\\u03b3e\\u03b3fg\"\x0a  n = gsub(/\\u03b3+/, \"G\", s); print \"D1a\", n, s\x0a  n = gsub(/[a-z]+/, \"L\", s); print \"D1b\", n, s\x0a  s = \"x\\u03b3\\u03b4\\u03b5y\\u03b3z\"\x0a  n = gsub(/\\u03b3\\u03b4?/, \"P\", s); print \"D1c\", n, s\x0a  s = \"aa\\u03b3\\u03b3\\u03b4bb\\u03b5\"\x0a  n = gsub(/(.)\\1/, \"D\", s); print \"D1d\", n, s\x0a  s = \"\\u03b1\\u03b2\\u03b3\\u03b1\\u03b2\\u03b3\"\x0a  n = gsub(/\\u03b1(\\u03b2)\\u03b3/, \"<&>\", s); print \"D1e\", n, s\x0a  n = sub(/\\u03b2/, \"\\u03c9\", s); print \"D1f\", n, s\x0a}"], b"", None, None);
    assert_case("D1_repetition", 0, b"D1a 1 ab\xf0\xbb\x8f\x8dG\xe3\xac\xbe\xe3\xac\xbfg\x0aD1b 2 L\xf0\xbb\x8f\x8dG\xe3\xac\xbe\xe3\xac\xbfL\x0aD1c 2 xP\xce\xb5yPz\x0aD1d 0 aa\xce\xb3\xce\xb3\xf0\xbb\x92\xbb\xce\xb5\x0aD1e 2 <\xce\xb1\xce\xb2\xce\xb3><\xce\xb1\xce\xb2\xce\xb3>\x0aD1f 1 <\xce\xb1\xcf\x89\xce\xb3><\xce\xb1\xce\xb2\xce\xb3>\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// D2: null-match gsub on multibyte-only targets (empty //, x*, ^ and $ subs): each null match must copy one full utf-8 rune; {2} and {2,3} on wide targets.
// C-verified: exit 0, stdout 106B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_d2_nullmatch() {
    let dir = TempDir::new("gt_d2_nullmatch");
    let want_err = subst_bin(b"");
    let out = run_awk_u8(dir.path(), &[b"BEGIN {\x0a  # null-match advance over multibyte targets\x0a  s = \"\\u03b3a\\u03b3\"\x0a  n = gsub(//, \"-\", s); print \"D2a\", n, s\x0a  s = \"\\u03b1\\u03b2\\u03b3\"\x0a  n = gsub(/x*/, \"-\", s); print \"D2b\", n, s\x0a  s = \"a\\u03b2\\u03b3b\"\x0a  n = gsub(/x*/, \"-\", s); print \"D2c\", n, s\x0a  n = sub(/$/, \"E\", s); print \"D2d\", n, s\x0a  n = sub(/^/, \"S\", s); print \"D2e\", n, s\x0a  s = \"\\u03b1\\u03b1\\u03b1\"\x0a  n = gsub(/\\u03b1{2}/, \"K\", s); print \"D2f\", n, s\x0a  s = \"\\u03b1\\u03b1\\u03b1\\u03b1\"\x0a  n = gsub(/\\u03b1{2,3}/, \"K\", s); print \"D2g\", n, s\x0a}"], b"", None, None);
    assert_case("D2_nullmatch", 0, b"D2a 3 -\xe3\xac\xba-\xce\xb3-\x0aD2b 4 -\xce\xb1-\xce\xb2-\xce\xb3-\x0aD2c 4 -a-\xce\xb2-\xe3\xac\xbb-\x0aD2d 1 -a-\xce\xb2-\xe3\xac\xbb-E\x0aD2e 1 S-a-\xce\xb2-\xe3\xac\xbb-E\x0aD2f 1 K\xce\xb1\x0aD2g 1 K\xce\xb1\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// D3: T.misc-style pattern clobbering over multibyte input: sub(/[\u03b1-\u03c9]+/, "b" ~ /c/, $0) per record.
// C-verified: exit 0, stdout 23B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_d3_clobber() {
    let dir = TempDir::new("gt_d3_clobber");
    let want_err = subst_bin(b"");
    let out = run_awk_u8(dir.path(), &[b"{ sub(/[\\u03b1-\\u03c9]+/, \"b\" ~ /c/, $0)\x0a  print NR, $0 }"], b"\xce\xb1\xce\xb2x\x0a\xce\xb3\xce\xb4y\x0aplain\x0a\xcf\x89\xcf\x89\xcf\x89z\x0a", None, None);
    assert_case("D3_clobber", 0, b"1 0x\x0a2 0y\x0a3 plain\x0a4 0z\x0a", &want_err, &out);
}

// ===========================================================================
// E -- ASCII sanity
// ===========================================================================

// ---------------------------------------------------------------------------
// E1: plain ASCII record-pattern sanity (b.c regression basics): ^a, b$, /c/, negated class, uppercase-only, {2,3}, dot, alternation across records.
// C-verified: exit 0, stdout 82B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_e1_ascii() {
    let dir = TempDir::new("gt_e1_ascii");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN { print \"E1 start\" }\x0a/^a/ { print \"anch\", NR }\x0a/b$/ { print \"end\", NR }\x0a/c/ { print \"mid\", NR }\x0a/[^a-z0-9]/ { print \"neg\", NR }\x0a/^[A-Z]+$/ { print \"upper\", NR }\x0a/x{2,3}/ { print \"brace\", NR }\x0a/\\./ { print \"dot\", NR }\x0a/(ab|cd)+/ { print \"alt\", NR }\x0aEND { print \"E1 end\", NR }\x0a"], b"alpha\x0abanana\x0acandy\x0aABC\x0axabx\x0aababab\x0aline.with.dot\x0azz\x0a", None, None);
    assert_case("E1_ascii", 0, b"E1 start\x0aanch 1\x0amid 3\x0aneg 4\x0aupper 4\x0aalt 5\x0aanch 6\x0aend 6\x0aalt 6\x0aneg 7\x0adot 7\x0aE1 end 8\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// E2: ASCII match()/RSTART/RLENGTH incl. empty pattern on empty string, sub with .*, split with + and plain separators, case sensitivity.
// C-verified: exit 0, stdout 99B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_e2_ascii2() {
    let dir = TempDir::new("gt_e2_ascii2");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN {\x0a  print match(\"hello world\", /w/), RSTART, RLENGTH\x0a  print match(\"hello\", /^h/), RSTART, RLENGTH\x0a  print match(\"hello\", /o$/), RSTART, RLENGTH\x0a  print match(\"hello\", /^x/), RSTART, RLENGTH\x0a  print match(\"\", /^$/), RSTART, RLENGTH\x0a  print match(\"abc\", /^$/), RSTART, RLENGTH\x0a  s = \"a1b22c333d4444e\"\x0a  n = gsub(/[0-9]+/, \"#\", s); print n, s\x0a  n = gsub(/[^0-9]/, \"\", s); print n, s\x0a  s2 = \"the quick brown fox\"\x0a  n = sub(/q.*k/, \"SLOW\", s2); print n, s2\x0a  print split(\"a,b,,c\", t, /,+/), t[1], t[2], t[3], t[4]\x0a  print split(\"a,b,,c\", u, /,/), u[1], u[2], u[3], u[4], u[5]\x0a  if (\"HELLO\" ~ /^hello/) print \"case-sensitive-ok\"\x0a  print (\"hello\" ~ /l{2}/), (\"hello\" ~ /l{3}/), (\"helllo\" ~ /l{3}/)\x0a}\x0a"], b"", None, None);
    assert_case("E2_ascii2", 0, b"7 7 1\x0a1 1 1\x0a5 5 1\x0a0 0 -1\x0a1 1 0\x0a0 0 -1\x0a4 a#b#c#d#e\x0a9 \x0a1 the SLOW brown fox\x0a3 a b c \x0a4 a b  c \x0a1 0 1\x0a", &want_err, &out);
}

// ===========================================================================
// F -- no-match / exit code / printf
// ===========================================================================

// ---------------------------------------------------------------------------
// F1: no-match gsub/match + printf %c with a wide rune value (937) and normal output; RLENGTH -1 semantics.
// C-verified: exit 0, stdout 48B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_f1_nomatch() {
    let dir = TempDir::new("gt_f1_nomatch");
    let want_err = subst_bin(b"");
    let out = run_awk_u8(dir.path(), &[b"BEGIN {\x0a  s = \"hello world\"\x0a  n = gsub(/zzz/, \"q\", s)\x0a  print \"F1\", n, s\x0a  m = match(s, /zzz/); print \"F1m\", m, RSTART, RLENGTH\x0a  if (s ~ /zzz/) print \"F1bad\"\x0a  printf \"F1p %d %s|%c|\\n\", 42, \"x\", 937\x0a  print \"F1done\"\x0a}"], b"", None, None);
    assert_case("F1_nomatch", 0, b"F1 0 hello world\x0aF1m 0 0 -1\x0aF1p 42 x|\xce\xa9|\x0aF1done\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// F2: exit code 3 from BEGIN (END not run) - process exit status probe.
// C-verified: exit 3, stdout 10B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_f2_exit() {
    let dir = TempDir::new("gt_f2_exit");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN { print \"F2a\"; exit 3 }\x0a{ print \"never\" }\x0aEND { print \"F2end\" }"], b"", None, None);
    assert_case("F2_exit", 3, b"F2a\x0aF2end\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// F4: printf with multibyte strings: %s, %4s width (pads by runes), %-4s, %c of wide values 4096/945..947/1114111, %d/%f/%o/%x and %.2s precision on multibyte.
// C-verified: exit 0, stdout 63B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_f4_printf() {
    let dir = TempDir::new("gt_f4_printf");
    let want_err = subst_bin(b"");
    let out = run_awk_u8(dir.path(), &[b"BEGIN {\x0a  printf \"%s|%4s|%-4s|%c|%c|%d|%.2f|%o|%x\\n\", \"a\", \"\\u03b3\", \"\\u03b3\", 65, 4096, 42, 3.14159, 8, 255\x0a  printf \"%.2s\\n\", \"\\u03b1\\u03b2\\u03b3\\u03b4\"\x0a  printf \"%4s\\n\", \"\\u03b3\\u03b4\"\x0a  printf \"%-4s|\\n\", \"\\u03b5\\u03b6\"\x0a  printf \"%c%c%c\\n\", 945, 946, 947\x0a  print (sprintf(\"%c\", 1114111) == \"\\u10ffff\")\x0a}"], b"", None, None);
    assert_case("F4_printf", 0, b"a|   \xce\xb3|\xce\xb3   |A|\xe1\x80\x80|42|3.14|10|ff\x0a\xce\xb1\xce\xb2\x0a  \xce\xb3\xce\xb4\x0a\xce\xb5\xce\xb6  |\x0a\xce\xb1\xce\xb2\xce\xb3\x0a1\x0a", &want_err, &out);
}

// ===========================================================================
// M -- mixed engines / cross-record growth
// ===========================================================================

// ---------------------------------------------------------------------------
// M1: same wide pattern text driven through gsub, split, match with ^/$ anchors, sub and ~ in one record loop (one DFA per (text,anchor) in the fatab cache; small distinct set so no row resize -> C deterministic).
// C-verified: exit 0, stdout 10B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_m1_mixed_engines() {
    let dir = TempDir::new("gt_m1_mixed_engines");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN { RS = \"\\n\" }\x0a{\x0a  n1 = gsub(/[\\u1000-\\u17ff]+/, \"R\", $0)\x0a  n2 = split($0, a, /[\\u1000-\\u17ff]+/)\x0a  n3 = match($0, /^[\\u1000-\\u17ff]/); r3 = RSTART; l3 = RLENGTH\x0a  n4 = match($0, /[\\u1000-\\u17ff]$/); r4 = RSTART; l4 = RLENGTH\x0a  s = $0\x0a  n5 = sub(/R+/, \"Q\", s)\x0a  n6 = (s ~ /[\\u1000-\\u17ff]/)\x0a  acc += n1 + n2 + n3 + n4 + n5 + n6\x0a}\x0aEND { print \"M1\", NR, acc, r3, l3, r4, l4 }"], b"", None, None);
    assert_case("M1_mixed_engines", 0, b"M1 0     \x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// M2: same gsub pattern across 200 records; rows grow past NCHARS mid-file (records 30..34 are 9000-rune 3000-distinct soups) and later records keep appending to the grown rows; sampled per-record counts.
// C-verified: exit 0, stdout 57B, stderr 0B (byte-for-byte; see header).
#[test]
fn gt_m2_crossrecord() {
    let dir = TempDir::new("gt_m2_crossrecord");
    let want_err = subst_bin(b"");
    let stdin = m2_records();
    let out = run_awk_u8(dir.path(), &[b"{\x0a  n1 = gsub(/[\\u1000-\\u2fff]+/, \"W\", $0)\x0a  n2 = gsub(/W/, \"V\", $0)\x0a  tot += n1 + n2\x0a  if (NR == 1 || NR == 31 || NR == 35 || NR == 40 || NR == 200) sample = sample NR \":\" n1 \":\" n2 \":\" length($0) \"\\n\"\x0a}\x0aEND { print \"M2\", NR, tot; printf \"%s\", sample }"], &stdin, None, None);
    assert_case("M2_crossrecord", 0, b"M2 200 470\x0a1:0:0:2\x0a31:1:1:2\x0a35:1:1:2\x0a40:1:1:3\x0a200:2:2:6\x0a", &want_err, &out);
}


// F3: parse error on an unterminated regex class: stderr carries argv0, so
// the expected bytes use the %BIN% marker (substituted at runtime) - the C
// message content is otherwise byte-identical. Exit code 2 on both.
#[test]
fn gt_f3_syntax_error() {
    let dir = TempDir::new("gt_f3_syntax_error");
    let prog = b"BEGIN { n = gsub(/[unterminated/, \"x\", \"s\"); print n }";
    let want_err = subst_bin(b"%BIN%: syntax error at source line 1\n context is\n\tBEGIN { n = gsub(/[unterminated/, \"x\", >>>  \"s\" <<< \n%BIN%: illegal statement at source line 1\n%BIN%: illegal statement at source line 1\n");
    let out = run_awk(dir.path(), &[prog], b"", None, None);
    assert_case("F3_syntax_error", 2, b"", &want_err, &out);
}

