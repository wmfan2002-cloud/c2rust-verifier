// Durable integration tests for the `awk` binary (crate `awk`) covering the
// UTF-8 awareness (no --csv): length/index/substr/match count utf-8 sequences, split(s,a,"") and FS="" split per sequence, regexes match runes, \uHHHH escapes in string literals and regexes, printf %s width/precision pads by characters, and printf %c encodes numbers >= 128 as utf-8.  Also gsub/`sub` empty-match (null-match) handling on multi-byte targets: a null match is followed by copying ONE full utf-8 sequence (u8_nextlen) instead of one raw byte (run.c commit 53a653bb, "arnold's fix for gsub null match bug with unicode chars"), so the old code's split multi-byte characters no longer receive replacement insertions between their bytes.
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit 0a497bc5a1ad,
// "Merge branch 'csv' into staging", --csv record/field semantics + UTF-8
// awareness + NaN relational rules; scratch build /tmp/chorus/awkbuild-0a497/
// a.out, built 2026-09-05 from the C worktree
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view) on the
// identical input: stdout, stderr and exit code match byte-for-byte.  The
// generator ran the Rust binary against that C reference on every case below
// (differential sweep, 0 disagreements) and then embedded the C bytes as the
// expectations; argv0 was normalized to %BIN% and the tests substitute the
// real Rust binary path at runtime.  Runs executed with LC_ALL=C from an
// empty scratch dir.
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
// 115 utf-8-intent cases were switched run_awk -> run_awk_u8 (LC_ALL=C.utf8);
// all 115 old expectations survived C-under-C.utf8 byte-for-byte (the
// multibyte mode reproduces the pre-cf7cbbb always-utf8 behavior on these
// inputs), confirmed by running the swapped-in C reference through this very
// file's tests (see run_awk_in / CHORUS_AWK_DUMP hook).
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
            "chorus-awk-it-{}-{}-{}",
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

fn write_files(dir: &Path, files: &[(&str, &[u8])]) {
    for (name, data) in files {
        std::fs::write(dir.join(name), data).unwrap();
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

#[test]
fn u01_len_ascii() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'hello\n'
    let dir = TempDir::new("u01_len_ascii");
    let out = run_awk(dir.path(), &[b"{ print length($0) }"], b"hello\x0a", None, None);
    assert_case("u01_len_ascii", 0, b"5\x0a", b"", &out);
}

#[test]
fn u02_len_greek() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("u02_len_greek");
    let out = run_awk_u8(dir.path(), &[b"{ print length($0) }"], b"\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("u02_len_greek", 0, b"6\x0a", b"", &out);
}

#[test]
fn u03_len_jp() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'\xe3\x81\xae\xe4\xbb\x8a\xe3\x81\x8c\xe3\x81\x9d\xe3\x81\xae\xe6\x99\x82\xe3\x81\xa0\n'
    let dir = TempDir::new("u03_len_jp");
    let out = run_awk_u8(dir.path(), &[b"{ print length($0) }"], b"\xe3\x81\xae\xe4\xbb\x8a\xe3\x81\x8c\xe3\x81\x9d\xe3\x81\xae\xe6\x99\x82\xe3\x81\xa0\x0a", None, None);
    assert_case("u03_len_jp", 0, b"7\x0a", b"", &out);
}

#[test]
fn u04_len_emoji() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'\xf0\x9f\x98\x80\n'
    let dir = TempDir::new("u04_len_emoji");
    let out = run_awk_u8(dir.path(), &[b"{ print length($0) }"], b"\xf0\x9f\x98\x80\x0a", None, None);
    assert_case("u04_len_emoji", 0, b"1\x0a", b"", &out);
}

#[test]
fn u05_len_mixed() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'\xf0\x9f\x96\x95 finger\n'
    let dir = TempDir::new("u05_len_mixed");
    let out = run_awk_u8(dir.path(), &[b"{ print length($0) }"], b"\xf0\x9f\x96\x95 finger\x0a", None, None);
    assert_case("u05_len_mixed", 0, b"8\x0a", b"", &out);
}

#[test]
fn u06_len_invalid_byte() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'a\xffb\n'
    let dir = TempDir::new("u06_len_invalid_byte");
    let out = run_awk(dir.path(), &[b"{ print length($0) }"], b"a\xffb\x0a", None, None);
    assert_case("u06_len_invalid_byte", 0, b"3\x0a", b"", &out);
}

#[test]
fn u07_len_invalid_mid() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'a\xce\xb2\x80\n'
    let dir = TempDir::new("u07_len_invalid_mid");
    let out = run_awk_u8(dir.path(), &[b"{ print length($0) }"], b"a\xce\xb2\x80\x0a", None, None);
    assert_case("u07_len_invalid_mid", 0, b"3\x0a", b"", &out);
}

#[test]
fn u08_len_invalid_2() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'a\xc3(\n'
    let dir = TempDir::new("u08_len_invalid_2");
    let out = run_awk(dir.path(), &[b"{ print length($0) }"], b"a\xc3(\x0a", None, None);
    assert_case("u08_len_invalid_2", 0, b"3\x0a", b"", &out);
}

#[test]
fn u09_len_4byte() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'a\xf0\x9d\x84\x9eb\n'
    let dir = TempDir::new("u09_len_4byte");
    let out = run_awk_u8(dir.path(), &[b"{ print length($0) }"], b"a\xf0\x9d\x84\x9eb\x0a", None, None);
    assert_case("u09_len_4byte", 0, b"3\x0a", b"", &out);
}

#[test]
fn u10_index_ascii() {
    // C-verified: awk '{ print index($1,$2) }'   (C exit 0)
    // stdin: b'abc\ta\n'
    let dir = TempDir::new("u10_index_ascii");
    let out = run_awk(dir.path(), &[b"{ print index($1,$2) }"], b"abc\x09a\x0a", None, None);
    assert_case("u10_index_ascii", 0, b"1\x0a", b"", &out);
}

#[test]
fn u11_index_utf() {
    // C-verified: awk '-F\t' '{ print index($1,$2) }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0\xe5\x9c\xa8\xe6\x98\xaf\xe6\x97\xb6\xe5\x80\x99\xe4\xba\x86\t\xe4\xba\x86\n'
    let dir = TempDir::new("u11_index_utf");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print index($1,$2) }"], b"\xe7\x8e\xb0\xe5\x9c\xa8\xe6\x98\xaf\xe6\x97\xb6\xe5\x80\x99\xe4\xba\x86\x09\xe4\xba\x86\x0a", None, None);
    assert_case("u11_index_utf", 0, b"6\x0a", b"", &out);
}

#[test]
fn u12_index_utf_mid() {
    // C-verified: awk '-F\t' '{ print index($1,$2) }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0x\xe5\x9c\xa8\xe6\x98\xaf\xe6\x97\xb6\xe5\x80\x99\xe4\xba\x86\tx\n'
    let dir = TempDir::new("u12_index_utf_mid");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print index($1,$2) }"], b"\xe7\x8e\xb0x\xe5\x9c\xa8\xe6\x98\xaf\xe6\x97\xb6\xe5\x80\x99\xe4\xba\x86\x09x\x0a", None, None);
    assert_case("u12_index_utf_mid", 0, b"2\x0a", b"", &out);
}

#[test]
fn u13_index_utf_no() {
    // C-verified: awk '-F\t' '{ print index($1,$2) }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0\xe5\x9c\xa8\xe6\x98\xaf\xe6\x97\xb6\xe5\x80\x99\xe4\xba\x86\tx\n'
    let dir = TempDir::new("u13_index_utf_no");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ print index($1,$2) }"], b"\xe7\x8e\xb0\xe5\x9c\xa8\xe6\x98\xaf\xe6\x97\xb6\xe5\x80\x99\xe4\xba\x86\x09x\x0a", None, None);
    assert_case("u13_index_utf_no", 0, b"0\x0a", b"", &out);
}

#[test]
fn u14_index_utf_emoji_gap() {
    // C-verified: awk '-F\t' '{ print index($1,$2) }'   (C exit 0)
    // stdin: b'\xf0\x9f\x96\x95 finger\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\tf\n'
    let dir = TempDir::new("u14_index_utf_emoji_gap");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print index($1,$2) }"], b"\xf0\x9f\x96\x95 finger\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\x09f\x0a", None, None);
    assert_case("u14_index_utf_emoji_gap", 0, b"3\x0a", b"", &out);
}

#[test]
fn u15_index_utf_emoji_needle() {
    // C-verified: awk '-F\t' '{ print index($1,$2) }'   (C exit 0)
    // stdin: b'\xf0\x9f\x96\x95 finger\xf0\x9f\x96\x95\tr\xf0\x9f\x96\x95\n'
    let dir = TempDir::new("u15_index_utf_emoji_needle");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print index($1,$2) }"], b"\xf0\x9f\x96\x95 finger\xf0\x9f\x96\x95\x09r\xf0\x9f\x96\x95\x0a", None, None);
    assert_case("u15_index_utf_emoji_needle", 0, b"8\x0a", b"", &out);
}

#[test]
fn u16_index_multibyte_empty() {
    // C-verified: awk '-F\t' '{ print index($1,$2) }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0\xe5\x9c\xa8\xe6\x98\xaf\xe6\x97\xb6\xe5\x80\x99\xe4\xba\x86\t\n'
    let dir = TempDir::new("u16_index_multibyte_empty");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ print index($1,$2) }"], b"\xe7\x8e\xb0\xe5\x9c\xa8\xe6\x98\xaf\xe6\x97\xb6\xe5\x80\x99\xe4\xba\x86\x09\x0a", None, None);
    assert_case("u16_index_multibyte_empty", 0, b"1\x0a", b"", &out);
}

#[test]
fn u17_substr_ascii() {
    // C-verified: awk '{ print substr($0,2,3) }'   (C exit 0)
    // stdin: b'abcdef\n'
    let dir = TempDir::new("u17_substr_ascii");
    let out = run_awk(dir.path(), &[b"{ print substr($0,2,3) }"], b"abcdef\x0a", None, None);
    assert_case("u17_substr_ascii", 0, b"bcd\x0a", b"", &out);
}

#[test]
fn u18_substr_greek() {
    // C-verified: awk '{ print substr($0,2,3) }'   (C exit 0)
    // stdin: b'\xce\xa4\xcf\x89\xcf\x81\xce\xb1 \xce\xb5\xce\xb9\xce\xbd\xce\xb1\xce\xb9 \xce\xb7\n'
    let dir = TempDir::new("u18_substr_greek");
    let out = run_awk_u8(dir.path(), &[b"{ print substr($0,2,3) }"], b"\xce\xa4\xcf\x89\xcf\x81\xce\xb1 \xce\xb5\xce\xb9\xce\xbd\xce\xb1\xce\xb9 \xce\xb7\x0a", None, None);
    assert_case("u18_substr_greek", 0, b"\xcf\x89\xcf\x81\xce\xb1\x0a", b"", &out);
}

#[test]
fn u19_substr_greek2() {
    // C-verified: awk '{ print substr($0,2,2) }'   (C exit 0)
    // stdin: b'\xce\xa4\xcf\x89\n'
    let dir = TempDir::new("u19_substr_greek2");
    let out = run_awk_u8(dir.path(), &[b"{ print substr($0,2,2) }"], b"\xce\xa4\xcf\x89\x0a", None, None);
    assert_case("u19_substr_greek2", 0, b"\xcf\x89\x0a", b"", &out);
}

#[test]
fn u20_substr_kor() {
    // C-verified: awk '{ print substr($0,2,3) }'   (C exit 0)
    // stdin: b'\xec\xa7\x80\xea\xb8\x88 \xec\x9d\xb4\xec\xa0\x88\xed\x98\xb8\xec\x9d\x98\n'
    let dir = TempDir::new("u20_substr_kor");
    let out = run_awk_u8(dir.path(), &[b"{ print substr($0,2,3) }"], b"\xec\xa7\x80\xea\xb8\x88 \xec\x9d\xb4\xec\xa0\x88\xed\x98\xb8\xec\x9d\x98\x0a", None, None);
    assert_case("u20_substr_kor", 0, b"\xea\xb8\x88 \xec\x9d\xb4\x0a", b"", &out);
}

#[test]
fn u21_substr_rus_mix() {
    // C-verified: awk '{ print substr($0,2,3) }'   (C exit 0)
    // stdin: b'x\xd0\xbfy\xd1\x80\xd0\xb8\xd0\xb9\xd1\x82\xd0\xb8\n'
    let dir = TempDir::new("u21_substr_rus_mix");
    let out = run_awk_u8(dir.path(), &[b"{ print substr($0,2,3) }"], b"x\xd0\xbfy\xd1\x80\xd0\xb8\xd0\xb9\xd1\x82\xd0\xb8\x0a", None, None);
    assert_case("u21_substr_rus_mix", 0, b"\xd0\xbfy\xd1\x80\x0a", b"", &out);
}

#[test]
fn u22_substr_char_slice_byte_boundary() {
    // C-verified: awk '{ print substr($0,1,1) "|" substr($0,2,1) "|" substr($0,3,1) }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("u22_substr_char_slice_byte_boundary");
    let out = run_awk_u8(dir.path(), &[b"{ print substr($0,1,1) \"|\" substr($0,2,1) \"|\" substr($0,3,1) }"], b"\xce\xb1\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("u22_substr_char_slice_byte_boundary", 0, b"\xce\xb1|\xce\xb2|\xce\xb3\x0a", b"", &out);
}

#[test]
fn u23_substr_beyond() {
    // C-verified: awk '{ print "[" substr($0,3,10) "]" }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\n'
    let dir = TempDir::new("u23_substr_beyond");
    let out = run_awk_u8(dir.path(), &[b"{ print \"[\" substr($0,3,10) \"]\" }"], b"\xce\xb1\xce\xb2\x0a", None, None);
    assert_case("u23_substr_beyond", 0, b"[]\x0a", b"", &out);
}

#[test]
fn u24_substr_0() {
    // C-verified: awk '{ print "[" substr($0,0,2) "]" }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("u24_substr_0");
    let out = run_awk_u8(dir.path(), &[b"{ print \"[\" substr($0,0,2) \"]\" }"], b"\xce\xb1\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("u24_substr_0", 0, b"[\xce\xb1\xce\xb2]\x0a", b"", &out);
}

#[test]
fn u25_match_ascii() {
    // C-verified: awk '{ print match($1,$2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'abc\ta\n'
    let dir = TempDir::new("u25_match_ascii");
    let out = run_awk(dir.path(), &[b"{ print match($1,$2), RSTART, RLENGTH }"], b"abc\x09a\x0a", None, None);
    assert_case("u25_match_ascii", 0, b"1 1 1\x0a", b"", &out);
}

#[test]
fn u26_match_noclass() {
    // C-verified: awk '-F\t' '{ print match($1,$2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\t[^\xe3\x81\x99]\n'
    let dir = TempDir::new("u26_match_noclass");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print match($1,$2), RSTART, RLENGTH }"], b"\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\x09[^\xe3\x81\x99]\x0a", None, None);
    assert_case("u26_match_noclass", 0, b"2 2 1\x0a", b"", &out);
}

#[test]
fn u27_match_hiragana_range() {
    // C-verified: awk '-F\t' '{ print match($1,$2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\t[^\xe3\x81\x81-\xe3\x82\x96]\n'
    let dir = TempDir::new("u27_match_hiragana_range");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print match($1,$2), RSTART, RLENGTH }"], b"\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\x09[^\xe3\x81\x81-\xe3\x82\x96]\x0a", None, None);
    assert_case("u27_match_hiragana_range", 0, b"5 5 1\x0a", b"", &out);
}

#[test]
fn u28_match_multiple() {
    // C-verified: awk '-F\t' '{ print match($1,$2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\t\xe3\x81\xae.*\xe3\x81\xae\n'
    let dir = TempDir::new("u28_match_multiple");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print match($1,$2), RSTART, RLENGTH }"], b"\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\x09\xe3\x81\xae.*\xe3\x81\xae\x0a", None, None);
    assert_case("u28_match_multiple", 0, b"4 4 4\x0a", b"", &out);
}

#[test]
fn u29_match_dot_one_char() {
    // C-verified: awk '-F\t' '{ print match($1,$2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'\xce\xa4\xcf\x89\xcf\x81\xce\xb1\t\xcf\x89.\n'
    let dir = TempDir::new("u29_match_dot_one_char");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print match($1,$2), RSTART, RLENGTH }"], b"\xce\xa4\xcf\x89\xcf\x81\xce\xb1\x09\xcf\x89.\x0a", None, None);
    assert_case("u29_match_dot_one_char", 0, b"2 2 2\x0a", b"", &out);
}

#[test]
fn u30_match_nomatch() {
    // C-verified: awk '-F\t' '{ print match($1,$2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'\xce\xa4\xcf\x89\xcf\x81\xce\xb1\tx+\n'
    let dir = TempDir::new("u30_match_nomatch");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ print match($1,$2), RSTART, RLENGTH }"], b"\xce\xa4\xcf\x89\xcf\x81\xce\xb1\x09x+\x0a", None, None);
    assert_case("u30_match_nomatch", 0, b"0 0 -1\x0a", b"", &out);
}

#[test]
fn u31_match_greek_range() {
    // C-verified: awk '-F\t' '{ print match($1,$2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'\xce\xa4\xcf\x89\xcf\x81\xce\xb1 \xce\xb5\xce\xb9\xce\xbd\xce\xb1\xce\xb9 \xce\xb7\t[\xce\xb1-\xcf\x89]+\n'
    let dir = TempDir::new("u31_match_greek_range");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print match($1,$2), RSTART, RLENGTH }"], b"\xce\xa4\xcf\x89\xcf\x81\xce\xb1 \xce\xb5\xce\xb9\xce\xbd\xce\xb1\xce\xb9 \xce\xb7\x09[\xce\xb1-\xcf\x89]+\x0a", None, None);
    assert_case("u31_match_greek_range", 0, b"2 2 3\x0a", b"", &out);
}

#[test]
fn u32_match_greek_upper_range() {
    // C-verified: awk '-F\t' '{ print match($1,$2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'xxx\xce\xa4\xcf\x89\xcf\x81\xce\xb1 \xce\xb5\xce\xb9\xce\xbd\xce\xb1\xce\xb9 \xce\xb7\t[\xce\x91-\xce\xa9]\n'
    let dir = TempDir::new("u32_match_greek_upper_range");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ print match($1,$2), RSTART, RLENGTH }"], b"xxx\xce\xa4\xcf\x89\xcf\x81\xce\xb1 \xce\xb5\xce\xb9\xce\xbd\xce\xb1\xce\xb9 \xce\xb7\x09[\xce\x91-\xce\xa9]\x0a", None, None);
    assert_case("u32_match_greek_upper_range", 0, b"4 4 1\x0a", b"", &out);
}

#[test]
fn u33_match_dot_class_span() {
    // C-verified: awk '-F\t' '{ print match($1,$2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'\xce\xa4\xcf\x89\xcf\x81\xce\xb1 \xce\xb5\xce\xb9\xce\xbd\xce\xb1\xce\xb9 \xce\xb7\t\xce\xb1.*\xce\xb1\n'
    let dir = TempDir::new("u33_match_dot_class_span");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print match($1,$2), RSTART, RLENGTH }"], b"\xce\xa4\xcf\x89\xcf\x81\xce\xb1 \xce\xb5\xce\xb9\xce\xbd\xce\xb1\xce\xb9 \xce\xb7\x09\xce\xb1.*\xce\xb1\x0a", None, None);
    assert_case("u33_match_dot_class_span", 0, b"4 4 6\x0a", b"", &out);
}

#[test]
fn u34_match_utf_needle_ascii_str() {
    // C-verified: awk '{ print match($0, /γ/) " " RSTART " " RLENGTH }'   (C exit 0)
    // stdin: b'a\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("u34_match_utf_needle_ascii_str");
    let out = run_awk_u8(dir.path(), &[b"{ print match($0, /\xce\xb3/) \" \" RSTART \" \" RLENGTH }"], b"a\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("u34_match_utf_needle_ascii_str", 0, b"3 3 1\x0a", b"", &out);
}

#[test]
fn u35_split_empty_utf() {
    // C-verified: awk '{ n=split($0,a,""); printf "%d", n; for(i=1;i<=n;i++) printf "[%s]", a[i]; print "" }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("u35_split_empty_utf");
    let out = run_awk_u8(dir.path(), &[b"{ n=split($0,a,\"\"); printf \"%d\", n; for(i=1;i<=n;i++) printf \"[%s]\", a[i]; print \"\" }"], b"\xce\xb1\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("u35_split_empty_utf", 0, b"3[\xce\xb1][\xce\xb2][\xce\xb3]\x0a", b"", &out);
}

#[test]
fn u36_split_empty_mixed() {
    // C-verified: awk '{ n=split($0,a,""); printf "%d", n; for(i=1;i<=n;i++) printf "[%s]", a[i]; print "" }'   (C exit 0)
    // stdin: b'a\xce\xb2\xce\xb3d\n'
    let dir = TempDir::new("u36_split_empty_mixed");
    let out = run_awk_u8(dir.path(), &[b"{ n=split($0,a,\"\"); printf \"%d\", n; for(i=1;i<=n;i++) printf \"[%s]\", a[i]; print \"\" }"], b"a\xce\xb2\xce\xb3d\x0a", None, None);
    assert_case("u36_split_empty_mixed", 0, b"4[a][\xce\xb2][\xce\xb3][d]\x0a", b"", &out);
}

#[test]
fn u37_split_empty_emoji() {
    // C-verified: awk '{ n=split($0,a,""); printf "%d", n; for(i=1;i<=n;i++) printf "[%s]", a[i]; print "" }'   (C exit 0)
    // stdin: b'\xf0\x9f\x96\x95x\n'
    let dir = TempDir::new("u37_split_empty_emoji");
    let out = run_awk_u8(dir.path(), &[b"{ n=split($0,a,\"\"); printf \"%d\", n; for(i=1;i<=n;i++) printf \"[%s]\", a[i]; print \"\" }"], b"\xf0\x9f\x96\x95x\x0a", None, None);
    assert_case("u37_split_empty_emoji", 0, b"2[\xf0\x9f\x96\x95][x]\x0a", b"", &out);
}

#[test]
fn u38_split_empty_invalid() {
    // C-verified: awk '{ n=split($0,a,""); printf "%d", n; for(i=1;i<=n;i++) printf "[%s]", a[i]; print "" }'   (C exit 0)
    // stdin: b'a\xffb\n'
    let dir = TempDir::new("u38_split_empty_invalid");
    let out = run_awk(dir.path(), &[b"{ n=split($0,a,\"\"); printf \"%d\", n; for(i=1;i<=n;i++) printf \"[%s]\", a[i]; print \"\" }"], b"a\xffb\x0a", None, None);
    assert_case("u38_split_empty_invalid", 0, b"3[a][\xff][b]\x0a", b"", &out);
}

#[test]
fn u39_fs_empty_utf() {
    // C-verified: awk '-v' 'FS=' '{ print NF; printf "%s", $1; for(i=2;i<=NF;i++) printf "[%s]", $i; print "" }'   (C exit 0)
    // stdin: b'\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\n'
    let dir = TempDir::new("u39_fs_empty_utf");
    let out = run_awk_u8(dir.path(), &[b"-v", b"FS=", b"{ print NF; printf \"%s\", $1; for(i=2;i<=NF;i++) printf \"[%s]\", $i; print \"\" }"], b"\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\x0a", None, None);
    assert_case("u39_fs_empty_utf", 0, b"10\x0a\xe3\x81\x99[\xe3\x81\xb9][\xe3\x81\xa6][\xe3\x81\xae][\xe5\x96\x84][\xe4\xba\xba][\xe3\x81\xae][\xe3\x81\x9f][\xe3\x82\x81][\xe3\x81\xab]\x0a", b"", &out);
}

#[test]
fn u40_fs_empty_emoji() {
    // C-verified: awk '-v' 'FS=' '{ print NF }'   (C exit 0)
    // stdin: b'\xf0\x9f\x98\x80\n'
    let dir = TempDir::new("u40_fs_empty_emoji");
    let out = run_awk_u8(dir.path(), &[b"-v", b"FS=", b"{ print NF }"], b"\xf0\x9f\x98\x80\x0a", None, None);
    assert_case("u40_fs_empty_emoji", 0, b"1\x0a", b"", &out);
}

#[test]
fn u41_fs_empty_mixed() {
    // C-verified: awk '-v' 'FS=' '{ print NF }'   (C exit 0)
    // stdin: b'\xf0\x9f\x96\x95 finger\n'
    let dir = TempDir::new("u41_fs_empty_mixed");
    let out = run_awk_u8(dir.path(), &[b"-v", b"FS=", b"{ print NF }"], b"\xf0\x9f\x96\x95 finger\x0a", None, None);
    assert_case("u41_fs_empty_mixed", 0, b"8\x0a", b"", &out);
}

#[test]
fn u42_fs_empty_invalid() {
    // C-verified: awk '-v' 'FS=' '{ print NF }'   (C exit 0)
    // stdin: b'a\xffb\n'
    let dir = TempDir::new("u42_fs_empty_invalid");
    let out = run_awk(dir.path(), &[b"-v", b"FS=", b"{ print NF }"], b"a\xffb\x0a", None, None);
    assert_case("u42_fs_empty_invalid", 0, b"3\x0a", b"", &out);
}

#[test]
fn u43_dot_single() {
    // C-verified: awk '{ print match($0, /./), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("u43_dot_single");
    let out = run_awk(dir.path(), &[b"{ print match($0, /./), RSTART, RLENGTH }"], b"\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("u43_dot_single", 0, b"1 1 1\x0a", b"", &out);
}

#[test]
fn u44_dot_single_mixed() {
    // C-verified: awk '{ print match($0, /./), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'x\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("u44_dot_single_mixed");
    let out = run_awk(dir.path(), &[b"{ print match($0, /./), RSTART, RLENGTH }"], b"x\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("u44_dot_single_mixed", 0, b"1 1 1\x0a", b"", &out);
}

#[test]
fn u45_sub_dot_one_char() {
    // C-verified: awk '{ sub(/./, "X"); print $0 }'   (C exit 0)
    // stdin: b'\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("u45_sub_dot_one_char");
    let out = run_awk_u8(dir.path(), &[b"{ sub(/./, \"X\"); print $0 }"], b"\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("u45_sub_dot_one_char", 0, b"X\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", b"", &out);
}

#[test]
fn u46_gsub_dot() {
    // C-verified: awk '{ n = gsub(/./, "x"); print n, $0 }'   (C exit 0)
    // stdin: b'\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("u46_gsub_dot");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(/./, \"x\"); print n, $0 }"], b"\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("u46_gsub_dot", 0, b"6 xxxxxx\x0a", b"", &out);
}

#[test]
fn u47_gsub_utf_repl() {
    // C-verified: awk '-F\t' '{ n = gsub($2, $3, $1); print n, $1 }'   (C exit 0)
    // stdin: b'\xe3\x81\xae\xe4\xbb\x8a\xe3\x81\x8c\xe3\x81\x9d\xe3\x81\xae\xe6\x99\x82\xe3\x81\xa0\t\xe3\x81\xae\tNO\n'
    let dir = TempDir::new("u47_gsub_utf_repl");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ n = gsub($2, $3, $1); print n, $1 }"], b"\xe3\x81\xae\xe4\xbb\x8a\xe3\x81\x8c\xe3\x81\x9d\xe3\x81\xae\xe6\x99\x82\xe3\x81\xa0\x09\xe3\x81\xae\x09NO\x0a", None, None);
    assert_case("u47_gsub_utf_repl", 0, b"2 NO\xe4\xbb\x8a\xe3\x81\x8c\xe3\x81\x9dNO\xe6\x99\x82\xe3\x81\xa0\x0a", b"", &out);
}

#[test]
fn u48_sub_utf_emoji_dotstar() {
    // C-verified: awk '-F\t' '{ n = sub($2, $3, $1); print n, $1 }'   (C exit 0)
    // stdin: b'\xf0\x9f\x96\x95 finger\t\xf0\x9f\x96\x95.*g\tFING\n'
    let dir = TempDir::new("u48_sub_utf_emoji_dotstar");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ n = sub($2, $3, $1); print n, $1 }"], b"\xf0\x9f\x96\x95 finger\x09\xf0\x9f\x96\x95.*g\x09FING\x0a", None, None);
    assert_case("u48_sub_utf_emoji_dotstar", 0, b"1 FINGer\x0a", b"", &out);
}

#[test]
fn u49_dollar_anchor_end() {
    // C-verified: awk '{ print ($0 ~ /д$/) }'   (C exit 0)
    // stdin: b'b\xd0\xb4\n'
    let dir = TempDir::new("u49_dollar_anchor_end");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /\xd0\xb4$/) }"], b"b\xd0\xb4\x0a", None, None);
    assert_case("u49_dollar_anchor_end", 0, b"1\x0a", b"", &out);
}

#[test]
fn u50_caret_anchor() {
    // C-verified: awk '{ print ($0 ~ /^λ$/) }'   (C exit 0)
    // stdin: b'\xce\xbb\n'
    let dir = TempDir::new("u50_caret_anchor");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /^\xce\xbb$/) }"], b"\xce\xbb\x0a", None, None);
    assert_case("u50_caret_anchor", 0, b"1\x0a", b"", &out);
}

#[test]
fn u51_caret_dot_dollar() {
    // C-verified: awk '{ print ($0 ~ /^λ.$/), ($0 ~ /^λ$/) }'   (C exit 0)
    // stdin: b'\xce\xbbx\n'
    let dir = TempDir::new("u51_caret_dot_dollar");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /^\xce\xbb.$/), ($0 ~ /^\xce\xbb$/) }"], b"\xce\xbbx\x0a", None, None);
    assert_case("u51_caret_dot_dollar", 0, b"1 0\x0a", b"", &out);
}

#[test]
fn u52_class_greek_range() {
    // C-verified: awk '{ print ($0 ~ /[Α-Ω]/) }'   (C exit 0)
    // stdin: b'a\xce\x94b\n'
    let dir = TempDir::new("u52_class_greek_range");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /[\xce\x91-\xce\xa9]/) }"], b"a\xce\x94b\x0a", None, None);
    assert_case("u52_class_greek_range", 0, b"1\x0a", b"", &out);
}

#[test]
fn u53_class_greek_range_no() {
    // C-verified: awk '{ print ($0 ~ /[Α-Ω]/) }'   (C exit 0)
    // stdin: b'\xce\xb2\n'
    let dir = TempDir::new("u53_class_greek_range_no");
    let out = run_awk_u8(dir.path(), &[b"{ print ($0 ~ /[\xce\x91-\xce\xa9]/) }"], b"\xce\xb2\x0a", None, None);
    assert_case("u53_class_greek_range_no", 0, b"0\x0a", b"", &out);
}

#[test]
fn u54_class_neg_range() {
    // C-verified: awk '{ print ($0 ~ /[^Α-Ω]/) }'   (C exit 0)
    // stdin: b'\xce\xb4\n'
    let dir = TempDir::new("u54_class_neg_range");
    let out = run_awk_u8(dir.path(), &[b"{ print ($0 ~ /[^\xce\x91-\xce\xa9]/) }"], b"\xce\xb4\x0a", None, None);
    assert_case("u54_class_neg_range", 0, b"1\x0a", b"", &out);
}

#[test]
fn u55_class_union() {
    // C-verified: awk '{ print ($0 ~ /[Α-ΔΦ-Ω]/) }'   (C exit 0)
    // stdin: b'\xce\xa0\n'
    let dir = TempDir::new("u55_class_union");
    let out = run_awk_u8(dir.path(), &[b"{ print ($0 ~ /[\xce\x91-\xce\x94\xce\xa6-\xce\xa9]/) }"], b"\xce\xa0\x0a", None, None);
    assert_case("u55_class_union", 0, b"0\x0a", b"", &out);
}

#[test]
fn u56_class_union2() {
    // C-verified: awk '{ print ($0 ~ /[Α-ΔΦ-Ω]/) }'   (C exit 0)
    // stdin: b'\xce\xa3\n'
    let dir = TempDir::new("u56_class_union2");
    let out = run_awk_u8(dir.path(), &[b"{ print ($0 ~ /[\xce\x91-\xce\x94\xce\xa6-\xce\xa9]/) }"], b"\xce\xa3\x0a", None, None);
    assert_case("u56_class_union2", 0, b"0\x0a", b"", &out);
}

#[test]
fn u57_posix_lower() {
    // C-verified: awk '{ print ($0 ~ /Π[[:lower:]]+/) }'   (C exit 0)
    // stdin: b'\xce\xa0ab\n'
    let dir = TempDir::new("u57_posix_lower");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /\xce\xa0[[:lower:]]+/) }"], b"\xce\xa0ab\x0a", None, None);
    assert_case("u57_posix_lower", 0, b"1\x0a", b"", &out);
}

#[test]
fn u58_posix_lower_no() {
    // C-verified: awk '{ print ($0 ~ /Π[[:lower:]]+/) }'   (C exit 0)
    // stdin: b'\xce\xa0X\n'
    let dir = TempDir::new("u58_posix_lower_no");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /\xce\xa0[[:lower:]]+/) }"], b"\xce\xa0X\x0a", None, None);
    assert_case("u58_posix_lower_no", 0, b"0\x0a", b"", &out);
}

#[test]
fn u59_repeat_utf() {
    // C-verified: awk '{ print ($0 ~ /xθ+y/) }'   (C exit 0)
    // stdin: b'x\xce\xb8\xce\xb8\xce\xb8y\n'
    let dir = TempDir::new("u59_repeat_utf");
    let out = run_awk_u8(dir.path(), &[b"{ print ($0 ~ /x\xce\xb8+y/) }"], b"x\xce\xb8\xce\xb8\xce\xb8y\x0a", None, None);
    assert_case("u59_repeat_utf", 0, b"1\x0a", b"", &out);
}

#[test]
fn u60_optional_utf() {
    // C-verified: awk '{ print ($0 ~ /xθ?y/) }'   (C exit 0)
    // stdin: b'xy\n'
    let dir = TempDir::new("u60_optional_utf");
    let out = run_awk_u8(dir.path(), &[b"{ print ($0 ~ /x\xce\xb8?y/) }"], b"xy\x0a", None, None);
    assert_case("u60_optional_utf", 0, b"1\x0a", b"", &out);
}

#[test]
fn u61_alt_utf() {
    // C-verified: awk '{ print ($0 ~ /^στο|τους$/) }'   (C exit 0)
    // stdin: b'x\xcf\x83\xcf\x84\xce\xbf\n'
    let dir = TempDir::new("u61_alt_utf");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /^\xcf\x83\xcf\x84\xce\xbf|\xcf\x84\xce\xbf\xcf\x85\xcf\x82$/) }"], b"x\xcf\x83\xcf\x84\xce\xbf\x0a", None, None);
    assert_case("u61_alt_utf", 0, b"0\x0a", b"", &out);
}

#[test]
fn u62_alt_utf2() {
    // C-verified: awk '{ print ($0 ~ /^στο|τους$/) }'   (C exit 0)
    // stdin: b'a\xcf\x84\xce\xbf\xcf\x85\xcf\x82\n'
    let dir = TempDir::new("u62_alt_utf2");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /^\xcf\x83\xcf\x84\xce\xbf|\xcf\x84\xce\xbf\xcf\x85\xcf\x82$/) }"], b"a\xcf\x84\xce\xbf\xcf\x85\xcf\x82\x0a", None, None);
    assert_case("u62_alt_utf2", 0, b"1\x0a", b"", &out);
}

#[test]
fn u63_group_alt() {
    // C-verified: awk '{ print ($0 ~ /^(στο|τους)$/) }'   (C exit 0)
    // stdin: b'\xcf\x83\xcf\x84\xce\xbf\xcf\x84\xce\xbf\xcf\x85\xcf\x82\n'
    let dir = TempDir::new("u63_group_alt");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /^(\xcf\x83\xcf\x84\xce\xbf|\xcf\x84\xce\xbf\xcf\x85\xcf\x82)$/) }"], b"\xcf\x83\xcf\x84\xce\xbf\xcf\x84\xce\xbf\xcf\x85\xcf\x82\x0a", None, None);
    assert_case("u63_group_alt", 0, b"0\x0a", b"", &out);
}

#[test]
fn u64_group_alt2() {
    // C-verified: awk '{ print ($0 ~ /^(στο|τους)$/) }'   (C exit 0)
    // stdin: b'\xcf\x84\xce\xbf\xcf\x85\xcf\x82\n'
    let dir = TempDir::new("u64_group_alt2");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /^(\xcf\x83\xcf\x84\xce\xbf|\xcf\x84\xce\xbf\xcf\x85\xcf\x82)$/) }"], b"\xcf\x84\xce\xbf\xcf\x85\xcf\x82\x0a", None, None);
    assert_case("u64_group_alt2", 0, b"1\x0a", b"", &out);
}

#[test]
fn u65_str_u_4hex() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u03B1" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("u65_str_u_4hex");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u03B1\" }"], b"", None, None);
    assert_case("u65_str_u_4hex", 0, b"[\xce\xb1]\x0a", b"", &out);
}

#[test]
fn u66_str_u_short_hex() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u3B1" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("u66_str_u_short_hex");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u3B1\" }"], b"", None, None);
    assert_case("u66_str_u_short_hex", 0, b"[\xce\xb1]\x0a", b"", &out);
}

#[test]
fn u67_str_u_8hex() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u000003B1" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("u67_str_u_8hex");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u000003B1\" }"], b"", None, None);
    assert_case("u67_str_u_8hex", 0, b"[\xce\xb11]\x0a", b"", &out);
}

#[test]
fn u68_str_u_emoji() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u1F600" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("u68_str_u_emoji");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u1F600\" }"], b"", None, None);
    assert_case("u68_str_u_emoji", 0, b"[\xf0\x9f\x98\x80]\x0a", b"", &out);
}

#[test]
fn u69_str_u_4byte() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u1D11E" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("u69_str_u_4byte");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u1D11E\" }"], b"", None, None);
    assert_case("u69_str_u_4byte", 0, b"[\xf0\x9d\x84\x9e]\x0a", b"", &out);
}

#[test]
fn u70_str_u_invalid_large() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u110000" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("u70_str_u_invalid_large");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u110000\" }"], b"", None, None);
    assert_case("u70_str_u_invalid_large", 0, b"[\xe0\x82\x80]\x0a", b"", &out);
}

#[test]
fn u71_str_u_mixed_text() {
    // C-verified: awk 'BEGIN { printf "%s\\n", "a\\u03B1b" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("u71_str_u_mixed_text");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%s\\n\", \"a\\u03B1b\" }"], b"", None, None);
    assert_case("u71_str_u_mixed_text", 0, b"a\xe3\xac\x9b\x0a", b"", &out);
}

#[test]
fn u72_str_u_followed_letter() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u03B1x" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("u72_str_u_followed_letter");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u03B1x\" }"], b"", None, None);
    assert_case("u72_str_u_followed_letter", 0, b"[\xce\xb1x]\x0a", b"", &out);
}

#[test]
fn u73_str_u_no_hex() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("u73_str_u_no_hex");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u\" }"], b"", None, None);
    assert_case("u73_str_u_no_hex", 0, b"[]\x0a", b"", &out);
}

#[test]
fn u74_str_u_after_8() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u0000003B1" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("u74_str_u_after_8");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u0000003B1\" }"], b"", None, None);
    assert_case("u74_str_u_after_8", 0, b"[;b1]\x0a", b"", &out);
}

#[test]
fn u75_re_u_match() {
    // C-verified: awk '{ print ($0 ~ /\\u03B1/) }'   (C exit 0)
    // stdin: b'x\xce\xb1y\n'
    let dir = TempDir::new("u75_re_u_match");
    let out = run_awk_u8(dir.path(), &[b"{ print ($0 ~ /\\u03B1/) }"], b"x\xce\xb1y\x0a", None, None);
    assert_case("u75_re_u_match", 0, b"1\x0a", b"", &out);
}

#[test]
fn u76_re_u_class() {
    // C-verified: awk '{ print ($0 ~ /[\\u03B1-\\u03C9]/) }'   (C exit 0)
    // stdin: b'\xce\xb2\n'
    let dir = TempDir::new("u76_re_u_class");
    let out = run_awk_u8(dir.path(), &[b"{ print ($0 ~ /[\\u03B1-\\u03C9]/) }"], b"\xce\xb2\x0a", None, None);
    assert_case("u76_re_u_class", 0, b"1\x0a", b"", &out);
}

#[test]
fn u77_re_u_class_no() {
    // C-verified: awk '{ print ($0 ~ /[\\u03B1-\\u03C9]/) }'   (C exit 0)
    // stdin: b'z\n'
    let dir = TempDir::new("u77_re_u_class_no");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /[\\u03B1-\\u03C9]/) }"], b"z\x0a", None, None);
    assert_case("u77_re_u_class_no", 0, b"0\x0a", b"", &out);
}

#[test]
fn u78_re_utf_literal_class() {
    // C-verified: awk '{ print ($0 ~ /[α-ω]/) }'   (C exit 0)
    // stdin: b'\xcf\x87\n'
    let dir = TempDir::new("u78_re_utf_literal_class");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /[\xce\xb1-\xcf\x89]/) }"], b"\xcf\x87\x0a", None, None);
    assert_case("u78_re_utf_literal_class", 0, b"1\x0a", b"", &out);
}

#[test]
fn u79_re_u_neg() {
    // C-verified: awk '{ print ($0 ~ /[^\\u03B1]/) }'   (C exit 0)
    // stdin: b'\xce\xb4\n'
    let dir = TempDir::new("u79_re_u_neg");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /[^\\u03B1]/) }"], b"\xce\xb4\x0a", None, None);
    assert_case("u79_re_u_neg", 0, b"1\x0a", b"", &out);
}

#[test]
fn u80_re_u_emoji() {
    // C-verified: awk '{ print ($0 ~ /\\u1F600/) }'   (C exit 0)
    // stdin: b'a\xf0\x9f\x98\x80b\n'
    let dir = TempDir::new("u80_re_u_emoji");
    let out = run_awk_u8(dir.path(), &[b"{ print ($0 ~ /\\u1F600/) }"], b"a\xf0\x9f\x98\x80b\x0a", None, None);
    assert_case("u80_re_u_emoji", 0, b"1\x0a", b"", &out);
}

#[test]
fn u81_re_alt_lit() {
    // C-verified: awk '{ print ($0 ~ /に|だ/) }'   (C exit 0)
    // stdin: b'\xe3\x81\xa0\xe3\x81\xab\n'
    let dir = TempDir::new("u81_re_alt_lit");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /\xe3\x81\xab|\xe3\x81\xa0/) }"], b"\xe3\x81\xa0\xe3\x81\xab\x0a", None, None);
    assert_case("u81_re_alt_lit", 0, b"1\x0a", b"", &out);
}

#[test]
fn u82_re_alt_lit_no() {
    // C-verified: awk '{ print ($0 ~ /に|だ/) }'   (C exit 0)
    // stdin: b'a\n'
    let dir = TempDir::new("u82_re_alt_lit_no");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /\xe3\x81\xab|\xe3\x81\xa0/) }"], b"a\x0a", None, None);
    assert_case("u82_re_alt_lit_no", 0, b"0\x0a", b"", &out);
}

#[test]
fn u83_re_dollar_end_dot() {
    // C-verified: awk '{ print ($0 ~ /д$/) }'   (C exit 0)
    // stdin: b'\xd0\xb4b\n'
    let dir = TempDir::new("u83_re_dollar_end_dot");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /\xd0\xb4$/) }"], b"\xd0\xb4b\x0a", None, None);
    assert_case("u83_re_dollar_end_dot", 0, b"0\x0a", b"", &out);
}

#[test]
fn p01_s_plain_utf() {
    // C-verified: awk '{ printf "[%s]\\n", $0 }'   (C exit 0)
    // stdin: b'\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("p01_s_plain_utf");
    let out = run_awk(dir.path(), &[b"{ printf \"[%s]\\n\", $0 }"], b"\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("p01_s_plain_utf", 0, b"[\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81]\x0a", b"", &out);
}

#[test]
fn p02_5_2s() {
    // C-verified: awk '-F\t' '{ printf "[%5.2s][%-5.2s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'abcd\n'
    let dir = TempDir::new("p02_5_2s");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ printf \"[%5.2s][%-5.2s]\\n\", $1, $1 }"], b"abcd\x0a", None, None);
    assert_case("p02_5_2s", 0, b"[   ab][ab   ]\x0a", b"", &out);
}

#[test]
fn p03_5_2s_utf() {
    // C-verified: awk '-F\t' '{ printf "[%5.2s][%-5.2s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0\xe5\x9c\xa8abc\n'
    let dir = TempDir::new("p03_5_2s_utf");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%5.2s][%-5.2s]\\n\", $1, $1 }"], b"\xe7\x8e\xb0\xe5\x9c\xa8abc\x0a", None, None);
    assert_case("p03_5_2s_utf", 0, b"[   \xe7\x8e\xb0\xe5\x9c\xa8][\xe7\x8e\xb0\xe5\x9c\xa8   ]\x0a", b"", &out);
}

#[test]
fn p04_5_2s_utf2() {
    // C-verified: awk '-F\t' '{ printf "[%5.2s][%-5.2s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0\xcf\x89abc\n'
    let dir = TempDir::new("p04_5_2s_utf2");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%5.2s][%-5.2s]\\n\", $1, $1 }"], b"\xe7\x8e\xb0\xcf\x89abc\x0a", None, None);
    assert_case("p04_5_2s_utf2", 0, b"[   \xe7\x8e\xb0\xcf\x89][\xe7\x8e\xb0\xcf\x89   ]\x0a", b"", &out);
}

#[test]
fn p05_5_2s_utf3() {
    // C-verified: awk '-F\t' '{ printf "[%5.2s][%-5.2s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xcf\x89abc\n'
    let dir = TempDir::new("p05_5_2s_utf3");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%5.2s][%-5.2s]\\n\", $1, $1 }"], b"\xcf\x89abc\x0a", None, None);
    assert_case("p05_5_2s_utf3", 0, b"[   \xcf\x89a][\xcf\x89a   ]\x0a", b"", &out);
}

#[test]
fn p06_5_2s_greek() {
    // C-verified: awk '-F\t' '{ printf "[%5.2s][%-5.2s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("p06_5_2s_greek");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%5.2s][%-5.2s]\\n\", $1, $1 }"], b"\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("p06_5_2s_greek", 0, b"[   \xd0\xa1\xd0\xb5][\xd0\xa1\xd0\xb5   ]\x0a", b"", &out);
}

#[test]
fn p07_5_2s_emoji() {
    // C-verified: awk '-F\t' '{ printf "[%5.2s][%-5.2s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xf0\x9f\x98\x80\n'
    let dir = TempDir::new("p07_5_2s_emoji");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%5.2s][%-5.2s]\\n\", $1, $1 }"], b"\xf0\x9f\x98\x80\x0a", None, None);
    assert_case("p07_5_2s_emoji", 0, b"[    \xf0\x9f\x98\x80][\xf0\x9f\x98\x80    ]\x0a", b"", &out);
}

#[test]
fn p08_5s() {
    // C-verified: awk '-F\t' '{ printf "[%5s][%-5s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'abcd\n'
    let dir = TempDir::new("p08_5s");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ printf \"[%5s][%-5s]\\n\", $1, $1 }"], b"abcd\x0a", None, None);
    assert_case("p08_5s", 0, b"[ abcd][abcd ]\x0a", b"", &out);
}

#[test]
fn p09_5s_utf() {
    // C-verified: awk '-F\t' '{ printf "[%5s][%-5s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0\xe5\x9c\xa8ab\n'
    let dir = TempDir::new("p09_5s_utf");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%5s][%-5s]\\n\", $1, $1 }"], b"\xe7\x8e\xb0\xe5\x9c\xa8ab\x0a", None, None);
    assert_case("p09_5s_utf", 0, b"[ \xe7\x8e\xb0\xe5\x9c\xa8ab][\xe7\x8e\xb0\xe5\x9c\xa8ab ]\x0a", b"", &out);
}

#[test]
fn p10_5s_utf_2() {
    // C-verified: awk '-F\t' '{ printf "[%5s][%-5s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'a\xe7\x8e\xb0\xe5\x9c\xa8ab\n'
    let dir = TempDir::new("p10_5s_utf_2");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ printf \"[%5s][%-5s]\\n\", $1, $1 }"], b"a\xe7\x8e\xb0\xe5\x9c\xa8ab\x0a", None, None);
    assert_case("p10_5s_utf_2", 0, b"[a\xe7\x8e\xb0\xe5\x9c\xa8ab][a\xe7\x8e\xb0\xe5\x9c\xa8ab]\x0a", b"", &out);
}

#[test]
fn p11_5s_utf_3() {
    // C-verified: awk '-F\t' '{ printf "[%5s][%-5s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0\xcf\x89ab\n'
    let dir = TempDir::new("p11_5s_utf_3");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%5s][%-5s]\\n\", $1, $1 }"], b"\xe7\x8e\xb0\xcf\x89ab\x0a", None, None);
    assert_case("p11_5s_utf_3", 0, b"[ \xe7\x8e\xb0\xcf\x89ab][\xe7\x8e\xb0\xcf\x89ab ]\x0a", b"", &out);
}

#[test]
fn p12_5s_utf_4() {
    // C-verified: awk '-F\t' '{ printf "[%5s][%-5s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xcf\x89abc\n'
    let dir = TempDir::new("p12_5s_utf_4");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%5s][%-5s]\\n\", $1, $1 }"], b"\xcf\x89abc\x0a", None, None);
    assert_case("p12_5s_utf_4", 0, b"[ \xcf\x89abc][\xcf\x89abc ]\x0a", b"", &out);
}

#[test]
fn p13_5s_greek_full() {
    // C-verified: awk '-F\t' '{ printf "[%5s][%-5s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("p13_5s_greek_full");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ printf \"[%5s][%-5s]\\n\", $1, $1 }"], b"\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("p13_5s_greek_full", 0, b"[\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81][\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81]\x0a", b"", &out);
}

#[test]
fn p14_5s_emoji() {
    // C-verified: awk '-F\t' '{ printf "[%5s][%-5s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xf0\x9f\x98\x80\n'
    let dir = TempDir::new("p14_5s_emoji");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%5s][%-5s]\\n\", $1, $1 }"], b"\xf0\x9f\x98\x80\x0a", None, None);
    assert_case("p14_5s_emoji", 0, b"[    \xf0\x9f\x98\x80][\xf0\x9f\x98\x80    ]\x0a", b"", &out);
}

#[test]
fn p16_prec2() {
    // C-verified: awk '-F\t' '{ printf "[%.2s][%-.2s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'abcd\n'
    let dir = TempDir::new("p16_prec2");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ printf \"[%.2s][%-.2s]\\n\", $1, $1 }"], b"abcd\x0a", None, None);
    assert_case("p16_prec2", 0, b"[ab][ab]\x0a", b"", &out);
}

#[test]
fn p17_prec2_utf() {
    // C-verified: awk '-F\t' '{ printf "[%.2s][%-.2s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0\xe5\x9c\xa8abc\n'
    let dir = TempDir::new("p17_prec2_utf");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%.2s][%-.2s]\\n\", $1, $1 }"], b"\xe7\x8e\xb0\xe5\x9c\xa8abc\x0a", None, None);
    assert_case("p17_prec2_utf", 0, b"[\xe7\x8e\xb0\xe5\x9c\xa8][\xe7\x8e\xb0\xe5\x9c\xa8]\x0a", b"", &out);
}

#[test]
fn p18_prec2_utf2() {
    // C-verified: awk '-F\t' '{ printf "[%.2s][%-.2s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0\xcf\x89abc\n'
    let dir = TempDir::new("p18_prec2_utf2");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%.2s][%-.2s]\\n\", $1, $1 }"], b"\xe7\x8e\xb0\xcf\x89abc\x0a", None, None);
    assert_case("p18_prec2_utf2", 0, b"[\xe7\x8e\xb0\xcf\x89][\xe7\x8e\xb0\xcf\x89]\x0a", b"", &out);
}

#[test]
fn p19_prec2_emoji() {
    // C-verified: awk '-F\t' '{ printf "[%.2s][%-.2s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xf0\x9f\x98\x80\n'
    let dir = TempDir::new("p19_prec2_emoji");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%.2s][%-.2s]\\n\", $1, $1 }"], b"\xf0\x9f\x98\x80\x0a", None, None);
    assert_case("p19_prec2_emoji", 0, b"[\xf0\x9f\x98\x80][\xf0\x9f\x98\x80]\x0a", b"", &out);
}

#[test]
fn p20_8s_utf() {
    // C-verified: awk '-F\t' '{ printf "[%8s]\\n", $1 }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("p20_8s_utf");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%8s]\\n\", $1 }"], b"\xce\xb1\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("p20_8s_utf", 0, b"[     \xce\xb1\xce\xb2\xce\xb3]\x0a", b"", &out);
}

#[test]
fn p21_8_1s_utf() {
    // C-verified: awk '-F\t' '{ printf "[%8.1s]\\n", $1 }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("p21_8_1s_utf");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%8.1s]\\n\", $1 }"], b"\xce\xb1\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("p21_8_1s_utf", 0, b"[       \xce\xb1]\x0a", b"", &out);
}

#[test]
fn p22_6s_mix() {
    // C-verified: awk '-F\t' '{ printf "[%6s]\\n", $1 }'   (C exit 0)
    // stdin: b'a\xce\xb2\n'
    let dir = TempDir::new("p22_6s_mix");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%6s]\\n\", $1 }"], b"a\xce\xb2\x0a", None, None);
    assert_case("p22_6s_mix", 0, b"[    a\xce\xb2]\x0a", b"", &out);
}

#[test]
fn p23_c_num_alpha() {
    // C-verified: awk 'BEGIN { printf "%c\\n", 945 }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p23_c_num_alpha");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { printf \"%c\\n\", 945 }"], b"", None, None);
    assert_case("p23_c_num_alpha", 0, b"\xce\xb1\x0a", b"", &out);
}

#[test]
fn p24_c_num_65() {
    // C-verified: awk 'BEGIN { printf "%c\\n", 65 }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p24_c_num_65");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%c\\n\", 65 }"], b"", None, None);
    assert_case("p24_c_num_65", 0, b"A\x0a", b"", &out);
}

#[test]
fn p25_c_num_200() {
    // C-verified: awk 'BEGIN { printf "%c\\n", 200 }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p25_c_num_200");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { printf \"%c\\n\", 200 }"], b"", None, None);
    assert_case("p25_c_num_200", 0, b"\xc3\x88\x0a", b"", &out);
}

#[test]
fn p26_c_num_128() {
    // C-verified: awk 'BEGIN { printf "%c\\n", 128 }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p26_c_num_128");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { printf \"%c\\n\", 128 }"], b"", None, None);
    assert_case("p26_c_num_128", 0, b"\xc2\x80\x0a", b"", &out);
}

#[test]
fn p27_c_num_0x3bb() {
    // C-verified: awk 'BEGIN { printf "%c\\n", 0x3BB }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p27_c_num_0x3bb");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%c\\n\", 0x3BB }"], b"", None, None);
    assert_case("p27_c_num_0x3bb", 0, b"0\x0a", b"", &out);
}

#[test]
fn p28_c_num_surrogate() {
    // C-verified: awk 'BEGIN { printf "%c\\n", 0xD800 }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p28_c_num_surrogate");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%c\\n\", 0xD800 }"], b"", None, None);
    assert_case("p28_c_num_surrogate", 0, b"0\x0a", b"", &out);
}

#[test]
fn p29_c_num_max() {
    // C-verified: awk 'BEGIN { printf "%c\\n", 0x10FFFF }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p29_c_num_max");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%c\\n\", 0x10FFFF }"], b"", None, None);
    assert_case("p29_c_num_max", 0, b"0\x0a", b"", &out);
}

#[test]
fn p30_c_num_too_big() {
    // C-verified: awk 'BEGIN { printf "%c\\n", 0x110000 }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p30_c_num_too_big");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%c\\n\", 0x110000 }"], b"", None, None);
    assert_case("p30_c_num_too_big", 0, b"0\x0a", b"", &out);
}

#[test]
fn p31_c_num_neg() {
    // C-verified: awk 'BEGIN { printf "%c\\n", -1 }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p31_c_num_neg");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%c\\n\", -1 }"], b"", None, None);
    assert_case("p31_c_num_neg", 0, b"\xff\x0a", b"", &out);
}

#[test]
fn p33_c_num_255() {
    // C-verified: awk 'BEGIN { printf "%c\\n", 255 }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p33_c_num_255");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { printf \"%c\\n\", 255 }"], b"", None, None);
    assert_case("p33_c_num_255", 0, b"\xc3\xbf\x0a", b"", &out);
}

#[test]
fn p36_c_str() {
    // C-verified: awk 'BEGIN { printf "%c\\n", "abc" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p36_c_str");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%c\\n\", \"abc\" }"], b"", None, None);
    assert_case("p36_c_str", 0, b"a\x0a", b"", &out);
}

#[test]
fn p37_c_str_utf() {
    // C-verified: awk 'BEGIN { printf "%c\\n", "αβ" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p37_c_str_utf");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { printf \"%c\\n\", \"\xce\xb1\xce\xb2\" }"], b"", None, None);
    assert_case("p37_c_str_utf", 0, b"\xce\xb1\x0a", b"", &out);
}

#[test]
fn p38_c_str_utf_first() {
    // C-verified: awk 'BEGIN { printf "%c\\n", "βx" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p38_c_str_utf_first");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { printf \"%c\\n\", \"\xce\xb2x\" }"], b"", None, None);
    assert_case("p38_c_str_utf_first", 0, b"\xce\xb2\x0a", b"", &out);
}

#[test]
fn p39_c_str_emoji() {
    // C-verified: awk 'BEGIN { printf "%c\\n", "😀x" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p39_c_str_emoji");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { printf \"%c\\n\", \"\xf0\x9f\x98\x80x\" }"], b"", None, None);
    assert_case("p39_c_str_emoji", 0, b"\xf0\x9f\x98\x80\x0a", b"", &out);
}

#[test]
fn p40_c_str_empty() {
    // C-verified: awk 'BEGIN { printf "%c\\n", "" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("p40_c_str_empty");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%c\\n\", \"\" }"], b"", None, None);
    assert_case("p40_c_str_empty", 0, b"\x0a", b"", &out);
}

#[test]
fn p41_c_utf_print_two() {
    // C-verified: awk '-F\t' '{ printf "%c %c\\n", $1, substr($1,2,1) }'   (C exit 0)
    // stdin: b'\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\n'
    let dir = TempDir::new("p41_c_utf_print_two");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"%c %c\\n\", $1, substr($1,2,1) }"], b"\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\x0a", None, None);
    assert_case("p41_c_utf_print_two", 0, b"\xe3\x81\x99 \xe3\x81\xb9\x0a", b"", &out);
}

#[test]
fn p42_c_utf_two_emoji() {
    // C-verified: awk '-F\t' '{ printf "%c %c\\n", $1, substr($1,2,1) }'   (C exit 0)
    // stdin: b'\xf0\x9f\x98\x80\xf0\x9f\x96\x95\n'
    let dir = TempDir::new("p42_c_utf_two_emoji");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"%c %c\\n\", $1, substr($1,2,1) }"], b"\xf0\x9f\x98\x80\xf0\x9f\x96\x95\x0a", None, None);
    assert_case("p42_c_utf_two_emoji", 0, b"\xf0\x9f\x98\x80 \xf0\x9f\x96\x95\x0a", b"", &out);
}

#[test]
fn p43_c_utf_two_greek() {
    // C-verified: awk '-F\t' '{ printf "%c %c\\n", $1, substr($1,2,1) }'   (C exit 0)
    // stdin: b'\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("p43_c_utf_two_greek");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"%c %c\\n\", $1, substr($1,2,1) }"], b"\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("p43_c_utf_two_greek", 0, b"\xd0\xa1 \xd0\xb5\x0a", b"", &out);
}

#[test]
fn x14_utf_no_csv_fsempty() {
    // C-verified: awk '-v' 'FS=' '{ print NF, $1, $2 }'   (C exit 0)
    // stdin: b'\xce\xb1,\xce\xb2\n'
    let dir = TempDir::new("x14_utf_no_csv_fsempty");
    let out = run_awk_u8(dir.path(), &[b"-v", b"FS=", b"{ print NF, $1, $2 }"], b"\xce\xb1,\xce\xb2\x0a", None, None);
    assert_case("x14_utf_no_csv_fsempty", 0, b"3 \xce\xb1 ,\x0a", b"", &out);
}

#[test]
fn x15_invalid_byte_width() {
    // C-verified: awk '{ printf "[%5.1s]\\n", $0 }'   (C exit 0)
    // stdin: b'a\xffb\n'
    let dir = TempDir::new("x15_invalid_byte_width");
    let out = run_awk(dir.path(), &[b"{ printf \"[%5.1s]\\n\", $0 }"], b"a\xffb\x0a", None, None);
    assert_case("x15_invalid_byte_width", 0, b"[    a]\x0a", b"", &out);
}

#[test]
fn x16_invalid_byte_plain_s() {
    // C-verified: awk '{ printf "[%s]\\n", $0 }'   (C exit 0)
    // stdin: b'a\xffb\n'
    let dir = TempDir::new("x16_invalid_byte_plain_s");
    let out = run_awk(dir.path(), &[b"{ printf \"[%s]\\n\", $0 }"], b"a\xffb\x0a", None, None);
    assert_case("x16_invalid_byte_plain_s", 0, b"[a\xffb]\x0a", b"", &out);
}

#[test]
fn x17_invalid_byte_len() {
    // C-verified: awk '{ print length($0), index($0, "b") }'   (C exit 0)
    // stdin: b'a\xffb\n'
    let dir = TempDir::new("x17_invalid_byte_len");
    let out = run_awk(dir.path(), &[b"{ print length($0), index($0, \"b\") }"], b"a\xffb\x0a", None, None);
    assert_case("x17_invalid_byte_len", 0, b"3 3\x0a", b"", &out);
}

#[test]
fn x18_invalid_byte_match() {
    // C-verified: awk '{ print match($0, /b/), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'a\xffb\n'
    let dir = TempDir::new("x18_invalid_byte_match");
    let out = run_awk(dir.path(), &[b"{ print match($0, /b/), RSTART, RLENGTH }"], b"a\xffb\x0a", None, None);
    assert_case("x18_invalid_byte_match", 0, b"3 3 1\x0a", b"", &out);
}

#[test]
fn x19_invalid_byte_substr() {
    // C-verified: awk '{ print "[" substr($0, 2, 1) "]" }'   (C exit 0)
    // stdin: b'a\xffb\n'
    let dir = TempDir::new("x19_invalid_byte_substr");
    let out = run_awk(dir.path(), &[b"{ print \"[\" substr($0, 2, 1) \"]\" }"], b"a\xffb\x0a", None, None);
    assert_case("x19_invalid_byte_substr", 0, b"[\xff]\x0a", b"", &out);
}

#[test]
fn x20_invalid_lead_good_cont() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'\xc3\x83\xc2\xa9x\n'
    let dir = TempDir::new("x20_invalid_lead_good_cont");
    let out = run_awk_u8(dir.path(), &[b"{ print length($0) }"], b"\xc3\x83\xc2\xa9x\x0a", None, None);
    assert_case("x20_invalid_lead_good_cont", 0, b"3\x0a", b"", &out);
}

#[test]
fn x21_utf_tail_matches() {
    // C-verified: awk '{ print ($0 ~ /é$/) }'   (C exit 0)
    // stdin: b'x\xc3\x83\xc2\xa9\n'
    let dir = TempDir::new("x21_utf_tail_matches");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /\xc3\xa9$/) }"], b"x\xc3\x83\xc2\xa9\x0a", None, None);
    assert_case("x21_utf_tail_matches", 0, b"0\x0a", b"", &out);
}

#[test]
fn x22_ascii_high_bytes_regex() {
    // C-verified: awk '{ print ($0 ~ /[\x80-ÿ]/) }'   (C exit 0)
    // stdin: b'\x81\n'
    let dir = TempDir::new("x22_ascii_high_bytes_regex");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /[\xc2\x80-\xc3\xbf]/) }"], b"\x81\x0a", None, None);
    assert_case("x22_ascii_high_bytes_regex", 0, b"1\x0a", b"", &out);
}

#[test]
fn x23_substr_mixed_ascii() {
    // C-verified: awk '-F\t' '{ print substr($1, 3, 2) }'   (C exit 0)
    // stdin: b'a\xce\xb1\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("x23_substr_mixed_ascii");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print substr($1, 3, 2) }"], b"a\xce\xb1\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("x23_substr_mixed_ascii", 0, b"\xce\xb2\xce\xb3\x0a", b"", &out);
}

#[test]
fn x24_strlen_after_concat() {
    // C-verified: awk 'BEGIN { x = "α" "β"; print length(x), x }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("x24_strlen_after_concat");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { x = \"\xce\xb1\" \"\xce\xb2\"; print length(x), x }"], b"", None, None);
    assert_case("x24_strlen_after_concat", 0, b"2 \xce\xb1\xce\xb2\x0a", b"", &out);
}

#[test]
fn x25_len_after_sub() {
    // C-verified: awk '{ sub(/β/, "zz"); print length($0), $0 }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("x25_len_after_sub");
    let out = run_awk_u8(dir.path(), &[b"{ sub(/\xce\xb2/, \"zz\"); print length($0), $0 }"], b"\xce\xb1\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("x25_len_after_sub", 0, b"4 \xce\xb1zz\xce\xb3\x0a", b"", &out);
}

#[test]
fn x26_getline_utf() {
    // C-verified: awk '-v' 'FS=' 'BEGIN{ while ((getline x < "u.txt") > 0) print length(x) }'   (C exit 0)
    // stdin: b''
    // file u.txt: b'\xce\xb1\xce\xb2\n\xce\xb3\xce\xb4\n'
    let dir = TempDir::new("x26_getline_utf");
    write_files(dir.path(), &[
        ("u.txt", b"\xce\xb1\xce\xb2\x0a\xce\xb3\xce\xb4\x0a"),
    ]);
    let out = run_awk_u8(dir.path(), &[b"-v", b"FS=", b"BEGIN{ while ((getline x < \"u.txt\") > 0) print length(x) }"], b"", None, None);
    assert_case("x26_getline_utf", 0, b"2\x0a2\x0a", b"", &out);
}

#[test]
fn x33_match_straddle() {
    // C-verified: awk '-F\t' '{ print match($1, $2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'a\xce\xb2\xce\xb3\t\xce\xb2\n'
    let dir = TempDir::new("x33_match_straddle");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print match($1, $2), RSTART, RLENGTH }"], b"a\xce\xb2\xce\xb3\x09\xce\xb2\x0a", None, None);
    assert_case("x33_match_straddle", 0, b"2 2 1\x0a", b"", &out);
}

#[test]
fn x34_sub_whole_utf_word() {
    // C-verified: awk '-F\t' '{ s=$1; n=sub($2, $3, s); print n, s }'   (C exit 0)
    // stdin: b'\xce\xa4\xcf\x89\xcf\x81\xce\xb1\t\xce\xa4\xcf\x89\xcf\x81\xce\xb1\t\xce\xa9\n'
    let dir = TempDir::new("x34_sub_whole_utf_word");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ s=$1; n=sub($2, $3, s); print n, s }"], b"\xce\xa4\xcf\x89\xcf\x81\xce\xb1\x09\xce\xa4\xcf\x89\xcf\x81\xce\xb1\x09\xce\xa9\x0a", None, None);
    assert_case("x34_sub_whole_utf_word", 0, b"1 \xce\xa9\x0a", b"", &out);
}

#[test]
fn x35_gsub_utf_big() {
    // C-verified: awk '-F\t' '{ s=$1; n=gsub($2, $3, s); print n, s }'   (C exit 0)
    // stdin: b'\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\t.\tx\n'
    let dir = TempDir::new("x35_gsub_utf_big");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ s=$1; n=gsub($2, $3, s); print n, s }"], b"\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x09.\x09x\x0a", None, None);
    assert_case("x35_gsub_utf_big", 0, b"6 xxxxxx\x0a", b"", &out);
}

#[test]
fn x36_len_after_getline() {
    // C-verified: awk '{ while ((getline x < "f.txt") > 0) { print length(x), index(x, "γ") } exit }'   (C exit 0)
    // stdin: b''
    // file f.txt: b'\xce\xb1\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("x36_len_after_getline");
    write_files(dir.path(), &[
        ("f.txt", b"\xce\xb1\xce\xb2\xce\xb3\x0a"),
    ]);
    let out = run_awk(dir.path(), &[b"{ while ((getline x < \"f.txt\") > 0) { print length(x), index(x, \"\xce\xb3\") } exit }"], b"", None, None);
    assert_case("x36_len_after_getline", 0, b"", b"", &out);
}

#[test]
fn x39_printf_c_utf8_via_field() {
    // C-verified: awk '{ printf "%c\\n", $1 }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\n'
    let dir = TempDir::new("x39_printf_c_utf8_via_field");
    let out = run_awk_u8(dir.path(), &[b"{ printf \"%c\\n\", $1 }"], b"\xce\xb1\xce\xb2\x0a", None, None);
    assert_case("x39_printf_c_utf8_via_field", 0, b"\xce\xb1\x0a", b"", &out);
}

#[test]
fn x40_printf_8s_neg_prec() {
    // C-verified: awk '-F\t' '{ printf "[%8.0s][%8s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\n'
    let dir = TempDir::new("x40_printf_8s_neg_prec");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%8.0s][%8s]\\n\", $1, $1 }"], b"\xce\xb1\xce\xb2\x0a", None, None);
    assert_case("x40_printf_8s_neg_prec", 0, b"[        ][      \xce\xb1\xce\xb2]\x0a", b"", &out);
}

#[test]
fn x41_printf_10_3s_emoji() {
    // C-verified: awk '-F\t' '{ printf "[%10.3s]\\n", $1 }'   (C exit 0)
    // stdin: b'\xf0\x9f\x98\x80\xf0\x9f\x96\x95x\n'
    let dir = TempDir::new("x41_printf_10_3s_emoji");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%10.3s]\\n\", $1 }"], b"\xf0\x9f\x98\x80\xf0\x9f\x96\x95x\x0a", None, None);
    assert_case("x41_printf_10_3s_emoji", 0, b"[       \xf0\x9f\x98\x80\xf0\x9f\x96\x95x]\x0a", b"", &out);
}

#[test]
fn x42_printf_3s_empty() {
    // C-verified: awk '-F\t' '{ printf "[%3s][%.3s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("x42_printf_3s_empty");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ printf \"[%3s][%.3s]\\n\", $1, $1 }"], b"\x0a", None, None);
    assert_case("x42_printf_3s_empty", 0, b"[   ][]\x0a", b"", &out);
}

#[test]
fn x43_printf_c_width() {
    // C-verified: awk 'BEGIN { printf "%5c\\n", 945 }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("x43_printf_c_width");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { printf \"%5c\\n\", 945 }"], b"", None, None);
    assert_case("x43_printf_c_width", 0, b"    \xce\xb1\x0a", b"", &out);
}

#[test]
fn x44_printf_c_str_two() {
    // C-verified: awk '-F\t' '{ printf "%c %c %c\\n", $1, substr($1,2,1), substr($1,3,1) }'   (C exit 0)
    // stdin: b'\xe7\x8e\xb0\xe5\x9c\xa8abc\n'
    let dir = TempDir::new("x44_printf_c_str_two");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"%c %c %c\\n\", $1, substr($1,2,1), substr($1,3,1) }"], b"\xe7\x8e\xb0\xe5\x9c\xa8abc\x0a", None, None);
    assert_case("x44_printf_c_str_two", 0, b"\xe7\x8e\xb0 \xe5\x9c\xa8 a\x0a", b"", &out);
}

#[test]
fn x45_utf8_regex_case() {
    // C-verified: awk '{ print ($0 ~ /[α-ω]/) }'   (C exit 0)
    // stdin: b'\xce\xb1\n'
    let dir = TempDir::new("x45_utf8_regex_case");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /[\xce\xb1-\xcf\x89]/) }"], b"\xce\xb1\x0a", None, None);
    assert_case("x45_utf8_regex_case", 0, b"1\x0a", b"", &out);
}

#[test]
fn x46_utf8_regex_star_utf8() {
    // C-verified: awk '{ print ($0 ~ /(βγ)*/) }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("x46_utf8_regex_star_utf8");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /(\xce\xb2\xce\xb3)*/) }"], b"\xce\xb1\xce\xb2\xce\xb3\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("x46_utf8_regex_star_utf8", 0, b"1\x0a", b"", &out);
}

#[test]
fn x47_index_after_substr() {
    // C-verified: awk '-F\t' '{ print index($1, $2) }'   (C exit 0)
    // stdin: b'a\xf0\x9f\x98\x80b\t\xf0\x9f\x98\x80\n'
    let dir = TempDir::new("x47_index_after_substr");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ print index($1, $2) }"], b"a\xf0\x9f\x98\x80b\x09\xf0\x9f\x98\x80\x0a", None, None);
    assert_case("x47_index_after_substr", 0, b"2\x0a", b"", &out);
}

#[test]
fn x48_substr_len_mismatch_bytes() {
    // C-verified: awk '{ print length(substr($0,1,2)) }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("x48_substr_len_mismatch_bytes");
    let out = run_awk(dir.path(), &[b"{ print length(substr($0,1,2)) }"], b"\xce\xb1\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("x48_substr_len_mismatch_bytes", 0, b"2\x0a", b"", &out);
}

#[test]
fn y01_overlong_len() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'x\xc0\xafy\n'
    let dir = TempDir::new("y01_overlong_len");
    let out = run_awk_u8(dir.path(), &[b"{ print length($0) }"], b"x\xc0\xafy\x0a", None, None);
    assert_case("y01_overlong_len", 0, b"3\x0a", b"", &out);
}

#[test]
fn y02_truncated_lead() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'x\xc3\ny'
    let dir = TempDir::new("y02_truncated_lead");
    let out = run_awk(dir.path(), &[b"{ print length($0) }"], b"x\xc3\x0ay", None, None);
    assert_case("y02_truncated_lead", 0, b"2\x0a1\x0a", b"", &out);
}

#[test]
fn y03_truncated_2of3() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'\xe2\x82\n'
    let dir = TempDir::new("y03_truncated_2of3");
    let out = run_awk(dir.path(), &[b"{ print length($0) }"], b"\xe2\x82\x0a", None, None);
    assert_case("y03_truncated_2of3", 0, b"2\x0a", b"", &out);
}

#[test]
fn y04_dot_on_truncated() {
    // C-verified: awk '{ print match($0, /./), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'\xe2\x82\n'
    let dir = TempDir::new("y04_dot_on_truncated");
    let out = run_awk(dir.path(), &[b"{ print match($0, /./), RSTART, RLENGTH }"], b"\xe2\x82\x0a", None, None);
    assert_case("y04_dot_on_truncated", 0, b"1 1 1\x0a", b"", &out);
}

#[test]
fn y05_dotstar_tail() {
    // C-verified: awk '{ print match($0, /.+$/) }'   (C exit 0)
    // stdin: b'\xe2\x82x\n'
    let dir = TempDir::new("y05_dotstar_tail");
    let out = run_awk(dir.path(), &[b"{ print match($0, /.+$/) }"], b"\xe2\x82x\x0a", None, None);
    assert_case("y05_dotstar_tail", 0, b"1\x0a", b"", &out);
}

#[test]
fn y06_index_overlong() {
    // C-verified: awk '-F\t' '{ print index($1,$2) }'   (C exit 0)
    // stdin: b'x\xc0\xafy\t/\n'
    let dir = TempDir::new("y06_index_overlong");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ print index($1,$2) }"], b"x\xc0\xafy\x09/\x0a", None, None);
    assert_case("y06_index_overlong", 0, b"0\x0a", b"", &out);
}

#[test]
fn y07_substr_overlong() {
    // C-verified: awk '{ print "[" substr($0,2,1) "]" }'   (C exit 0)
    // stdin: b'x\xc0\xafy\n'
    let dir = TempDir::new("y07_substr_overlong");
    let out = run_awk_u8(dir.path(), &[b"{ print \"[\" substr($0,2,1) \"]\" }"], b"x\xc0\xafy\x0a", None, None);
    assert_case("y07_substr_overlong", 0, b"[\xc0\xaf]\x0a", b"", &out);
}

#[test]
fn y08_len_surrogate_enc() {
    // C-verified: awk '{ print length($0) }'   (C exit 0)
    // stdin: b'\xed\xa0\x80\n'
    let dir = TempDir::new("y08_len_surrogate_enc");
    let out = run_awk_u8(dir.path(), &[b"{ print length($0) }"], b"\xed\xa0\x80\x0a", None, None);
    assert_case("y08_len_surrogate_enc", 0, b"1\x0a", b"", &out);
}

#[test]
fn y09_regex_utf8_after_invalid() {
    // C-verified: awk '{ print ($0 ~ /β/) }'   (C exit 0)
    // stdin: b'\xff\xce\xb2\n'
    let dir = TempDir::new("y09_regex_utf8_after_invalid");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /\xce\xb2/) }"], b"\xff\xce\xb2\x0a", None, None);
    assert_case("y09_regex_utf8_after_invalid", 0, b"1\x0a", b"", &out);
}

#[test]
fn y10_str_escape_u_brace() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u{3B1}" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y10_str_escape_u_brace");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u{3B1}\" }"], b"", None, None);
    assert_case("y10_str_escape_u_brace", 0, b"[]\x0a", b"", &out);
}

#[test]
fn y11_str_escape_u_8digits_full() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u12345678" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y11_str_escape_u_8digits_full");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u12345678\" }"], b"", None, None);
    assert_case("y11_str_escape_u_8digits_full", 0, b"[\xe0\x82\x808]\x0a", b"", &out);
}

#[test]
fn y12_str_escape_u_2hex() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u3B" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y12_str_escape_u_2hex");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u3B\" }"], b"", None, None);
    assert_case("y12_str_escape_u_2hex", 0, b"[;]\x0a", b"", &out);
}

#[test]
fn y13_str_escape_u_then_escape() {
    // C-verified: awk 'BEGIN { printf "[%s]\\n", "\\u3B1\\n" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y13_str_escape_u_then_escape");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"[%s]\\n\", \"\\u3B1\\n\" }"], b"", None, None);
    assert_case("y13_str_escape_u_then_escape", 0, b"[\xce\xb1\x0a]\x0a", b"", &out);
}

#[test]
fn y14_c_of_invalid_byte_str() {
    // C-verified: awk 'BEGIN { printf "%c\\n", "\\xffx" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y14_c_of_invalid_byte_str");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%c\\n\", \"\\xffx\" }"], b"", None, None);
    assert_case("y14_c_of_invalid_byte_str", 0, b"\xff\x0a", b"", &out);
}

#[test]
fn y15_utf8_ws_split_record() {
    // C-verified: awk '{ print NF }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2 \xce\xb3\xce\xb4\n'
    let dir = TempDir::new("y15_utf8_ws_split_record");
    let out = run_awk(dir.path(), &[b"{ print NF }"], b"\xce\xb1\xce\xb2 \xce\xb3\xce\xb4\x0a", None, None);
    assert_case("y15_utf8_ws_split_record", 0, b"2\x0a", b"", &out);
}

#[test]
fn y16_utf8_getline_bare() {
    // C-verified: awk '-v' 'FS=' 'BEGIN{ getline x; print length(x) }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\xce\xb4\n'
    let dir = TempDir::new("y16_utf8_getline_bare");
    let out = run_awk_u8(dir.path(), &[b"-v", b"FS=", b"BEGIN{ getline x; print length(x) }"], b"\xce\xb1\xce\xb2\xce\xb3\xce\xb4\x0a", None, None);
    assert_case("y16_utf8_getline_bare", 0, b"4\x0a", b"", &out);
}

#[test]
fn y20_c_of_neg_big() {
    // C-verified: awk 'BEGIN { printf "%c", -1000; print "" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y20_c_of_neg_big");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \"%c\", -1000; print \"\" }"], b"", None, None);
    assert_case("y20_c_of_neg_big", 0, b"\x18\x0a", b"", &out);
}

#[test]
fn y21_sprintf_u() {
    // C-verified: awk 'BEGIN { x = sprintf("%c", 945); print length(x), x }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y21_sprintf_u");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { x = sprintf(\"%c\", 945); print length(x), x }"], b"", None, None);
    assert_case("y21_sprintf_u", 0, b"1 \xce\xb1\x0a", b"", &out);
}

#[test]
fn y22_str_high_byte_print() {
    // C-verified: awk '{ print length($0) " " $0 }'   (C exit 0)
    // stdin: b'\x7f\xc2\x80\xc3\x82\xc2\x80\n'
    let dir = TempDir::new("y22_str_high_byte_print");
    let out = run_awk_u8(dir.path(), &[b"{ print length($0) \" \" $0 }"], b"\x7f\xc2\x80\xc3\x82\xc2\x80\x0a", None, None);
    assert_case("y22_str_high_byte_print", 0, b"4 \x7f\xc2\x80\xc3\x82\xc2\x80\x0a", b"", &out);
}

#[test]
fn y24_printf_prec_overflow() {
    // C-verified: awk '-F\t' '{ printf "[%.2s][%3.1s]\\n", $1, $1 }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("y24_printf_prec_overflow");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ printf \"[%.2s][%3.1s]\\n\", $1, $1 }"], b"\xce\xb1\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("y24_printf_prec_overflow", 0, b"[\xce\xb1\xce\xb2][  \xce\xb1]\x0a", b"", &out);
}

#[test]
fn y25_match_class_utf8_range_rev() {
    // C-verified: awk '-F\t' '{ print match($1,$2), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\t[\xe3\x81\x81-\xe3\x81\x88]\n'
    let dir = TempDir::new("y25_match_class_utf8_range_rev");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print match($1,$2), RSTART, RLENGTH }"], b"\xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab\x09[\xe3\x81\x81-\xe3\x81\x88]\x0a", None, None);
    assert_case("y25_match_class_utf8_range_rev", 0, b"0 0 -1\x0a", b"", &out);
}

#[test]
fn y35_u8_in_regex_quantified_class() {
    // C-verified: awk '{ print ($0 ~ /[Α-Ω]{2}/) }'   (C exit 0)
    // stdin: b'a\xce\x92\xce\x93b\n'
    let dir = TempDir::new("y35_u8_in_regex_quantified_class");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /[\xce\x91-\xce\xa9]{2}/) }"], b"a\xce\x92\xce\x93b\x0a", None, None);
    assert_case("y35_u8_in_regex_quantified_class", 0, b"1\x0a", b"", &out);
}

#[test]
fn y36_substr_3_9() {
    // C-verified: awk '-F\t' '{ print substr($1, 3, 9) }'   (C exit 0)
    // stdin: b'x\xd0\xbfy\xd1\x80\xd0\xb8\xd0\xb9\xd1\x82\xd0\xb8z\n'
    let dir = TempDir::new("y36_substr_3_9");
    let out = run_awk_u8(dir.path(), &[b"-F\x09", b"{ print substr($1, 3, 9) }"], b"x\xd0\xbfy\xd1\x80\xd0\xb8\xd0\xb9\xd1\x82\xd0\xb8z\x0a", None, None);
    assert_case("y36_substr_3_9", 0, b"y\xd1\x80\xd0\xb8\xd0\xb9\xd1\x82\xd0\xb8z\x0a", b"", &out);
}

#[test]
fn y38_utf8_len_after_format() {
    // C-verified: awk 'BEGIN { x = sprintf("%5.1s", "αβ"); print "[" x "]" length(x) }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y38_utf8_len_after_format");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { x = sprintf(\"%5.1s\", \"\xce\xb1\xce\xb2\"); print \"[\" x \"]\" length(x) }"], b"", None, None);
    assert_case("y38_utf8_len_after_format", 0, b"[    \xce\xb1]5\x0a", b"", &out);
}

#[test]
fn y39_getline_pipe_utf8() {
    // C-verified: awk 'BEGIN { "printf \'αβ\'" | getline x; print length(x) }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y39_getline_pipe_utf8");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { \"printf '\xce\xb1\xce\xb2'\" | getline x; print length(x) }"], b"", None, None);
    assert_case("y39_getline_pipe_utf8", 0, b"2\x0a", b"", &out);
}

#[test]
fn z01_fs_multibyte_char() {
    // C-verified: awk '-v' 'FS=β' '{ print NF ":" $1 ":" $2 }'   (C exit 0)
    // stdin: b'a\xce\xb2b\n'
    let dir = TempDir::new("z01_fs_multibyte_char");
    let out = run_awk(dir.path(), &[b"-v", b"FS=\xce\xb2", b"{ print NF \":\" $1 \":\" $2 }"], b"a\xce\xb2b\x0a", None, None);
    assert_case("z01_fs_multibyte_char", 0, b"2:a:b\x0a", b"", &out);
}

#[test]
fn z02_fs_multibyte_2() {
    // C-verified: awk '-v' 'FS=βγ' '{ print NF ":" $1 ":" $2 }'   (C exit 0)
    // stdin: b'a\xce\xb2\xce\xb3b\n'
    let dir = TempDir::new("z02_fs_multibyte_2");
    let out = run_awk(dir.path(), &[b"-v", b"FS=\xce\xb2\xce\xb3", b"{ print NF \":\" $1 \":\" $2 }"], b"a\xce\xb2\xce\xb3b\x0a", None, None);
    assert_case("z02_fs_multibyte_2", 0, b"2:a:b\x0a", b"", &out);
}

#[test]
fn z03_rs_multibyte_regex() {
    // C-verified at commit 89d12d31 ("Additional fix in lib.c.") with the
    // C reference binary /tmp/chorus/awkbuild-89d12d3/a.out (built
    // 2026-09-05 from the C view worktree checked out at exactly
    // 89d12d3, LC_ALL=C):
    //   printf 'a\xce\xb2b\xce\xb2c\n' | a.out -v 'RS=β' '{ print NR ":[" $0 "]" }'
    // (exit 0) → 1:[a]\n2:[b]\n3:[c\n]\n — the c625b97 fix moved the
    // origin drift `if (r.len > 1) i += r.len - 1` out of the inner scan
    // (its c78a04e site, old b.c:860-861, absorbed the separator's lead
    // byte CE into each record: 1:[a\xce] 2:[b\xce] at the PARENT commit,
    // deliberately superseded) to once per outer iteration right after
    // `s = 2;` (b.c:873-875), so records 1 and 2 are the clean "a"/"b".
    // Record 3 is the EOF-without-separator remainder "c\n": at c625b97
    // it carried a STALE-WINDOW residue \xb2 (the low byte of the last
    // separator window re-read at EOF), which commit 89d12d3's
    // `memset(buf, 0, bufsize)` (lib.c:239) eliminated — the record is
    // now the clean "c\n" (verified against the C binary at this commit).
    // stdin: b'a\xce\xb2b\xce\xb2c\n'
    let dir = TempDir::new("z03_rs_multibyte_regex");
    let out = run_awk(dir.path(), &[b"-v", b"RS=\xce\xb2", b"{ print NR \":[\" $0 \"]\" }"], b"a\xce\xb2b\xce\xb2c\x0a", None, None);
    assert_case("z03_rs_multibyte_regex", 0, b"1:[a]\x0a2:[b]\x0a3:[c\x0a]\x0a", b"", &out);
}

#[test]
fn z04_rs_multibyte_utf() {
    // C-verified at commit 89d12d31 with the C reference binary
    // /tmp/chorus/awkbuild-89d12d3/a.out (built 2026-09-05 from the C
    // view worktree checked out at exactly 89d12d3, LC_ALL=C):
    //   printf 'a\xe3\x81\xaeb\xe3\x81\xaec\n' | a.out -v 'RS=の' '{ print NR ":[" $0 "]" }'
    // (exit 0) → 1:[a]\n2:[b]\n3:[c\n]\n — same c625b97 fix as
    // z03: the 3-byte の separator is consumed whole (records 1 and 2 are
    // the clean "a"/"b"; at the PARENT commit c78a04e they absorbed the
    // separator's lead bytes — 1:[a\xe3\x81] 2:[b\xe3\x81] — which this
    // commit deliberately supersedes).  Record 3 is the EOF-without-
    // separator remainder "c\n": at c625b97 it carried the STALE-WINDOW
    // residue \x81\xae (the tail bytes of the last の separator window
    // re-read at EOF), which commit 89d12d3's `memset(buf, 0, bufsize)`
    // (lib.c:239) eliminated — the record is now the clean "c\n"
    // (verified against the C binary at this commit).
    // stdin: b'a\xe3\x81\xaeb\xe3\x81\xaec\n'
    let dir = TempDir::new("z04_rs_multibyte_utf");
    let out = run_awk(dir.path(), &[b"-v", b"RS=\xe3\x81\xae", b"{ print NR \":[\" $0 \"]\" }"], b"a\xe3\x81\xaeb\xe3\x81\xaec\x0a", None, None);
    assert_case("z04_rs_multibyte_utf", 0, b"1:[a]\x0a2:[b]\x0a3:[c\x0a]\x0a", b"", &out);
}

#[test]
fn z05_split_sep_multibyte_str() {
    // C-verified: awk '{ n=split($0, a, "β"); print n, a[1], a[2] }'   (C exit 0)
    // stdin: b'x\xce\xb2y\n'
    let dir = TempDir::new("z05_split_sep_multibyte_str");
    let out = run_awk(dir.path(), &[b"{ n=split($0, a, \"\xce\xb2\"); print n, a[1], a[2] }"], b"x\xce\xb2y\x0a", None, None);
    assert_case("z05_split_sep_multibyte_str", 0, b"2 x y\x0a", b"", &out);
}

#[test]
fn z06_split_sep_multibyte_re() {
    // C-verified: awk '{ n=split($0, a, /β/); print n, a[1], a[2] }'   (C exit 0)
    // stdin: b'x\xce\xb2y\n'
    let dir = TempDir::new("z06_split_sep_multibyte_re");
    let out = run_awk(dir.path(), &[b"{ n=split($0, a, /\xce\xb2/); print n, a[1], a[2] }"], b"x\xce\xb2y\x0a", None, None);
    assert_case("z06_split_sep_multibyte_re", 0, b"2 x y\x0a", b"", &out);
}

#[test]
fn z07_split_sep_utf_re() {
    // C-verified: awk '{ n=split($0, a, /[α-ω]/); print n, a[1], a[2] }'   (C exit 0)
    // stdin: b'x\xce\xb3y\n'
    let dir = TempDir::new("z07_split_sep_utf_re");
    let out = run_awk_u8(dir.path(), &[b"{ n=split($0, a, /[\xce\xb1-\xcf\x89]/); print n, a[1], a[2] }"], b"x\xce\xb3y\x0a", None, None);
    assert_case("z07_split_sep_utf_re", 0, b"2 x y\x0a", b"", &out);
}

#[test]
fn z08_c_of_numeric_str() {
    // C-verified: awk '{ printf "%c\\n", $1 }'   (C exit 0)
    // stdin: b'945\n'
    let dir = TempDir::new("z08_c_of_numeric_str");
    let out = run_awk_u8(dir.path(), &[b"{ printf \"%c\\n\", $1 }"], b"945\x0a", None, None);
    assert_case("z08_c_of_numeric_str", 0, b"\xce\xb1\x0a", b"", &out);
}

#[test]
fn z10_gsub_amp_utf() {
    // C-verified: awk '-F\t' '{ s=$1; n=gsub($2, "<&>", s); print n, s }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb1\t\xce\xb2\n'
    let dir = TempDir::new("z10_gsub_amp_utf");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ s=$1; n=gsub($2, \"<&>\", s); print n, s }"], b"\xce\xb1\xce\xb2\xce\xb1\x09\xce\xb2\x0a", None, None);
    assert_case("z10_gsub_amp_utf", 0, b"1 \xce\xb1<\xce\xb2>\xce\xb1\x0a", b"", &out);
}

#[test]
fn z11_sub_amp_utf() {
    // C-verified: awk '-F\t' '{ s=$1; n=sub($2, "X&", s); print n, s }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb1\t\xce\xb2\n'
    let dir = TempDir::new("z11_sub_amp_utf");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ s=$1; n=sub($2, \"X&\", s); print n, s }"], b"\xce\xb1\xce\xb2\xce\xb1\x09\xce\xb2\x0a", None, None);
    assert_case("z11_sub_amp_utf", 0, b"1 \xce\xb1X\xce\xb2\xce\xb1\x0a", b"", &out);
}

#[test]
fn z12_split_utf8_ws_implicit() {
    // C-verified: awk '{ n=split($0,a); printf "%d", n; for(i=1;i<=n;i++) printf "[%s]", a[i]; print "" }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2 \xce\xb3\xce\xb4\n'
    let dir = TempDir::new("z12_split_utf8_ws_implicit");
    let out = run_awk(dir.path(), &[b"{ n=split($0,a); printf \"%d\", n; for(i=1;i<=n;i++) printf \"[%s]\", a[i]; print \"\" }"], b"\xce\xb1\xce\xb2 \xce\xb3\xce\xb4\x0a", None, None);
    assert_case("z12_split_utf8_ws_implicit", 0, b"2[\xce\xb1\xce\xb2][\xce\xb3\xce\xb4]\x0a", b"", &out);
}

#[test]
fn z13_match_utf_anchor_pair() {
    // C-verified: awk '{ print match($0, /β.*γ/), RSTART, RLENGTH }'   (C exit 0)
    // stdin: b'a\xce\xb2xx\xce\xb3b\n'
    let dir = TempDir::new("z13_match_utf_anchor_pair");
    let out = run_awk_u8(dir.path(), &[b"{ print match($0, /\xce\xb2.*\xce\xb3/), RSTART, RLENGTH }"], b"a\xce\xb2xx\xce\xb3b\x0a", None, None);
    assert_case("z13_match_utf_anchor_pair", 0, b"2 2 4\x0a", b"", &out);
}

#[test]
fn z14_gsub_repl_utf_into_ascii() {
    // C-verified: awk '{ s=$0; n=gsub(/b/, "β", s); print n, s }'   (C exit 0)
    // stdin: b'abc\n'
    let dir = TempDir::new("z14_gsub_repl_utf_into_ascii");
    let out = run_awk(dir.path(), &[b"{ s=$0; n=gsub(/b/, \"\xce\xb2\", s); print n, s }"], b"abc\x0a", None, None);
    assert_case("z14_gsub_repl_utf_into_ascii", 0, b"1 a\xce\xb2c\x0a", b"", &out);
}

#[test]
fn z15_sub_ascii_repl_emoji() {
    // C-verified: awk '{ s=$0; n=sub(/b/, "😀", s); print n, s }'   (C exit 0)
    // stdin: b'abc\n'
    let dir = TempDir::new("z15_sub_ascii_repl_emoji");
    let out = run_awk(dir.path(), &[b"{ s=$0; n=sub(/b/, \"\xf0\x9f\x98\x80\", s); print n, s }"], b"abc\x0a", None, None);
    assert_case("z15_sub_ascii_repl_emoji", 0, b"1 a\xf0\x9f\x98\x80c\x0a", b"", &out);
}

#[test]
fn z16_len_field_utf8_defaultfs() {
    // C-verified: awk '{ print length($1), length($2) }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3 \xce\xb4\n'
    let dir = TempDir::new("z16_len_field_utf8_defaultfs");
    let out = run_awk_u8(dir.path(), &[b"{ print length($1), length($2) }"], b"\xce\xb1\xce\xb2\xce\xb3 \xce\xb4\x0a", None, None);
    assert_case("z16_len_field_utf8_defaultfs", 0, b"3 1\x0a", b"", &out);
}

#[test]
fn z17_index_needle_cross() {
    // C-verified: awk '-F\t' '{ print index($1, $2) }'   (C exit 0)
    // stdin: b'a\xce\xb2\xce\xb3\t\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("z17_index_needle_cross");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ print index($1, $2) }"], b"a\xce\xb2\xce\xb3\x09\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("z17_index_needle_cross", 0, b"2\x0a", b"", &out);
}

#[test]
fn z18_substr_full_spans() {
    // C-verified: awk '{ print substr($0, 2) }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\xce\xb4\n'
    let dir = TempDir::new("z18_substr_full_spans");
    let out = run_awk_u8(dir.path(), &[b"{ print substr($0, 2) }"], b"\xce\xb1\xce\xb2\xce\xb3\xce\xb4\x0a", None, None);
    assert_case("z18_substr_full_spans", 0, b"\xce\xb2\xce\xb3\xce\xb4\x0a", b"", &out);
}

#[test]
fn z19_print_utf8_array() {
    // C-verified: awk '{ split($0, a, ""); for (i=1; i<=2; i++) printf "%s", a[i]; print "" }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\xce\xb4\n'
    let dir = TempDir::new("z19_print_utf8_array");
    let out = run_awk_u8(dir.path(), &[b"{ split($0, a, \"\"); for (i=1; i<=2; i++) printf \"%s\", a[i]; print \"\" }"], b"\xce\xb1\xce\xb2\xce\xb3\xce\xb4\x0a", None, None);
    assert_case("z19_print_utf8_array", 0, b"\xce\xb1\xce\xb2\x0a", b"", &out);
}

#[test]
fn z20_printf_s_width_utf8_field() {
    // C-verified: awk '{ printf "%3s|\\n", $1 }'   (C exit 0)
    // stdin: b'\xce\xb1\xce\xb2\n'
    let dir = TempDir::new("z20_printf_s_width_utf8_field");
    let out = run_awk_u8(dir.path(), &[b"{ printf \"%3s|\\n\", $1 }"], b"\xce\xb1\xce\xb2\x0a", None, None);
    assert_case("z20_printf_s_width_utf8_field", 0, b" \xce\xb1\xce\xb2|\x0a", b"", &out);
}

#[test]
fn z26_match_utf8_neg_class_lead() {
    // C-verified: awk '{ print ($0 ~ /^[^a]/) }'   (C exit 0)
    // stdin: b'\xce\xb1x\n'
    let dir = TempDir::new("z26_match_utf8_neg_class_lead");
    let out = run_awk(dir.path(), &[b"{ print ($0 ~ /^[^a]/) }"], b"\xce\xb1x\x0a", None, None);
    assert_case("z26_match_utf8_neg_class_lead", 0, b"1\x0a", b"", &out);
}

#[test]
fn z27_mb_in_dollar_fields_regex() {
    // C-verified: awk '{ print ($2 ~ /β/) }'   (C exit 0)
    // stdin: b'a \xce\xb2 b\n'
    let dir = TempDir::new("z27_mb_in_dollar_fields_regex");
    let out = run_awk(dir.path(), &[b"{ print ($2 ~ /\xce\xb2/) }"], b"a \xce\xb2 b\x0a", None, None);
    assert_case("z27_mb_in_dollar_fields_regex", 0, b"1\x0a", b"", &out);
}

#[test]
fn z28_printf_s_with_strnum_utf8() {
    // C-verified: awk '-F\t' '{ printf "[%6s]\\n", $1 }'   (C exit 0)
    // stdin: b'12\n'
    let dir = TempDir::new("z28_printf_s_with_strnum_utf8");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ printf \"[%6s]\\n\", $1 }"], b"12\x0a", None, None);
    assert_case("z28_printf_s_with_strnum_utf8", 0, b"[    12]\x0a", b"", &out);
}

#[test]
fn z29_utf8_convfmt_ofmt() {
    // C-verified: awk 'BEGIN { x = "α"; print x x, length(x x) }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("z29_utf8_convfmt_ofmt");
    let out = run_awk_u8(dir.path(), &[b"BEGIN { x = \"\xce\xb1\"; print x x, length(x x) }"], b"", None, None);
    assert_case("z29_utf8_convfmt_ofmt", 0, b"\xce\xb1\xce\xb1 2\x0a", b"", &out);
}

#[test]
fn z30_utf8_wide_num_ops() {
    // C-verified: awk '-F\t' '{ print $1 + 0 }'   (C exit 0)
    // stdin: b'\xef\xbc\x91\xef\xbc\x92\n'
    let dir = TempDir::new("z30_utf8_wide_num_ops");
    let out = run_awk(dir.path(), &[b"-F\x09", b"{ print $1 + 0 }"], b"\xef\xbc\x91\xef\xbc\x92\x0a", None, None);
    assert_case("z30_utf8_wide_num_ops", 0, b"0\x0a", b"", &out);
}

#[test]
fn x31_utf_dollar0_reassign() {
    // C-verified: awk '{ $0 = "αβ,γ"; print NF, length($1), $2 }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("x31_utf_dollar0_reassign");
    let out = run_awk_u8(dir.path(), &[b"{ $0 = \"\xce\xb1\xce\xb2,\xce\xb3\"; print NF, length($1), $2 }"], b"\x0a", None, None);
    assert_case("x31_utf_dollar0_reassign", 0, b"1 4 \x0a", b"", &out);
}

#[test]
fn x37_nan_str_cmp_cell() {
    // C-verified: awk 'BEGIN { x = 0/0 ""; print (x == x), (x != x) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("x37_nan_str_cmp_cell");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 0/0 \"\"; print (x == x), (x != x) }"], b"", None, None);
    assert_case("x37_nan_str_cmp_cell", 2, b"", &want_err, &out);
}

#[test]
fn y37_len_cell_after_num() {
    // C-verified: awk 'BEGIN { x = 123.456; print length(x) }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y37_len_cell_after_num");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 123.456; print length(x) }"], b"", None, None);
    assert_case("y37_len_cell_after_num", 0, b"7\x0a", b"", &out);
}

#[test]
fn y40_cmd_pipe_csv() {
    // C-verified: awk '--csv' 'BEGIN { while (("printf \'a,b\\nc\'" | getline x) > 0) print "[" x "]" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("y40_cmd_pipe_csv");
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN { while ((\"printf 'a,b\\nc'\" | getline x) > 0) print \"[\" x \"]\" }"], b"", None, None);
    assert_case("y40_cmd_pipe_csv", 0, b"[a,b]\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// tt.15-style end-to-end fmt regression (ascii input).  testdir/tt.15 was
// touched by THIS commit (the debug print in addword() was re-enabled), which
// routes every word through length()/substr(); the ascii run below pins the
// unchanged-ascii behavior end to end.
// GOLDEN PROVENANCE: expected bytes captured from the C reference binary at
// 0a497bc5a1ad on identical input files; byte-for-byte identical to the Rust
// binary's output (exit 0).

#[test]
fn tt15_fmt_ascii() {
    // C-verified: awk -f fmt.awk in.txt  (C exit 0), testdir/tt.15 fmt program
    // (this commit re-enabled its addword() debug print) on pure-ascii text.
    let dir = TempDir::new("tt15_fmt_ascii");
    write_files(dir.path(), &[
        ("fmt.awk", b"# fmt - format\x0a#    input:  text\x0a#    output: text formatted into lines of <= 72 characters\x0a\x0aBEGIN {\x0a        maxlen = 72\x0a}\x0a\x0a/^[ \\t]/ { printline(); print; next }      # verbatim\x0a###/^ +/ { printline();  }\x09\x09\x09# whitespace == break\x0a\x0a/./  { for (i = 1; i <= NF; i++) addword($i); next }\x0a\x0a/^$/ { printline(); print \"\" }\x0aEND  { printline() }\x0a\x0afunction addword(w) {\x0a    print \"adding [\", w, \"] \", length(w), length(line), maxlen\x0a    if (length(line) + length(w) > maxlen)\x0a        printline()\x0a    if (length(w) > 2 && ( w ~ /[\\.!][\"?)]?$/ || w ~ /[?!]\"?$/) &&\x0a\x09\x09w !~ /^(Mr|Dr|Ms|Mrs|vs|Ph.D)\\.$/)\x0a        w = w \" \"\x0a    line = line \" \" w\x0a}\x0a\x0afunction printline() {\x0a    if (length(line) > 0) {\x0a        sub(/ +$/, \"\", line)\x0a        print substr(line, 2)   # removes leading blank\x0a        line = \"\"\x0a    }\x0a}\x0a"),
        ("in.txt", b"Now is the time for all good men to come to the aid of their party. Now is the time for all good men to come to the aid of their party. Now is the time for all good men to come to the aid of their party. Now is the time for all good men to come to the aid of their party. Now is the time for all good men to come to the aid of their party. \x0a"),
    ]);
    let out = run_awk(dir.path(), &[b"-f", b"fmt.awk", b"in.txt"], b"", None, None);
    assert_case("tt15_fmt_ascii", 0, b"adding [ Now ]  3 0 72\x0aadding [ is ]  2 4 72\x0aadding [ the ]  3 7 72\x0aadding [ time ]  4 11 72\x0aadding [ for ]  3 16 72\x0aadding [ all ]  3 20 72\x0aadding [ good ]  4 24 72\x0aadding [ men ]  3 29 72\x0aadding [ to ]  2 33 72\x0aadding [ come ]  4 36 72\x0aadding [ to ]  2 41 72\x0aadding [ the ]  3 44 72\x0aadding [ aid ]  3 48 72\x0aadding [ of ]  2 52 72\x0aadding [ their ]  5 55 72\x0aadding [ party. ]  6 61 72\x0aadding [ Now ]  3 69 72\x0aadding [ is ]  2 73 72\x0aNow is the time for all good men to come to the aid of their party.  Now\x0aadding [ the ]  3 3 72\x0aadding [ time ]  4 7 72\x0aadding [ for ]  3 12 72\x0aadding [ all ]  3 16 72\x0aadding [ good ]  4 20 72\x0aadding [ men ]  3 25 72\x0aadding [ to ]  2 29 72\x0aadding [ come ]  4 32 72\x0aadding [ to ]  2 37 72\x0aadding [ the ]  3 40 72\x0aadding [ aid ]  3 44 72\x0aadding [ of ]  2 48 72\x0aadding [ their ]  5 51 72\x0aadding [ party. ]  6 57 72\x0aadding [ Now ]  3 65 72\x0aadding [ is ]  2 69 72\x0aadding [ the ]  3 72 72\x0ais the time for all good men to come to the aid of their party.  Now is\x0aadding [ time ]  4 4 72\x0aadding [ for ]  3 9 72\x0aadding [ all ]  3 13 72\x0aadding [ good ]  4 17 72\x0aadding [ men ]  3 22 72\x0aadding [ to ]  2 26 72\x0aadding [ come ]  4 29 72\x0aadding [ to ]  2 34 72\x0aadding [ the ]  3 37 72\x0aadding [ aid ]  3 41 72\x0aadding [ of ]  2 45 72\x0aadding [ their ]  5 48 72\x0aadding [ party. ]  6 54 72\x0aadding [ Now ]  3 62 72\x0aadding [ is ]  2 66 72\x0aadding [ the ]  3 69 72\x0aadding [ time ]  4 73 72\x0athe time for all good men to come to the aid of their party.  Now is the\x0aadding [ for ]  3 5 72\x0aadding [ all ]  3 9 72\x0aadding [ good ]  4 13 72\x0aadding [ men ]  3 18 72\x0aadding [ to ]  2 22 72\x0aadding [ come ]  4 25 72\x0aadding [ to ]  2 30 72\x0aadding [ the ]  3 33 72\x0aadding [ aid ]  3 37 72\x0aadding [ of ]  2 41 72\x0aadding [ their ]  5 44 72\x0aadding [ party. ]  6 50 72\x0aadding [ Now ]  3 58 72\x0aadding [ is ]  2 62 72\x0aadding [ the ]  3 65 72\x0aadding [ time ]  4 69 72\x0atime for all good men to come to the aid of their party.  Now is the\x0aadding [ for ]  3 5 72\x0aadding [ all ]  3 9 72\x0aadding [ good ]  4 13 72\x0aadding [ men ]  3 18 72\x0aadding [ to ]  2 22 72\x0aadding [ come ]  4 25 72\x0aadding [ to ]  2 30 72\x0aadding [ the ]  3 33 72\x0aadding [ aid ]  3 37 72\x0aadding [ of ]  2 41 72\x0aadding [ their ]  5 44 72\x0aadding [ party. ]  6 50 72\x0atime for all good men to come to the aid of their party.\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// tt.15-style end-to-end fmt regression (mixed utf-8 input) — RUST-DEFINED,
// NOT a C golden.  The C reference at THIS commit is memory-unsafe here: its
// substr() (run.c:1021-1025) computes nb = u8_char2byte(s, m-1+n) with n
// clamped against the BYTE length k=strlen(s)+1, so for any multibyte string
// with no explicit length argument (or an over-long one) the walk in
// u8_char2byte runs past the string end and `s[nb] = '\0'` writes out of
// bounds.  In the fmt pipeline below the final `print substr(line, 2)` of a
// 152-byte utf-8 line clobbers adjacent heap: the C reference's last output
// line is nondeterministically truncated (observed endings "...το τεμ" and
// "...το τεμπ" across 12 identical runs; first divergence at the final line,
// all 67 addword() debug lines identical to Rust).  The Rust mirror slices
// s[mb..min(nb, len)] — no out-of-bounds write — so it deterministically
// emits the full wrapped line (71 chars), which is the defined behaviour.

#[test]
fn tt15_fmt_utf8_defined() {
    // RUST-DEFINED (C reference at this commit: substr() out-of-bounds write
    // truncates this final line nondeterministically; see note above).
    let dir = TempDir::new("tt15_fmt_utf8");
    write_files(dir.path(), &[
        ("fmt.awk", b"# fmt - format\x0a#    input:  text\x0a#    output: text formatted into lines of <= 72 characters\x0a\x0aBEGIN {\x0a        maxlen = 72\x0a}\x0a\x0a/^[ \\t]/ { printline(); print; next }      # verbatim\x0a###/^ +/ { printline();  }\x09\x09\x09# whitespace == break\x0a\x0a/./  { for (i = 1; i <= NF; i++) addword($i); next }\x0a\x0a/^$/ { printline(); print \"\" }\x0aEND  { printline() }\x0a\x0afunction addword(w) {\x0a    print \"adding [\", w, \"] \", length(w), length(line), maxlen\x0a    if (length(line) + length(w) > maxlen)\x0a        printline()\x0a    if (length(w) > 2 && ( w ~ /[\\.!][\"?)]?$/ || w ~ /[?!]\"?$/) &&\x0a\x09\x09w !~ /^(Mr|Dr|Ms|Mrs|vs|Ph.D)\\.$/)\x0a        w = w \" \"\x0a    line = line \" \" w\x0a}\x0a\x0afunction printline() {\x0a    if (length(line) > 0) {\x0a        sub(/ +$/, \"\", line)\x0a        print substr(line, 2)   # removes leading blank\x0a        line = \"\"\x0a    }\x0a}\x0a"),
        ("in.txt", b"The quick brown fox jumps over the lazy dog. The quick brown fox jumps over the lazy dog. The quick brown fox jumps over the lazy dog. The quick brown fox jumps over the lazy dog. The quick brown fox jumps over the lazy dog. The quick brown fox jumps over the lazy dog. \x0a\xce\x97 \xce\xb3\xcf\x81\xce\xae\xce\xb3\xce\xbf\xcf\x81\xce\xb7 \xce\xba\xce\xb1\xcf\x86\xce\xad \xce\xb1\xce\xbb\xce\xb5\xcf\x80\xce\xbf\xcf\x8d \xcf\x80\xce\xb7\xce\xb4\xce\xac \xcf\x80\xce\xac\xce\xbd\xcf\x89 \xce\xb1\xcf\x80\xcf\x8c \xcf\x84\xce\xbf \xcf\x84\xce\xb5\xce\xbc\xcf\x80\xce\xad\xce\xbb\xce\xb9\xce\xba\xce\xbf \xcf\x83\xce\xba\xcf\x85\xce\xbb\xce\xaf. \x0a\xe4\xbb\x8a\xe3\x81\x8c\xe3\x81\x9d\xe3\x81\xae\xe6\x99\x82\xe3\x81\xa0 \xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab \xe6\x9d\xa5\xe5\x8f\x82\xe5\x8a\xa0\xe8\x81\x9a\xe4\xbc\x9a\xe3\x80\x82\x0a"),
    ]);
    let out = run_awk_u8(dir.path(), &[b"-f", b"fmt.awk", b"in.txt"], b"", None, None);
    assert_case("tt15_fmt_utf8_defined", 0, b"adding [ The ]  3 0 72\x0aadding [ quick ]  5 4 72\x0aadding [ brown ]  5 10 72\x0aadding [ fox ]  3 16 72\x0aadding [ jumps ]  5 20 72\x0aadding [ over ]  4 26 72\x0aadding [ the ]  3 31 72\x0aadding [ lazy ]  4 35 72\x0aadding [ dog. ]  4 40 72\x0aadding [ The ]  3 46 72\x0aadding [ quick ]  5 50 72\x0aadding [ brown ]  5 56 72\x0aadding [ fox ]  3 62 72\x0aadding [ jumps ]  5 66 72\x0aadding [ over ]  4 72 72\x0aThe quick brown fox jumps over the lazy dog.  The quick brown fox jumps\x0aadding [ the ]  3 5 72\x0aadding [ lazy ]  4 9 72\x0aadding [ dog. ]  4 14 72\x0aadding [ The ]  3 20 72\x0aadding [ quick ]  5 24 72\x0aadding [ brown ]  5 30 72\x0aadding [ fox ]  3 36 72\x0aadding [ jumps ]  5 40 72\x0aadding [ over ]  4 46 72\x0aadding [ the ]  3 51 72\x0aadding [ lazy ]  4 55 72\x0aadding [ dog. ]  4 60 72\x0aadding [ The ]  3 66 72\x0aadding [ quick ]  5 70 72\x0aover the lazy dog.  The quick brown fox jumps over the lazy dog.  The\x0aadding [ brown ]  5 6 72\x0aadding [ fox ]  3 12 72\x0aadding [ jumps ]  5 16 72\x0aadding [ over ]  4 22 72\x0aadding [ the ]  3 27 72\x0aadding [ lazy ]  4 31 72\x0aadding [ dog. ]  4 36 72\x0aadding [ The ]  3 42 72\x0aadding [ quick ]  5 46 72\x0aadding [ brown ]  5 52 72\x0aadding [ fox ]  3 58 72\x0aadding [ jumps ]  5 62 72\x0aadding [ over ]  4 68 72\x0aadding [ the ]  3 73 72\x0aquick brown fox jumps over the lazy dog.  The quick brown fox jumps over\x0aadding [ lazy ]  4 4 72\x0aadding [ dog. ]  4 9 72\x0aadding [ The ]  3 15 72\x0aadding [ quick ]  5 19 72\x0aadding [ brown ]  5 25 72\x0aadding [ fox ]  3 31 72\x0aadding [ jumps ]  5 35 72\x0aadding [ over ]  4 41 72\x0aadding [ the ]  3 46 72\x0aadding [ lazy ]  4 50 72\x0aadding [ dog. ]  4 55 72\x0aadding [ \xce\x97 ]  1 61 72\x0aadding [ \xce\xb3\xcf\x81\xce\xae\xce\xb3\xce\xbf\xcf\x81\xce\xb7 ]  7 63 72\x0aadding [ \xce\xba\xce\xb1\xcf\x86\xce\xad ]  4 71 72\x0athe lazy dog.  The quick brown fox jumps over the lazy dog.  \xce\x97 \xce\xb3\xcf\x81\xce\xae\xce\xb3\xce\xbf\xcf\x81\xce\xb7\x0aadding [ \xce\xb1\xce\xbb\xce\xb5\xcf\x80\xce\xbf\xcf\x8d ]  6 5 72\x0aadding [ \xcf\x80\xce\xb7\xce\xb4\xce\xac ]  4 12 72\x0aadding [ \xcf\x80\xce\xac\xce\xbd\xcf\x89 ]  4 17 72\x0aadding [ \xce\xb1\xcf\x80\xcf\x8c ]  3 22 72\x0aadding [ \xcf\x84\xce\xbf ]  2 26 72\x0aadding [ \xcf\x84\xce\xb5\xce\xbc\xcf\x80\xce\xad\xce\xbb\xce\xb9\xce\xba\xce\xbf ]  9 29 72\x0aadding [ \xcf\x83\xce\xba\xcf\x85\xce\xbb\xce\xaf. ]  6 39 72\x0aadding [ \xe4\xbb\x8a\xe3\x81\x8c\xe3\x81\x9d\xe3\x81\xae\xe6\x99\x82\xe3\x81\xa0 ]  6 47 72\x0aadding [ \xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab ]  10 54 72\x0aadding [ \xe6\x9d\xa5\xe5\x8f\x82\xe5\x8a\xa0\xe8\x81\x9a\xe4\xbc\x9a\xe3\x80\x82 ]  6 65 72\x0a\xce\xba\xce\xb1\xcf\x86\xce\xad \xce\xb1\xce\xbb\xce\xb5\xcf\x80\xce\xbf\xcf\x8d \xcf\x80\xce\xb7\xce\xb4\xce\xac \xcf\x80\xce\xac\xce\xbd\xcf\x89 \xce\xb1\xcf\x80\xcf\x8c \xcf\x84\xce\xbf \xcf\x84\xce\xb5\xce\xbc\xcf\x80\xce\xad\xce\xbb\xce\xb9\xce\xba\xce\xbf \xcf\x83\xce\xba\xcf\x85\xce\xbb\xce\xaf.  \xe4\xbb\x8a\xe3\x81\x8c\xe3\x81\x9d\xe3\x81\xae\xe6\x99\x82\xe3\x81\xa0 \xe3\x81\x99\xe3\x81\xb9\xe3\x81\xa6\xe3\x81\xae\xe5\x96\x84\xe4\xba\xba\xe3\x81\xae\xe3\x81\x9f\xe3\x82\x81\xe3\x81\xab \xe6\x9d\xa5\xe5\x8f\x82\xe5\x8a\xa0\xe8\x81\x9a\xe4\xbc\x9a\xe3\x80\x82\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// 3f04f886187f e2e regression: u8_byte2char length error gave RSTART -1 for
// EOL empty matches.  C run.c:710-725 guard `bytenum >= b` (b = strlen(s))
// became `bytenum > b`: an empty match whose start is the string end (the
// NUL position) now maps to (utf-8 char count) + 1, so match(str, /$/) sets
// RSTART = length(str) + 1 / RLENGTH 0 instead of RSTART -1.
// GOLDEN PROVENANCE: expected bytes captured by running the C reference
// binary built from THIS unit's C view (commit 3f04f886187f itself; the
// worktree /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view is
// checked out at 3f04f886187f and its a.out, LC_ALL=C, reproduces the
// project's own bugs-fixed/rstart-rlength.ok byte-for-byte on
// bugs-fixed/rstart-rlength.awk) — identical input, stdout/stderr/exit
// byte-identical on the Rust binary (differential check, 0 disagreements).

#[test]
fn eol_match_multibyte_bug_repro() {
    // C-verified: the commit's own repro bugs-fixed/rstart-rlength.awk run
    // as: awk -f rstart-rlength.awk   (C exit 0).  str = "\342\200\257"
    // (U+202F: 3 bytes, 1 utf-8 char): length 1; match /^/ -> RSTART 1
    // RLENGTH 0; match /.+/ -> RSTART 1 RLENGTH 1; match /$/ -> RSTART 2
    // RLENGTH 0 (pre-fix this last was RSTART -1).
    let dir = TempDir::new("eol_match_multibyte_bug_repro");
    write_files(dir.path(), &[(
        "rstart-rlength.awk",
        b"BEGIN {\x0a\tstr=\"\\342\\200\\257\"\x0a\tprint length(str)\x0a\tmatch(str,/^/)\x0a\tprint RSTART, RLENGTH\t\x0a\tmatch(str,/.+/)\x0a\tprint RSTART, RLENGTH\x0a\tmatch(str,/$/)\x0a\tprint RSTART, RLENGTH\x0a}\x0a",
    )]);
    let out = run_awk_u8(dir.path(), &[b"-f", b"rstart-rlength.awk"], b"", None, None);
    assert_case("eol_match_multibyte_bug_repro", 0, b"1\x0a1 0\x0a1 1\x0a2 0\x0a", b"", &out);
}

#[test]
fn eol_match_ascii_end() {
    // C-verified: awk 'BEGIN { print match("abc", /$/), RSTART, RLENGTH }'
    //   (C exit 0) -> "4 4 0": ASCII 3-char string, EOL empty match now
    //   reports RSTART 4 (chars + 1) / RLENGTH 0, not the pre-fix -1.
    let dir = TempDir::new("eol_match_ascii_end");
    let out = run_awk(dir.path(), &[b"BEGIN { print match(\"abc\", /$/), RSTART, RLENGTH }"], b"", None, None);
    assert_case("eol_match_ascii_end", 0, b"4 4 0\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// c625b9713b01 / 89d12d31ee81 e2e regressions: "Restore makefile, final fix
// in b.c." + "Additional fix in lib.c." (the follow-ups to c78a04e3f79's
// "Start on rewrite of fnematch").  The c78a04e rewrite's `i` origin
// drifted by r.len-1 for EVERY multibyte rune read inside the inner scan
// (old b.c:860-861), so multibyte-RS records absorbed the separator's lead
// bytes (1:[a\xce] shapes below are that PARENT-commit behavior,
// deliberately superseded).  Commit c625b97 moved the drift out of the
// scan to ONCE per outer iteration, right after `s = 2;` (b.c:873-875),
// so records now split cleanly on the full multibyte separator;
// EOF-without-separator records however kept a stale-window re-read up to
// the previous record's NUL (record 3 of z03/z04 retained separator tail
// bytes \xb2 / \x81\xae from the last re-read window).  Commit 89d12d31
// added `memset(buf, 0, bufsize)` at the top of readrec's regex-RS branch
// (lib.c:239), zeroing the reused window before fnematch: the EOF scan now
// stops at the data end, so those stale tails are gone (z03/z04/z32 below
// are re-captured at 89d12d3) while matched-record shapes (z30/z31) are
// unchanged.  ASCII RS regexps (z31/z32: rune lengths are all 1, so the
// drift never fires) keep the classical record shapes otherwise.
// GOLDEN PROVENANCE: expected bytes captured by running the C reference
// binary built from THIS unit's C view at exactly commit 89d12d31ee81
// (/tmp/chorus/awkbuild-89d12d3/a.out, built 2026-09-05 from the
// worktree /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view
// checked out at 89d12d3) on the identical input; the Rust binary
// reproduces them byte-for-byte (differential check, 0 disagreements),
// exit 0.

#[test]
fn z30_rs_multibyte_regex_eof_no_trailing_record() {
    // C-verified at c625b97:
    //   printf 'a\xce\xb3b\xce\xb3' | a.out -v 'RS=γ' '{ print NR ":[" $0 "]" }'
    // (exit 0) → "1:[a]\n2:[b]\n" — the input ends right after the second
    // γ (no trailing content), so there are exactly TWO records, each
    // clean (the c625b97 fix consumes the full 2-byte γ separator; at the
    // parent c78a04e each record absorbed the lead byte CE instead:
    // "1:[a\xce]\n2:[b\xce]\n"); no spurious third record.
    // stdin: b'a\xce\xb3b\xce\xb3'
    let dir = TempDir::new("z30_rs_multibyte_regex_eof");
    let out = run_awk(dir.path(), &[b"-v", b"RS=\xce\xb3", b"{ print NR \":[\" $0 \"]\" }"], b"a\xce\xb3b\xce\xb3", None, None);
    assert_case("z30_rs_multibyte_regex_eof", 0, b"1:[a]\x0a2:[b]\x0a", b"", &out);
}

#[test]
fn z31_rs_ascii_regexp_classical_records() {
    // C-verified at c625b97 (identical to the c78a04e expectation — the
    // drift fix only fires for multibyte runes, r.len > 1):
    //   printf 'abxcdxef' | a.out -v 'RS=x+' '{ print NR ":[" $0 "]" }'
    // (exit 0) → "1:[ab]\n2:[cd]\n3:[ef]\n" — ASCII RS regexps are
    // untouched by the fnematch rewrite and by this commit: records split
    // classically with no lead-byte absorption and no stale tail (the
    // EOF-without-separator record "ef" is clean because the stale window
    // ends at the previous NUL).
    // stdin: b'abxcdxef'
    let dir = TempDir::new("z31_rs_ascii_regexp_classical");
    let out = run_awk(dir.path(), &[b"-v", b"RS=x+", b"{ print NR \":[\" $0 \"]\" }"], b"abxcdxef", None, None);
    assert_case("z31_rs_ascii_regexp_classical", 0, b"1:[ab]\x0a2:[cd]\x0a3:[ef]\x0a", b"", &out);
}

#[test]
fn z32_rs_regex_big_record_stale_eof() {
    // C-verified at 89d12d3 with the C reference binary
    // /tmp/chorus/awkbuild-89d12d3/a.out (RS "\n\n" is all len-1 runes,
    // so the multibyte drift fix never fires):
    //   (input: 20000 'x' bytes + "\n\nnext") a.out -f p.awk file, where
    //   p.awk = 'BEGIN { RS = "\n\n" } { print NR ":" length($0) ":"
    //   substr($0,1,4) ":" substr($0,5,4) ":" substr($0,19997,4) }
    //   END { print "end NR=" NR }'
    // (exit 0) → "1:20000:xxxx:xxxx:xxxx\n2:4:next::\nend NR=2\n"
    // — record 2 is the EOF-without-separator record.  At c625b97 the
    // rewritten fnematch re-read the STALE window at EOF: length($0) was
    // 20000 again ("next" followed by 19996 leftover 'x' bytes up to
    // record 1's NUL).  Commit 89d12d3's `memset(buf, 0, bufsize)`
    // (lib.c:239, added before makedfa in the regex-RS branch) zeroes the
    // reused window, so the EOF scan stops at the data end and record 2
    // is the clean 4-byte "next".  Record count is still 2 (the caller
    // clears buf[0] between records, so EOF is detected on the next
    // call).
    let dir = TempDir::new("z32_rs_regex_big_record_stale");
    write_files(
        dir.path(),
        &[(
            "p.awk",
            b"BEGIN { RS = \"\\n\\n\" }\x0a{ print NR \":\" length($0) \":\" substr($0,1,4) \":\" substr($0,5,4) \":\" substr($0,19997,4) }\x0aEND { print \"end NR=\" NR }\x0a",
        )],
    );
    let mut content: Vec<u8> = Vec::new();
    content.extend(std::iter::repeat_n(b'x', 20000));
    content.extend_from_slice(b"\n\nnext");
    let out = run_awk(dir.path(), &[b"-f", b"p.awk", b"-"], &content, None, None);
    assert_case(
        "z32_rs_regex_big_record_stale",
        0,
        b"1:20000:xxxx:xxxx:xxxx\x0a2:4:next::\x0aend NR=2\x0a",
        b"",
        &out,
    );
}

// ---------------------------------------------------------------------------
// 345f907c404f ("Merge branch 'master' into improve-gototab", Nov 20 2023,
// awk version 20231120) e2e regressions: the fnematch REWRITE in b.c —
// the getrune/runedata helper machinery was deleted and fnematch was
// rewritten around direct byte refills (MAX_UTF_BYTES raw getc chunks),
// u8_rune decoding, per-final-state patbeg/patlen recording, and the
// pop-back of over-read bytes (b.c:845-937).  Observable awk behavior
// changes only through the regex-RS record path (readrec lib.c:226-287
// with an RS of length >= 2, which calls fnematch).  Multibyte-separator
// record cleanliness is pinned by z03/z04/z30 and gt_c3/gt_c4 above; the
// tests below pin the BYTE-LEVEL semantics of the rewritten pop-back loop
// (b.c:928-932: `do if (*--k && ungetc(*k, f) == EOF)
// FATAL("unable to ungetc '%c'", *k); while (k > patbeg + patlen);`):
// zero bytes read past the match end (real NUL data bytes and EOF NULs)
// are DROPPED, not pushed back; a 0xFF byte in the pop-back region reads
// -1 through C's signed char and fails glibc's ungetc -> FATAL exit 2; a
// "$"-anchored separator regexp matches only against the implicit end (an
// EOF NUL or a real NUL data byte); CRLF separators split classically;
// and a ~5000-byte record walks 5000 dead origins whose over-read tail is
// pushed back and re-read cleanly across later records.
// REFILL-DEPTH AMENDMENT (commit 77c8ffa7, Mar 10 2024 — "fix for
// fnematch use-after-free bug resulting from adjbuf invalidating the
// pointers to buf"): the refill chunk size changed from the constant
// MAX_UTF_BYTES (4) to awk_mb_cur_max, which is 1 under LC_ALL=C.  With
// BYTE-WISE refills fnematch read-ahead is ~1 byte, so bytes after a
// match end (or after the NUL that ends a failed-match scan) are usually
// NOT pre-buffered: they stay on the stream and resurface as later record
// content.  The pop-back NUL-drop / 0xFF-FATAL semantics now fire only
// for bytes actually over-read, which shrinks the affected windows —
// z33/z34/z37 below were therefore RE-CAPTURED against the head C
// reference (see provenance).
// GOLDEN PROVENANCE: every expected byte below was captured by running the
// C reference binary built from the per-unit C view at the commit stated
// in each case (345f907 /tmp/chorus/awkbuild-345f907/a.out for the
// pre-amendment shapes, "awk version 20231120"; bundle head ae724691
// /tmp/chorus/awkbuild-ae724691/a.out, "awk version 20240311", for the
// re-captured ones) on the identical input under LC_ALL=C: C
// stdout/stderr/exit == embedded expectation == Rust binary output
// (differential check on every case below, 0 disagreements; argv0
// normalized to %BIN%).  The ~8180-byte regex-RS heap-bug threshold of
// the rewrite era no longer exists: the C fixed its dangling i/j/k/patbeg
// cursors by re-anchoring them after a moving adjbuf (src/b.rs fnematch
// CONTRACT-NOTE).

#[test]
fn z33_rs_regex_nul_data_dropped() {
    // RE-CAPTURED at bundle head ae724691 (regex RS=";;", LC_ALL=C,
    // /tmp/chorus/awkbuild-ae724691/a.out):
    //   printf 'a;;b\0cd;;ef' | a.out -v 'RS=;;' '{ print NR ":" length($0) ":" $0 }'
    // (exit 0) -> "1:1:a\n2:1:b\n3:2:cd\n4:2:ef\n".  The pre-fix C (at
    // 345f907, MAX_UTF_BYTES = 4 refills) buffered the NUL *and* the
    // "cd;;" ahead of the scan, and its pop-back DROPS zero bytes
    // (b.c:928 `if (*--k && ...)`: buf[k] == 0 is skipped), so the NUL
    // never resurfaced: record 2 was "bcd" and record 3 "ef".  Since
    // commit 77c8ffa7 the refill depth is awk_mb_cur_max == 1 under
    // LC_ALL=C: the record-2 scan consumes "b" and then the real NUL as
    // rune 0, which ends the failed-match origin walk (no pop-back on the
    // found=false path) — record 2 is the NUL-terminated "b", and the
    // never-buffered "cd" is still on the stream, so records 3 ("cd") and
    // 4 ("ef") follow cleanly.  Byte-identical Rust binary output.
    // stdin: b'a;;b\x00cd;;ef'
    let dir = TempDir::new("z33_rs_regex_nul_data_dropped");
    let out = run_awk(dir.path(), &[b"-v", b"RS=;;", b"{ print NR \":\" length($0) \":\" $0 }"], b"a;;b\x00cd;;ef", None, None);
    assert_case("z33_rs_regex_nul_data_dropped", 0, b"1:1:a\x0a2:1:b\x0a3:2:cd\x0a4:2:ef\x0a", b"", &out);
}

#[test]
fn z34_rs_regex_ff_popback_fatal() {
    // RE-CAPTURED at bundle head ae724691 (regex RS=";;", LC_ALL=C,
    // /tmp/chorus/awkbuild-ae724691/a.out):
    //   printf 'a;;b\xff' | a.out -v 'RS=;;' '{ print NR ":[" $0 "]" }'
    // (exit 0) -> "1:[a]\n2:[b\xff]\n", EMPTY stderr.  The pre-fix C (at
    // 345f907, MAX_UTF_BYTES = 4 refills) had read the trailing 0xFF into
    // the window before the record-1 separator match ended; the pop-back
    // then popped it and failed: through C's SIGNED char the byte reads
    // -1 == EOF, which glibc's ungetc rejects (b.c:929-930) ->
    // FATAL("unable to ungetc '\377'") exit 2 before any record was
    // delivered.  Since commit 77c8ffa7 the refill depth is
    // awk_mb_cur_max == 1 under LC_ALL=C: the 0xFF is not read ahead of
    // the match, so nothing pops it back; it stays on the stream and
    // becomes record 2's content (a 0xFF record byte BEFORE the separator
    // was always fine — "record 1 of '\xffa;;b' is "[<ff>a]"").
    // Byte-identical Rust binary output (stdout, empty stderr, exit 0).
    // stdin: b'a;;b\xff'
    let dir = TempDir::new("z34_rs_regex_ff_popback_fatal");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"-v", b"RS=;;", b"{ print NR \":[\" $0 \"]\" }"], b"a;;b\xff", None, None);
    assert_case("z34_rs_regex_ff_popback_fatal", 0, b"1:[a]\x0a2:[b\xff]\x0a", &want_err, &out);
}

#[test]
fn z35_rs_regex_crlf() {
    // C-verified at 345f907 (regex RS="\r\n" — awk -v escape processing
    // turns the argv text \r\n into the 2-byte CRLF separator, so
    // readrec's `*rs && rs[1]` regexp branch and fnematch run; LC_ALL=C):
    //   printf 'a\r\nb\r\nc' | a.out -v 'RS=\r\n' '{ print NR ":[" $0 "] len=" length($0) }'
    // (exit 0) -> "1:[a] len=1\n2:[b] len=1\n3:[c] len=1\n" — CRLF
    // records split classically; the EOF-without-separator record "c" is
    // clean (no \r or \n residue).  And:
    //   printf 'a\rXb\r\nc' | a.out -v 'RS=\r\n' '{ print NR ":[" $0 "]" }'
    // (exit 0) -> "1:[a\rXb]\n2:[c]\n" — a lone \r (or \n) inside record
    // content is NOT a separator: it is plain content and survives the
    // pop-back byte-for-byte (the push-back of "Xb" preserves the \r).
    // stdin: b'a\r\nb\r\nc' then b'a\rXb\r\nc'
    let dir = TempDir::new("z35_rs_regex_crlf");
    let out = run_awk(dir.path(), &[b"-v", b"RS=\\r\\n", b"{ print NR \":[\" $0 \"] len=\" length($0) }"], b"a\r\nb\r\nc", None, None);
    assert_case("z35_rs_regex_crlf", 0, b"1:[a] len=1\x0a2:[b] len=1\x0a3:[c] len=1\x0a", b"", &out);
    let out = run_awk(dir.path(), &[b"-v", b"RS=\\r\\n", b"{ print NR \":[\" $0 \"]\" }"], b"a\rXb\r\nc", None, None);
    assert_case("z35_rs_regex_crlf_lone_cr", 0, b"1:[a\rXb]\x0a2:[c]\x0a", b"", &out);
}

#[test]
fn z36_rs_regex_dollar_anchor_eof() {
    // C-verified at 345f907 (regex RS="x$" — 2 chars, so the fnematch
    // path; "$" can only match against the implicit end, i.e. the NUL
    // the refill stores at EOF, b.c:876; LC_ALL=C):
    //   printf 'axbxc' | a.out -v 'RS=x$' '{ print NR ":[" $0 "]" }'
    // (exit 0) -> "1:[axbxc]\n" — no "x" is followed by the end of the
    // stream while more input exists, so no separator is ever found and
    // the whole stream is the single EOF-without-separator record.  And:
    //   printf 'axbx' | a.out -v 'RS=x$' '{ print NR ":[" $0 "]" }'
    // (exit 0) -> "1:[axb]\n" — the trailing "x" DOES match "x$" against
    // the EOF NUL and is consumed as the separator (the "don't count $"
    // patlen decrement on the c==0 final-state visit, b.c:896); no empty
    // trailing record is emitted.
    // stdin: b'axbxc' then b'axbx'
    let dir = TempDir::new("z36_rs_regex_dollar_anchor_eof");
    let out = run_awk(dir.path(), &[b"-v", b"RS=x$", b"{ print NR \":[\" $0 \"]\" }"], b"axbxc", None, None);
    assert_case("z36_rs_regex_dollar_anchor_eof_no_split", 0, b"1:[axbxc]\x0a", b"", &out);
    let out = run_awk(dir.path(), &[b"-v", b"RS=x$", b"{ print NR \":[\" $0 \"]\" }"], b"axbx", None, None);
    assert_case("z36_rs_regex_dollar_anchor_eof_tail_sep", 0, b"1:[axb]\x0a", b"", &out);
}

#[test]
fn z37_rs_regex_dollar_anchor_nul_end() {
    // RE-CAPTURED at bundle head ae724691 (regex RS="x$", LC_ALL=C,
    // /tmp/chorus/awkbuild-ae724691/a.out):
    //   printf 'axb\0cxd' | a.out -v 'RS=x$' '{ print NR ":" length($0) ":" $0 }'
    // (exit 0) -> "1:3:axb\n2:3:cxd\n" — the real NUL data byte provides
    // the implicit end that "$" matches against (it is stored in the
    // window exactly like the EOF NUL), so record 1 is cut right after
    // "axb" and the NUL-as-separator is consumed.  Under the pre-fix C
    // (345f907, 4-byte refills) the "cxd" tail had already been read into
    // the window when the match ended and was then lost (the NUL cannot
    // be pushed back; record loss was byte-identical on both sides).
    // Since commit 77c8ffa7 the refill depth is awk_mb_cur_max == 1 under
    // LC_ALL=C, so the "cxd" tail is still on the stream after record 1:
    // the trailing "x" matches "x$" against the EOF NUL and record 2
    // "cxd" is delivered as a clean second record.  Byte-identical Rust
    // binary output.
    // stdin: b'axb\x00cxd'
    let dir = TempDir::new("z37_rs_regex_dollar_anchor_nul_end");
    let out = run_awk(dir.path(), &[b"-v", b"RS=x$", b"{ print NR \":\" length($0) \":\" $0 }"], b"axb\x00cxd", None, None);
    assert_case("z37_rs_regex_dollar_anchor_nul_end", 0, b"1:3:axb\x0a2:3:cxd\x0a", b"", &out);
}

#[test]
fn z37b_rs_regex_uaf_repro_across_8192_boundary() {
    // The EXACT repro of commit 77c8ffa7 ("fix for fnematch use-after-free
    // bug resulting from adjbuf invalidating the pointers to buf", FIXES
    // Mar 10 2024):
    //   printf "%8192s\n" | tr " " "=" | a.out 'BEGIN{RS="th[^h]+"}{}'
    // At the pre-fix commit (908be9c, awk version 20231228) the C ABORTS
    // on this input: fnematch's adjbuf passes pbptr == NULL (b.c:871-873),
    // so when realloc MOVES the record buffer the C cursors i/j/k dangle
    // into the freed block and the next refill write corrupts the heap
    // (verified: glibc "malloc(): mismatching next->prev_size", exit 134,
    // /tmp/chorus/awkbuild-908be9c/a.out).  Head C re-anchors the cursors
    // after a moving adjbuf (b.c:874-888) and works.  RE-CAPTURED at
    // bundle head ae724691 (/tmp/chorus/awkbuild-ae724691/a.out, LC_ALL=C):
    //   (8192 '=' + '\n') | a.out 'BEGIN{RS="th[^h]+"}{n++;
    //       print NR ":" length($0)}END{print "end",n}'
    // (exit 0) -> "1:8193\nend 1\n" — the separator never matches, so the
    // whole 8193-byte input is the single EOF-without-separator record;
    // the scan crosses the 8192-byte initial buffer (recsize), growing and
    // relocating the window mid-scan.  Byte-identical Rust binary output
    // (the mirror's usize offsets were always relocation-safe).
    // stdin: b'='*8192 + b'\n'
    let dir = TempDir::new("z37b_rs_regex_uaf_repro");
    let mut content: Vec<u8> = Vec::new();
    content.extend(std::iter::repeat_n(b'=', 8192));
    content.push(b'\n');
    let out = run_awk(
        dir.path(),
        &[b"BEGIN{RS=\"th[^h]+\"}{n++; print NR \":\" length($0)}END{print \"end\", n}"],
        &content,
        None,
        None,
    );
    assert_case("z37b_rs_regex_uaf_repro", 0, b"1:8193\x0aend 1\x0a", b"", &out);
}

#[test]
fn z38_rs_regex_big_origin_walk_then_reuse() {
    // C-verified at 345f907 (regex RS=";;", LC_ALL=C; input = 5000 'x' +
    // ";;m1;;m2;;tail" = 5011 bytes, BELOW the ~8180-byte fnematch heap
    // bug threshold so the expectation is C-anchorable):
    //   (5000 x + ";;m1;;m2;;tail") | a.out -v 'RS=;;' \
    //       '{ print NR ":" length($0) ":" substr($0,1,3) ":" substr($0,4998,3) }'
    // (exit 0) -> "1:5000:xxx:xxx\n2:2:m1:\n3:2:m2:\n4:4:tai:\n" —
    // fnematch walks 5000 dead origins (no ';' can start the separator
    // before offset 5000), buffering the whole record, then matches at
    // the end and pushes the 11-byte over-read tail "m1;;m2;;tail" back
    // onto the stream byte-for-byte; the following calls re-read it as
    // the clean small records m1 / m2 / tail (window reuse across record
    // sizes: no byte loss, no separator residue, record boundaries and
    // lengths exact).
    // stdin: b'x'*5000 + b';;m1;;m2;;tail'
    let dir = TempDir::new("z38_rs_regex_big_origin_walk_then_reuse");
    let mut content: Vec<u8> = Vec::new();
    content.extend(std::iter::repeat_n(b'x', 5000));
    content.extend_from_slice(b";;m1;;m2;;tail");
    let out = run_awk(dir.path(), &[b"-v", b"RS=;;", b"{ print NR \":\" length($0) \":\" substr($0,1,3) \":\" substr($0,4998,3) }"], &content, None, None);
    assert_case("z38_rs_regex_big_origin_walk_then_reuse", 0, b"1:5000:xxx:xxx\x0a2:2:m1:\x0a3:2:m2:\x0a4:4:tai:\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// gsub null-match (empty-match) fix with unicode chars — run.c commit
// 53a653bb ("arnold's fix for gsub null match bug with unicode chars").
//
// The commit changes ONLY the empty-match branch of gsub (run.c:2508-2516):
// after a null-length match the scan pointer advances by one full utf-8
// sequence (`charlen = u8_nextlen(t); while (charlen-- > 0) *pb++ = *t++;`)
// instead of one raw byte (`*pb++ = *t++;`).  For pure-ASCII targets the two
// are identical (u8_nextlen == 1), so every discriminating test below drives
// multi-byte utf-8 (2-byte Latin, 2-byte Cyrillic, 3-byte CJK, 4-byte
// astral/emoji) through a null-matching pattern (//, /x*/, /a*/, ...).  On
// the PARENT commit each of those cases splits the multi-byte character: the
// replacement is inserted again between the character's bytes and the count
// is inflated by one per split byte (verified empirically against a scratch
// build of the parent behavior: e.g. `gsub(//, "-")` on "aéxé" printed
// "7 -a-\xc3-\xa9-x-\xc3-\xa9-" and returns 7; at this commit it prints
// "5 -a-é-x-é-" and returns 5).
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view at exactly commit 53a653bb
// (/tmp/chorus/awkbuild-53a653/a.out, built 2026-09-05 with the repo
// makefile from the worktree
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view checked out at
// 53a653b) on the identical input; the Rust binary reproduces them
// byte-for-byte (differential sweep of all 17 scenarios in this section, 0
// disagreements; 15 of them produce DIFFERENT output on the parent commit's
// gsub).  Runs executed with LC_ALL=C from an empty scratch dir, argv0
// normalized, exit 0 for every case.

#[test]
fn w01_gsub_null_e() {
    // C-verified at 53a653bb:
    //   printf 'é\n' | a.out '{ n = gsub(//, "-"); print n, $0 }'
    // (exit 0) → "2 -é-\n" — null matches at the string start and at the
    // end only: the empty match before é copies the WHOLE 2-byte sequence
    // c3 a9 forward (parent: "3 -\xc3-\xa9-\n", replacement inserted
    // between the bytes of é).
    // stdin: b'\xc3\xa9\n'
    let dir = TempDir::new("w01_gsub_null_e");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(//, \"-\"); print n, $0 }"], b"\xc3\xa9\x0a", None, None);
    assert_case("w01_gsub_null_e", 0, b"2 -\xc3\xa9-\x0a", b"", &out);
}

#[test]
fn w02_gsub_null_cyrillic() {
    // C-verified at 53a653bb:
    //   printf 'Сейчас\n' | a.out '{ n = gsub(//, "-"); print n, $0 }'
    // (exit 0) → "7 -С-е-й-ч-а-с-\n" — six 2-byte Cyrillic runes stay
    // intact with one replacement per character boundary (parent: 13 with
    // every rune split, e.g. С as d0 2d a1).
    // stdin: b'\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("w02_gsub_null_cyrillic");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(//, \"-\"); print n, $0 }"], b"\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("w02_gsub_null_cyrillic", 0, b"7 -\xd0\xa1-\xd0\xb5-\xd0\xb9-\xd1\x87-\xd0\xb0-\xd1\x81-\x0a", b"", &out);
}

#[test]
fn w03_gsub_null_mixed_ascii_utf() {
    // C-verified at 53a653bb:
    //   printf 'aéxé\n' | a.out '{ n = gsub(//, "-"); print n, $0 }'
    // (exit 0) → "5 -a-é-x-é-\n" — ASCII runes interleaved with 2-byte é
    // (parent: "7 -a-\xc3-\xa9-x-\xc3-\xa9-\n", n=7).
    // stdin: b'a\xc3\xa9x\xc3\xa9\n'
    let dir = TempDir::new("w03_gsub_null_mixed");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(//, \"-\"); print n, $0 }"], b"a\xc3\xa9x\xc3\xa9\x0a", None, None);
    assert_case("w03_gsub_null_mixed", 0, b"5 -a-\xc3\xa9-x-\xc3\xa9-\x0a", b"", &out);
}

#[test]
fn w04_gsub_null_emoji_astral() {
    // C-verified at 53a653bb:
    //   printf '😀\n' | a.out '{ n = gsub(//, "-"); print n, $0 }'
    // (exit 0) → "2 -😀-\n" — the 4-byte astral rune f0 9f 98 80 is copied
    // whole (parent: "5 -\xf0-\x9f-\x98-\x80-\n", n=5: four split bytes).
    // stdin: b'\xf0\x9f\x98\x80\n'
    let dir = TempDir::new("w04_gsub_null_emoji");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(//, \"-\"); print n, $0 }"], b"\xf0\x9f\x98\x80\x0a", None, None);
    assert_case("w04_gsub_null_emoji", 0, b"2 -\xf0\x9f\x98\x80-\x0a", b"", &out);
}

#[test]
fn w05_gsub_null_ascii_control() {
    // C-verified at 53a653bb:
    //   printf 'aaa\n' | a.out '{ n = gsub(//, "-"); print n, $0 }'
    // (exit 0) → "4 -a-a-a-\n" — pure-ASCII control case: u8_nextlen == 1
    // so this commit is a no-op; output identical at the parent commit
    // (regression guard for the ASCII path, deliberately NOT a
    // discriminator).
    // stdin: b'aaa\n'
    let dir = TempDir::new("w05_gsub_null_ascii");
    let out = run_awk(dir.path(), &[b"{ n = gsub(//, \"-\"); print n, $0 }"], b"aaa\x0a", None, None);
    assert_case("w05_gsub_null_ascii", 0, b"4 -a-a-a-\x0a", b"", &out);
}

#[test]
fn w06_gsub_star_null_between_runes() {
    // C-verified at 53a653bb:
    //   printf 'aé\n' | a.out '{ n = gsub(/x*/, "-"); print n, $0 }'
    // (exit 0) → "3 -a-é-\n" — x* null-matches at the start and between
    // runes (parent: "4 -a-\xc3-\xa9-\n", n=4: é split by an extra
    // insertion between c3 and a9).
    // stdin: b'a\xc3\xa9\n'
    let dir = TempDir::new("w06_gsub_star_null_between");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(/x*/, \"-\"); print n, $0 }"], b"a\xc3\xa9\x0a", None, None);
    assert_case("w06_gsub_star_null_between", 0, b"3 -a-\xc3\xa9-\x0a", b"", &out);
}

#[test]
fn w07_gsub_star_e() {
    // C-verified at 53a653bb:
    //   printf 'é\n' | a.out '{ n = gsub(/x*/, "-"); print n, $0 }'
    // (exit 0) → "2 -é-\n" (parent: "3 -\xc3-\xa9-\n").
    // stdin: b'\xc3\xa9\n'
    let dir = TempDir::new("w07_gsub_star_e");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(/x*/, \"-\"); print n, $0 }"], b"\xc3\xa9\x0a", None, None);
    assert_case("w07_gsub_star_e", 0, b"2 -\xc3\xa9-\x0a", b"", &out);
}

#[test]
fn w08_gsub_astar_mflag_utf() {
    // C-verified at 53a653bb:
    //   printf 'aé\n' | a.out '{ n = gsub(/a*/, "-"); print n, $0 }'
    // (exit 0) → "2 -é-\n" — 'a' matches NON-empty (mflag=1, suppresses the
    // following empty replacement at é), then the empty match after the
    // non-empty one still has to copy the whole é forward in the
    // empty-match branch (parent: "3 -\xc3-\xa9-\n": mflag=0 re-armed after
    // the byte copy, so the split continuation byte gets replaced too).
    // stdin: b'a\xc3\xa9\n'
    let dir = TempDir::new("w08_gsub_astar_mflag");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(/a*/, \"-\"); print n, $0 }"], b"a\xc3\xa9\x0a", None, None);
    assert_case("w08_gsub_astar_mflag", 0, b"2 -\xc3\xa9-\x0a", b"", &out);
}

#[test]
fn w09_gsub_null_multibyte_repl() {
    // C-verified at 53a653bb:
    //   printf 'é\n' | a.out '{ n = gsub(//, "β", $0); print n, $0 }'
    // (exit 0) → "2 βéβ\n" — multi-byte replacement inserted at the null
    // matches before/after é (parent: "3 β\xc3β\xa9β\n": n=3 because the
    // β replacement is also inserted between é's lead byte c3 and its
    // continuation byte a9, corrupting the rune; new bytes are
    // authoritative and captured below).
    // stdin: b'\xc3\xa9\n'
    let dir = TempDir::new("w09_gsub_null_utf_repl");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(//, \"\xce\xb2\", $0); print n, $0 }"], b"\xc3\xa9\x0a", None, None);
    assert_case("w09_gsub_null_utf_repl", 0, b"2 \xce\xb2\xc3\xa9\xce\xb2\x0a", b"", &out);
}

#[test]
fn w10_gsub_null_cjk_3byte() {
    // C-verified at 53a653bb:
    //   printf '日本語\n' | a.out '{ n = gsub(//, "-"); print n, $0 }'
    // (exit 0) → "4 -日-本-語-\n" — three 3-byte CJK runes stay intact
    // (parent: "10 -\xe6-\x97-\xa5-\xe6-\x9c-\xac-\xe8-\xaa-\x9e-\n").
    // stdin: b'\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e\n'
    let dir = TempDir::new("w10_gsub_null_cjk");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(//, \"-\"); print n, $0 }"], b"\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e\x0a", None, None);
    assert_case("w10_gsub_null_cjk", 0, b"4 -\xe6\x97\xa5-\xe6\x9c\xac-\xe8\xaa\x9e-\x0a", b"", &out);
}

#[test]
fn w11_gsub_null_astral_mix() {
    // C-verified at 53a653bb:
    //   printf 'a😀bé\n' | a.out '{ n = gsub(//, "-"); print n, $0 }'
    // (exit 0) → "5 -a-😀-b-é-\n" — 4-byte astral plus 2-byte é interleaved
    // with ASCII (parent: "9 -a-\xf0-\x9f-\x98-\x80-b-\xc3-\xa9-\n").
    // stdin: b'a\xf0\x9f\x98\x80b\xc3\xa9\n'
    let dir = TempDir::new("w11_gsub_null_astral_mix");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(//, \"-\"); print n, $0 }"], b"a\xf0\x9f\x98\x80b\xc3\xa9\x0a", None, None);
    assert_case("w11_gsub_null_astral_mix", 0, b"5 -a-\xf0\x9f\x98\x80-b-\xc3\xa9-\x0a", b"", &out);
}

#[test]
fn w12_gsub_null_third_arg() {
    // C-verified at 53a653bb:
    //   printf 'αβγА\n' | a.out '{ s = $0; n = gsub(//, "-", s); print n, s }'
    // (exit 0) → "5 -α-β-γ-А-\n" — Greek 2-byte runes plus Cyrillic А via
    // the explicit third-argument target variable (parent: 9 with every
    // rune split, e.g. α as ce 2d b1).
    // stdin: b'\xce\xb1\xce\xb2\xce\xb3\xd0\x90\n'
    let dir = TempDir::new("w12_gsub_null_third_arg");
    let out = run_awk_u8(dir.path(), &[b"{ s = $0; n = gsub(//, \"-\", s); print n, s }"], b"\xce\xb1\xce\xb2\xce\xb3\xd0\x90\x0a", None, None);
    assert_case("w12_gsub_null_third_arg", 0, b"5 -\xce\xb1-\xce\xb2-\xce\xb3-\xd0\x90-\x0a", b"", &out);
}

#[test]
fn w13_gsub_null_multirecord() {
    // C-verified at 53a653bb:
    //   printf 'é\naaa\nСейчас\n' | a.out '{ n = gsub(//, "-"); print n, $0 }'
    // (exit 0) →
    //   "2 -é-\n4 -a-a-a-\n7 -С-е-й-ч-а-с-\n" — the fix applies per record;
    //   the ASCII record is the unchanged control (parent: record 1 = 3
    //   split, record 2 identical, record 3 = 13 split).
    // stdin: b'\xc3\xa9\naaa\n\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\n'
    let dir = TempDir::new("w13_gsub_null_multirecord");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(//, \"-\"); print n, $0 }"], b"\xc3\xa9\x0aaaa\x0a\xd0\xa1\xd0\xb5\xd0\xb9\xd1\x87\xd0\xb0\xd1\x81\x0a", None, None);
    assert_case("w13_gsub_null_multirecord", 0, b"2 -\xc3\xa9-\x0a4 -a-a-a-\x0a7 -\xd0\xa1-\xd0\xb5-\xd0\xb9-\xd1\x87-\xd0\xb0-\xd1\x81-\x0a", b"", &out);
}

#[test]
fn w14_gsub_null_empty_repl() {
    // C-verified at 53a653bb:
    //   printf 'é\n' | a.out '{ n = gsub(//, "", $0); print n, "[" $0 "]" }'
    // (exit 0) → "2 [é]\n" — an EMPTY replacement still counts each null
    // match and must not advance mid-character (parent: "3 [é]\n" with the
    // é intact but one extra phantom null match inside the rune).
    // stdin: b'\xc3\xa9\n'
    let dir = TempDir::new("w14_gsub_null_empty_repl");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(//, \"\", $0); print n, \"[\" $0 \"]\" }"], b"\xc3\xa9\x0a", None, None);
    assert_case("w14_gsub_null_empty_repl", 0, b"2 [\xc3\xa9]\x0a", b"", &out);
}

#[test]
fn w15_gsub_star_cyrillic_only() {
    // C-verified at 53a653bb:
    //   printf 'абв\n' | a.out '{ n = gsub(/x*/, "-", $0); print n, $0 }'
    // (exit 0) → "4 -а-б-в-\n" — x* (never matches a non-empty x) on an
    // all-Cyrillic target: one replacement per rune boundary plus the end
    // (parent: "7 -\xd0-\xb0-\xd0-\xb1-\xd0-\xb2-\n").
    // stdin: b'\xd0\xb0\xd0\xb1\xd0\xb2\n'
    let dir = TempDir::new("w15_gsub_star_cyr");
    let out = run_awk_u8(dir.path(), &[b"{ n = gsub(/x*/, \"-\", $0); print n, $0 }"], b"\xd0\xb0\xd0\xb1\xd0\xb2\x0a", None, None);
    assert_case("w15_gsub_star_cyr", 0, b"4 -\xd0\xb0-\xd0\xb1-\xd0\xb2-\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// fnematch multibyte-regime relocation goldens — commit 77c8ffa7 ("fix for
// fnematch use-after-free bug resulting from adjbuf invalidating the pointers
// to buf", Mar 10 2024, in this bundle): fnematch's refill depth is the
// process global awk_mb_cur_max (6 under LC_ALL=C.utf8, 1 under C) instead of
// the old constant MAX_UTF_BYTES (4), and after a MOVING adjbuf the C
// re-anchors its i/j/k/patbeg cursors.  The z33/z34/z37/z37b cases above pin
// the single-byte regime (LC_ALL=C, awk_mb_cur_max == 1).  The vectors below
// pin the MULTIBYTE regime (run_awk_u8, awk_mb_cur_max == 6 — 6-byte refill
// bursts, rune-wise RS scanning, buffer relocation on records past the
// ~8192-byte initial window): RE-CAPTURED at bundle head ae724691 against the
// C reference binary built from the per-unit view
// (/tmp/chorus/awkbuild-ae724691/a.out, awk version 20240311, LC_ALL=C.utf8):
// stdout, stderr and exit code byte-identical to the Rust binary on all three.

#[test]
fn z39a_u8_multibyte_rs_relocation_no_match_eof_record() {
    // ('א' * 12000 + '\n' = 36001 bytes; regex RS="אב" NEVER occurs, so the
    // whole stream is ONE EOF-without-separator record and the rune scan
    // walks 12001 origins past the initial 8192-byte window, relocating the
    // buffer mid-scan; the trailing '\n' survives as record content).
    //   a.out -v 'RS=אב' '{ print NR ":" length($0) } END { print "end " NR }'
    // (exit 0) -> "1:12001\nend 1\n" — length($0) counts utf-8 sequences.
    // stdin: ('\u{5d0}' * 12000 utf-8) + '\n'
    let dir = TempDir::new("z39a_u8_multibyte_rs_reloc");
    let mut content: Vec<u8> = Vec::new();
    content.extend("א".repeat(12000).into_bytes());
    content.push(b'\n');
    let out = run_awk_u8(
        dir.path(),
        &[b"-v", "RS=אב".as_bytes(), b"{ print NR \":\" length($0) } END { print \"end \" NR }"],
        &content,
        None,
        None,
    );
    assert_case("z39a_u8_multibyte_rs_reloc", 0, b"1:12001\x0aend 1\x0a", b"", &out);
}

#[test]
fn z39b_u8_multibyte_rs_separators_across_relocation() {
    // ('א'*3000) + 'אב' + ('א'*3000) + 'אב' + ('ג'*50) + '\n': each 3000-rune
    // (9000-byte) segment crosses the 8192-byte window, so the second
    // separator match is found AFTER a buffer relocation with patbeg recorded
    // before it; the over-read bytes are popped back cleanly (no byte loss,
    // no separator residue; the trailing EOF record keeps its '\n').
    //   a.out -v 'RS=אב' '{ print NR ":" length($0) } END { print "end " NR }'
    // (exit 0) -> "1:3000\n2:3000\n3:51\nend 3\n"
    let dir = TempDir::new("z39b_u8_multibyte_rs_seps");
    let mut content: Vec<u8> = Vec::new();
    content.extend("א".repeat(3000).into_bytes());
    content.extend_from_slice("אב".as_bytes());
    content.extend("א".repeat(3000).into_bytes());
    content.extend_from_slice("אב".as_bytes());
    content.extend("ג".repeat(50).into_bytes());
    content.push(b'\n');
    let out = run_awk_u8(
        dir.path(),
        &[b"-v", "RS=אב".as_bytes(), b"{ print NR \":\" length($0) } END { print \"end \" NR }"],
        &content,
        None,
        None,
    );
    assert_case("z39b_u8_multibyte_rs_seps", 0, b"1:3000\x0a2:3000\x0a3:51\x0aend 3\x0a", b"", &out);
}

#[test]
fn z39c_u8_multibyte_refill_ascii_repro() {
    // The 77c8ffa7 repro SHAPE under the multibyte regime: regex RS="ab"
    // over 8192 '=' + '\n' (the record crosses the initial window while the
    // refill bursts are 6 bytes each).  (exit 0) -> "1:8193\nend 1\n".
    // stdin: b'='*8192 + b'\n'
    let dir = TempDir::new("z39c_u8_multibyte_refill_ascii");
    let mut content: Vec<u8> = Vec::new();
    content.extend(std::iter::repeat_n(b'=', 8192));
    content.push(b'\n');
    let out = run_awk_u8(
        dir.path(),
        &[b"-v", b"RS=ab", b"{ print NR \":\" length($0) } END { print \"end \" NR }"],
        &content,
        None,
        None,
    );
    assert_case("z39c_u8_multibyte_refill_ascii", 0, b"1:8193\x0aend 1\x0a", b"", &out);
}
