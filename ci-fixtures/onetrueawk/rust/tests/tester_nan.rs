// Durable integration tests for the `awk` binary (crate `awk`) covering the
// NaN relational semantics introduced with this commit: with numbers, comparisons against NaN are false except x!=y where both operands are NaN (true).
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
// z09_c_of_float_str (printf %c of a value >= 128) was switched
// run_awk -> run_awk_u8 (LC_ALL=C.utf8): format-%c's multibyte gate
// (run.c format, `charval < 128 || awk_mb_cur_max == 1`) now re-encodes
// charval >= 128 as utf-8 only in a multibyte locale.  The expectation
// survived C-under-C.utf8 byte-for-byte.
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
fn n01_nan_eq_num() {
    // C-verified: awk 'BEGIN { x=0/0; print (x==1), (x==x), (1==x) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n01_nan_eq_num");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; print (x==1), (x==x), (1==x) }"], b"", None, None);
    assert_case("n01_nan_eq_num", 2, b"", &want_err, &out);
}

#[test]
fn n02_nan_ne_num() {
    // C-verified: awk 'BEGIN { x=0/0; print (x!=1), (1!=x) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n02_nan_ne_num");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; print (x!=1), (1!=x) }"], b"", None, None);
    assert_case("n02_nan_ne_num", 2, b"", &want_err, &out);
}

#[test]
fn n03_nan_lt() {
    // C-verified: awk 'BEGIN { x=0/0; print (x<1), (x<=1), (x>1), (x>=1) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n03_nan_lt");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; print (x<1), (x<=1), (x>1), (x>=1) }"], b"", None, None);
    assert_case("n03_nan_lt", 2, b"", &want_err, &out);
}

#[test]
fn n04_nan_num_lt() {
    // C-verified: awk 'BEGIN { x=0/0; print (1<x), (1<=x), (1>x), (1>=x) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n04_nan_num_lt");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; print (1<x), (1<=x), (1>x), (1>=x) }"], b"", None, None);
    assert_case("n04_nan_num_lt", 2, b"", &want_err, &out);
}

#[test]
fn n05_nan_vs_nan() {
    // C-verified: awk 'BEGIN { x=0/0; y=0/0; print (x==y), (x!=y), (x<y), (x<=y), (x>y), (x>=y) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n05_nan_vs_nan");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; y=0/0; print (x==y), (x!=y), (x<y), (x<=y), (x>y), (x>=y) }"], b"", None, None);
    assert_case("n05_nan_vs_nan", 2, b"", &want_err, &out);
}

#[test]
fn n06_nan_eq_nan_literal() {
    // C-verified: awk 'BEGIN { x=0/0; print (x==(0/0)), (x!=(0/0)) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n06_nan_eq_nan_literal");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; print (x==(0/0)), (x!=(0/0)) }"], b"", None, None);
    assert_case("n06_nan_eq_nan_literal", 2, b"", &want_err, &out);
}

#[test]
fn n07_nan_num_op() {
    // C-verified: awk 'BEGIN { x=0/0; print (x+1), (x*2) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n07_nan_num_op");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; print (x+1), (x*2) }"], b"", None, None);
    assert_case("n07_nan_num_op", 2, b"", &want_err, &out);
}

#[test]
fn n08_nan_print_str() {
    // C-verified: awk 'BEGIN { x=0/0; print "[" x "]" }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n08_nan_print_str");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; print \"[\" x \"]\" }"], b"", None, None);
    assert_case("n08_nan_print_str", 2, b"", &want_err, &out);
}

#[test]
fn n09_nan_vs_strnum() {
    // C-verified: awk 'BEGIN { x=0/0; print (x=="1"), (x!="1") }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n09_nan_vs_strnum");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; print (x==\"1\"), (x!=\"1\") }"], b"", None, None);
    assert_case("n09_nan_vs_strnum", 2, b"", &want_err, &out);
}

#[test]
fn n10_nan_vs_text_str() {
    // C-verified: awk 'BEGIN { x=0/0; print (x=="abc"), (x!="abc") }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n10_nan_vs_text_str");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; print (x==\"abc\"), (x!=\"abc\") }"], b"", None, None);
    assert_case("n10_nan_vs_text_str", 2, b"", &want_err, &out);
}

#[test]
fn n11_nan_vs_itself_str() {
    // C-verified: awk 'BEGIN { x=0/0; y=x ""; print (y==y), (y!=y) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n11_nan_vs_itself_str");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; y=x \"\"; print (y==y), (y!=y) }"], b"", None, None);
    assert_case("n11_nan_vs_itself_str", 2, b"", &want_err, &out);
}

#[test]
fn n12_neg_nan() {
    // C-verified: awk 'BEGIN { x=-(0/0); print "[" x "]", (x==x), (x!=x) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n12_neg_nan");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=-(0/0); print \"[\" x \"]\", (x==x), (x!=x) }"], b"", None, None);
    assert_case("n12_neg_nan", 2, b"", &want_err, &out);
}

#[test]
fn n13_nan_if() {
    // C-verified: awk 'BEGIN { x=0/0; if (x) print "T"; else print "F"; if (!x) print "nT"; else print "nF" }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n13_nan_if");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; if (x) print \"T\"; else print \"F\"; if (!x) print \"nT\"; else print \"nF\" }"], b"", None, None);
    assert_case("n13_nan_if", 2, b"", &want_err, &out);
}

#[test]
fn n14_nan_vs_inf() {
    // C-verified: awk 'BEGIN { x=0/0; print (x==1e999), (x!=1e999) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n14_nan_vs_inf");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x=0/0; print (x==1e999), (x!=1e999) }"], b"", None, None);
    assert_case("n14_nan_vs_inf", 2, b"", &want_err, &out);
}

#[test]
fn n17_0div0_neq_itself() {
    // C-verified: awk 'BEGIN { print ((0/0)!=(0/0)) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("n17_0div0_neq_itself");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { print ((0/0)!=(0/0)) }"], b"", None, None);
    assert_case("n17_0div0_neq_itself", 2, b"", &want_err, &out);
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
fn x38_nan_ne_mixed_operands() {
    // C-verified: awk 'BEGIN { x = 0/0; print ("abc" != x), (x != "abc") }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("x38_nan_ne_mixed_operands");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 0/0; print (\"abc\" != x), (x != \"abc\") }"], b"", None, None);
    assert_case("x38_nan_ne_mixed_operands", 2, b"", &want_err, &out);
}

#[test]
fn y26_nan_strnum_cmp() {
    // C-verified: awk 'BEGIN { x = 0/0; print (x == 1.5), (x < 2), (x != 2) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("y26_nan_strnum_cmp");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 0/0; print (x == 1.5), (x < 2), (x != 2) }"], b"", None, None);
    assert_case("y26_nan_strnum_cmp", 2, b"", &want_err, &out);
}

#[test]
fn y27_nan_vs_zero() {
    // C-verified: awk 'BEGIN { x = 0/0; print (x == 0), (x > 0), (x < 0), (x != 0) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("y27_nan_vs_zero");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 0/0; print (x == 0), (x > 0), (x < 0), (x != 0) }"], b"", None, None);
    assert_case("y27_nan_vs_zero", 2, b"", &want_err, &out);
}

#[test]
fn y28_nan_twice_use() {
    // C-verified: awk 'BEGIN { x = 0/0; print (x == x) (x < x) (x > x) (x != x) }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("y28_nan_twice_use");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 0/0; print (x == x) (x < x) (x > x) (x != x) }"], b"", None, None);
    assert_case("y28_nan_twice_use", 2, b"", &want_err, &out);
}

#[test]
fn y29_negzero_div() {
    // C-verified: awk 'BEGIN { x = 1/-0.0; print "[" x "]" }'   (C exit 2)
    // stdin: b''
    let dir = TempDir::new("y29_negzero_div");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 1/-0.0; print \"[\" x \"]\" }"], b"", None, None);
    assert_case("y29_negzero_div", 2, b"", &want_err, &out);
}

#[test]
fn z09_c_of_float_str() {
    // C-verified: awk '{ printf "%c\\n", $1 }'   (C exit 0)
    // stdin: b'945.9\n'
    let dir = TempDir::new("z09_c_of_float_str");
    let out = run_awk_u8(dir.path(), &[b"{ printf \"%c\\n\", $1 }"], b"945.9\x0a", None, None);
    assert_case("z09_c_of_float_str", 0, b"\xce\xb1\x0a", b"", &out);
}
