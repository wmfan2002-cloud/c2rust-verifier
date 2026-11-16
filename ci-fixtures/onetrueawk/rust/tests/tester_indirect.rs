// Durable integration tests for the `awk` binary (crate `awk`) pinning the
// indirect-field-spec semantic delta of one-true-awk commit f494dcaba37b
// ("Fix indirect field specification with non-numeric string eg. $(\"foo\").
// This is not illegal."), C run.c `Cell *indirect(Node **a, int n)`
// (run.c:956-972 post-fix).
//
// THE C DELTA: pre-fix, after `m = (int) getfval(x)` the C contained
//
//     if (m == 0 && !is_number(s = getsval(x), NULL))    /* suspicion! */
//         FATAL("illegal field $(%s), name \"%s\"", s, x->nval);
//
// i.e. a NON-NUMERIC string field spec (`$("foo")`, `$"foo"`, `$("")`,
// `$(v)` with v a non-numeric string) died with "illegal field $(foo), ..."
// even though getfval had already resolved it to the number 0.  The fix
// DELETED that block (run.c only, 4 lines; the testdir/T.errmsg
// expected-error case `illegal field $(foo)` / `BEGIN { print $"foo" }` was
// removed too): a non-numeric string spec is now legal and, exactly like the
// numeric spec 0, resolves to `fieldadr(0)` == `$0` (the whole record).  A
// numeric-string spec still resolves to that field number ("2" -> $2, "12x"
// -> $12 via the strtod-style prefix conversion), and a spec whose numeric
// value is > INT_MAX (numeric literal, numeric string, huge literal) still
// FATALs "trying to access out of range field ..." (the freebsd guard above
// the cast, run.c:964-965, is untouched).
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (worktree
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view checked out at
// exactly f494dcaba37b; scratch build /tmp/chorus/awkbuild-f494dca/a.out via
// the repo `makefile`, `awk version 20250104`, built 2026-09-05) on the
// identical input under LC_ALL=C from an empty scratch dir: stdout, stderr
// and exit code must match byte-for-byte.  The PARENT-commit build
// (/tmp/chorus/awkbuild-parent/a.out, cd89968ef5b, same version string)
// FATALs "illegal field $(foo), name \"foo \"" (exit 2) on the non-numeric
// cases (in01-in05, in13) — demonstrating the regression exists pre-fix —
// while the f494dcaba build prints $0/empty line and exits 0; the
// > INT_MAX / negative FATALs (in08-in11) and the numeric-string resolutions
// (in06/in07/in12) are byte-identical at BOTH commits.  The Rust binary was
// diffed against the C reference on every probe below (15/15 agree:
// stdout + stderr byte-for-byte after argv0 normalization, exit codes
// equal); the C bytes are embedded as the expectations, with the binary path
// normalized to %BIN% (subst_bin) exactly as in the sibling tester files.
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
            "chorus-awk-indirect-{}-{}-{}",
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

/// Run the Rust binary on `prog` (given as an argument, like the C probes)
/// with `stdin` as the record source, under LC_ALL=C from an empty scratch
/// dir (the same shape the C reference probes used).
fn run_awk(dir: &Path, prog: &[u8], stdin: &[u8]) -> Output {
    use std::os::unix::ffi::OsStringExt;
    let mut cmd = Command::new(bin());
    cmd.current_dir(dir)
        .env("LC_ALL", "C")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    cmd.arg(std::ffi::OsString::from_vec(prog.to_vec()));
    let mut child = cmd.spawn().unwrap();
    child.stdin.as_mut().unwrap().write_all(stdin).unwrap();
    child.wait_with_output().unwrap()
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

/// The exact testdir/T.errmsg case REMOVED by this commit: `BEGIN { print
/// $"foo" }` no longer dies with "illegal field $(foo)"; the non-numeric
/// spec resolves to $0, which is still empty in BEGIN, so awk prints one
/// empty line and exits 0.  (Parent commit cd89968: FATAL
/// "illegal field $(foo), name \"foo \"", exit 2.)
#[test]
fn in01_bang_quote_foo_in_begin_prints_empty_record() {
    let dir = TempDir::new("in01");
    let out = run_awk(dir.path(), b"BEGIN { print $\x22foo\x22 }", b"");
    assert_case("in01_bang_quote_foo_in_begin_prints_empty_record", 0, b"\n", b"", &out);
}

/// Parenthesized form of the same spec: `BEGIN { print $("foo") }` also
/// prints one empty line, exit 0.
#[test]
fn in02_paren_string_foo_in_begin_prints_empty_record() {
    let dir = TempDir::new("in02");
    let out = run_awk(dir.path(), b"BEGIN { print $(\x22foo\x22) }", b"");
    assert_case("in02_paren_string_foo_in_begin_prints_empty_record", 0, b"\n", b"", &out);
}

/// On a real record a non-numeric string spec resolves to `fieldadr(0)` ==
/// `$0`: `{ print $("foo") }` over "hello world" prints the WHOLE record.
#[test]
fn in03_paren_string_foo_prints_whole_record() {
    let dir = TempDir::new("in03");
    let out = run_awk(dir.path(), b"{ print $(\x22foo\x22) }", b"hello world\n");
    assert_case("in03_paren_string_foo_prints_whole_record", 0, b"hello world\n", b"", &out);
}

/// Same via the `$"foo"` shorthand in a per-record rule.
#[test]
fn in04_bang_quote_foo_prints_whole_record() {
    let dir = TempDir::new("in04");
    let out = run_awk(dir.path(), b"{ print $\x22foo\x22 }", b"hello world\n");
    assert_case("in04_bang_quote_foo_prints_whole_record", 0, b"hello world\n", b"", &out);
}

/// An EMPTY string spec (also m == 0 && non-numeric, so pre-fix this was an
/// "illegal field $(), name \" \"" FATAL) likewise resolves to $0.
#[test]
fn in05_empty_string_spec_prints_whole_record() {
    let dir = TempDir::new("in05");
    let out = run_awk(dir.path(), b"{ print $(\x22\x22) }", b"hello world\n");
    assert_case("in05_empty_string_spec_prints_whole_record", 0, b"hello world\n", b"", &out);
}

/// The numeric-string spec "0" still resolves to field 0 ($0, whole record)
/// and "2" to $2 — unchanged by the commit, kept as the non-numeric
/// counterpart regression guard.
#[test]
fn in06_zero_and_two_numeric_strings_resolve_to_fields() {
    let dir = TempDir::new("in06");
    let out = run_awk(dir.path(), b"{ print $(\x220\x22); print $(\x222\x22) }", b"aa bb cc\n");
    assert_case(
        "in06_zero_and_two_numeric_strings_resolve_to_fields",
        0,
        b"aa bb cc\nbb\n",
        b"",
        &out,
    );
}

/// Plain numeric-string field access ("1" -> $1) still works.
#[test]
fn in07_numeric_string_one_resolves_to_field_one() {
    let dir = TempDir::new("in07");
    let out = run_awk(dir.path(), b"{ print $(\x221\x22) }", b"aa bb cc\n");
    assert_case("in07_numeric_string_one_resolves_to_field_one", 0, b"aa\n", b"", &out);
}

/// The > INT_MAX guard still fires for a huge NUMERIC LITERAL spec (the
/// freebsd guard above the cast is untouched by this commit): FATAL
/// "trying to access out of range field 2147483648", exit 2.
#[test]
fn in08_literal_over_int_max_still_fatals() {
    let dir = TempDir::new("in08");
    let out = run_awk(dir.path(), b"BEGIN { print $(2147483648) }", b"");
    let want_err = subst_bin(
        b"%BIN%: trying to access out of range field 2147483648\n source line number 1\n",
    );
    assert_case("in08_literal_over_int_max_still_fatals", 2, b"", &want_err, &out);
}

/// ... and for a huge NUMERIC STRING spec too ("2147483648" converts via
/// getfval/is_valid_number to 2147483648.0 > INT_MAX).  Note the C quirk
/// pinned byte-for-byte: the message prints the STRING cell's name, which
/// carries the symtab trailing space — "field 2147483648 \n" (the literal
/// case above has no trailing space).
#[test]
fn in09_numeric_string_over_int_max_still_fatals() {
    let dir = TempDir::new("in09");
    let out = run_awk(dir.path(), b"BEGIN { print $(\x222147483648\x22) }", b"");
    let want_err = subst_bin(
        b"%BIN%: trying to access out of range field 2147483648 \n source line number 1\n",
    );
    assert_case("in09_numeric_string_over_int_max_still_fatals", 2, b"", &want_err, &out);
}

/// The adjacent negative guard (fieldadr's `n < 0` FATAL) is untouched:
/// `$(-1)` on the first record dies with
/// "trying to access out of range field -1", exit 2.
#[test]
fn in10_negative_spec_still_fatals() {
    let dir = TempDir::new("in10");
    let out = run_awk(dir.path(), b"{ print $(-1) }", b"aa\n");
    let want_err = subst_bin(
        b"%BIN%: trying to access out of range field -1\n input record number 1, file \n source line number 1\n",
    );
    assert_case("in10_negative_spec_still_fatals", 2, b"", &want_err, &out);
}

/// A far-out huge literal (1e29, printed via the constant cell's name) also
/// still hits the > INT_MAX FATAL.
#[test]
fn in11_huge_literal_still_fatals() {
    let dir = TempDir::new("in11");
    let out = run_awk(dir.path(), b"BEGIN { print $(100000000000000000000000000000) }", b"");
    let want_err = subst_bin(
        b"%BIN%: trying to access out of range field 100000000000000000000000000000\n source line number 1\n",
    );
    assert_case("in11_huge_literal_still_fatals", 2, b"", &want_err, &out);
}

/// A numeric string with trailing garbage ("12x") converts through the
/// strtod-style prefix parse to 12 (m == 12 != 0, so even the REMOVED
/// m==0 check never applied) — $12 of the 15-field record prints "12".
/// Pins that the remaining numeric conversion path is unchanged.
#[test]
fn in12_trailing_garbage_numeric_string_resolves_to_field() {
    let dir = TempDir::new("in12");
    let out = run_awk(
        dir.path(),
        b"{ print $(\x2212x\x22) }",
        b"1 2 3 4 5 6 7 8 9 10 11 12 13 14 15\n",
    );
    assert_case("in12_trailing_garbage_numeric_string_resolves_to_field", 0, b"12\n", b"", &out);
}

/// The variable form of the delta: a non-numeric STRING VARIABLE spec
/// (`s = "foo"; $(s)`) is legal too and resolves to $0 (empty in BEGIN →
/// one empty line, exit 0).  Parent commit FATALed with
/// "illegal field $(foo), name \"s\"".
#[test]
fn in13_variable_non_numeric_spec_in_begin_prints_empty_record() {
    let dir = TempDir::new("in13");
    let out = run_awk(dir.path(), b"BEGIN { s = \x22foo\x22; print $(s) }", b"");
    assert_case("in13_variable_non_numeric_spec_in_begin_prints_empty_record", 0, b"\n", b"", &out);
}

/// Fractional numeric spec truncates toward zero as before: `$(2.9)` → $2.
#[test]
fn in14_fractional_spec_truncates_to_field() {
    let dir = TempDir::new("in14");
    let out = run_awk(dir.path(), b"{ print $(2.9) }", b"aa bb cc\n");
    assert_case("in14_fractional_spec_truncates_to_field", 0, b"bb\n", b"", &out);
}

/// Negative FRACTIONAL spec: (int)(-0.5) truncates toward zero to 0, so
/// `$(-0.5)` is a field-0 spec like `$("foo")` — the whole record prints.
/// (Included to pin the cast semantics on the same m==0 path the commit
/// legalized; -1.0 and below still hit the fieldadr negative FATAL, in10.)
#[test]
fn in15_negative_fractional_spec_is_field_zero() {
    let dir = TempDir::new("in15");
    let out = run_awk(dir.path(), b"{ print $(-0.5) }", b"aa bb cc\n");
    assert_case("in15_negative_fractional_spec_is_field_zero", 0, b"aa bb cc\n", b"", &out);
}
