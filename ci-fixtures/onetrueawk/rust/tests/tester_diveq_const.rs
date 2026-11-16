// Durable integration tests for the `awk` binary (crate `awk`) pinning the
// "Fix 46 /= 7 bugaboo." delta (commit 5b97860d9e7a6cb619ba796e1522c9e5df8b2c5a,
// run.c only, function `assign`, run.c:1531-1597).
//
// THE COMMIT: two lines added at the top of the DIVEQ arm of assign() (before
// the existing `yf == 0` division-by-zero check, run.c:1570-1571):
//     if ((x->tval & CON) != 0)
//         FATAL("non-constant required for left side of /=");
// Constants in awk programs are interned cells carrying the CON flag (lex.c
// setsymtab with CON|NUM for numbers, CON|STR|DONTFREE for string literals).
// Before this commit `46 /= 7` silently stored the quotient INTO the interned
// constant cell (verified on the parent build awkbuild-0eeec23: exit 0, no
// diagnostic) and continued; now it is a fatal error.  Only the DIVEQ arm
// gained the CON test.
//
// WHY CONSTANTS CAN REACH DIVEQ BUT NOT THE OTHER COMPOUND OPS (grammar):
// the lexer never emits a DIVEQ token — `/=` is lexed as '/' then '=' (lex.c
// case '/': RET('/')).  awkgram.y therefore has a SPECIAL production
// `term '/' ASGNOP term { $$ = op2(DIVEQ, $1, $4); }` (awkgram.y:360) whose
// left side is any TERM — a numeric or string constant included.  The other
// compound-assignment statements require `var ASGNOP pattern` (awkgram.y:200,
// 222), so `46 += 1` etc. never reach assign(): they are compile-time
// "syntax error ... illegal statement" diagnostics.  The CON check in the
// DIVEQ arm is thus the interpreter's backstop for the one operator whose
// grammar admits a non-variable left operand.
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built AT THIS UNIT'S HEAD from the per-unit C view
// (/home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view -> copied to
// /tmp/chorus/awkbuild-5b97860, built 2026-09-05 with the repo makefile:
// bison -d + cc -O2) on the identical input with LC_ALL=C from an empty
// scratch dir: stdout, stderr and exit code were then diffed byte-for-byte
// against the Rust binary (target/debug/awk) on a 24-program differential
// sweep (argv0 in messages normalized to %BIN%): 0 disagreements.  FATAL
// messages print `{argv0}: {msg}\n source line number {N}\n` and exit 2;
// a preceding `print` on stdout is flushed before the diagnostic.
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

fn run_awk(dir: &Path, args: &[&[u8]], stdin: &[u8]) -> Output {
    use std::os::unix::ffi::OsStringExt;
    let mut cmd = Command::new(bin());
    cmd.current_dir(dir)
        .env("LC_ALL", "C")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for a in args {
        cmd.arg(std::ffi::OsString::from_vec(a.to_vec()));
    }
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

const CON_FATAL: &[u8] = b"%BIN%: non-constant required for left side of /=\x0a source line number 1\x0a";

// --- The new CON check: a numeric constant on the left of /= is fatal -----

#[test]
fn diveq_num_const_fatal() {
    // C-verified: awk 'BEGIN { 46 /= 7 }'   (C exit 2)
    // 46 is an interned CON|NUM cell; the new check must fatal BEFORE the
    // division is stored into the constant cell.
    let dir = TempDir::new("dq_num_const_fatal");
    let out = run_awk(dir.path(), &[b"BEGIN { 46 /= 7 }"], b"");
    assert_case("diveq_num_const_fatal", 2, b"", &subst_bin(CON_FATAL), &out);
}

#[test]
fn diveq_num_const_no_spaces() {
    // C-verified: awk 'BEGIN{46/=7}'   (C exit 2, same diagnostic)
    let dir = TempDir::new("dq_num_const_no_spaces");
    let out = run_awk(dir.path(), &[b"BEGIN{46/=7}"], b"");
    assert_case("diveq_num_const_no_spaces", 2, b"", &subst_bin(CON_FATAL), &out);
}

#[test]
fn diveq_const_after_print_flushes_stdout() {
    // C-verified: awk 'BEGIN { print 1; 46 /= 7 }'   (C exit 2, stdout "1\n")
    // FATAL flushes awk's buffered stdout first: the earlier print survives.
    let dir = TempDir::new("dq_const_after_print");
    let out = run_awk(dir.path(), &[b"BEGIN { print 1; 46 /= 7 }"], b"");
    assert_case(
        "diveq_const_after_print_flushes_stdout",
        2,
        b"1\x0a",
        &subst_bin(CON_FATAL),
        &out,
    );
}

#[test]
fn diveq_nothing_runs_after_fatal() {
    // C-verified: awk 'BEGIN { 46 /= 7; print "after" }'   (C exit 2)
    // the statement after the fatal must never execute.
    let dir = TempDir::new("dq_nothing_after_fatal");
    let out = run_awk(dir.path(), &[b"BEGIN { 46 /= 7; print \x22after\x22 }"], b"");
    assert_case("diveq_nothing_runs_after_fatal", 2, b"", &subst_bin(CON_FATAL), &out);
}

#[test]
fn diveq_const_zero_fatal_is_con_not_zero() {
    // C-verified: awk 'BEGIN { 46 /= 0 }'   (C exit 2)
    // ORDER pin: the CON check precedes the div-by-zero check in the C
    // (run.c:1570-1571), so a CONSTANT divided by zero reports the
    // non-constant message, NOT "division by zero in /=".
    let dir = TempDir::new("dq_const_zero");
    let out = run_awk(dir.path(), &[b"BEGIN { 46 /= 0 }"], b"");
    assert_case(
        "diveq_const_zero_fatal_is_con_not_zero",
        2,
        b"",
        &subst_bin(CON_FATAL),
        &out,
    );
}

#[test]
fn diveq_str_const_fatal() {
    // C-verified: awk 'BEGIN { "s" /= 2 }'   (C exit 2)
    // string literals are interned CON|STR|DONTFREE cells — the CON test
    // fires for them too (no earlier parse/type error in the C).
    let dir = TempDir::new("dq_str_const_fatal");
    let out = run_awk(dir.path(), &[b"BEGIN { \x22s\x22 /= 2 }"], b"");
    assert_case("diveq_str_const_fatal", 2, b"", &subst_bin(CON_FATAL), &out);
}

#[test]
fn diveq_str_const_zero_fatal_is_con_not_zero() {
    // C-verified: awk 'BEGIN { "s" /= 0 }'   (C exit 2)
    // CON check first again: string constant with zero divisor.
    let dir = TempDir::new("dq_str_const_zero");
    let out = run_awk(dir.path(), &[b"BEGIN { \x22s\x22 /= 0 }"], b"");
    assert_case(
        "diveq_str_const_zero_fatal_is_con_not_zero",
        2,
        b"",
        &subst_bin(CON_FATAL),
        &out,
    );
}

#[test]
fn diveq_multiline_reports_line_2() {
    // C-verified: awk $'BEGIN {\n  46 /= 7\n}'   (C exit 2)
    // the fatal context reports the actual source line of the /=-statement.
    let dir = TempDir::new("dq_multiline");
    let out = run_awk(dir.path(), &[b"BEGIN {\x0a  46 /= 7\x0a}"], b"");
    assert_case(
        "diveq_multiline_reports_line_2",
        2,
        b"",
        &subst_bin(
            b"%BIN%: non-constant required for left side of /=\x0a source line number 2\x0a",
        ),
        &out,
    );
}

#[test]
fn diveq_in_function_body_fatal() {
    // C-verified: awk 'function f() { 46 /= 7 } BEGIN { f() }'   (C exit 2)
    // the CON check also fires when the /=-statement sits in a function body.
    let dir = TempDir::new("dq_in_function");
    let out = run_awk(
        dir.path(),
        &[b"function f() { 46 /= 7 } BEGIN { f() }"],
        b"",
    );
    assert_case("diveq_in_function_body_fatal", 2, b"", &subst_bin(CON_FATAL), &out);
}

// --- Unchanged behavior: variable / field / array-element left sides ------

#[test]
fn diveq_var_still_works() {
    // C-verified: awk 'BEGIN { x = 46; x /= 7; print x }'   (C exit 0)
    // a plain variable is not CON: division proceeds, prints CONVFMT %.6g.
    let dir = TempDir::new("dq_var_ok");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 46; x /= 7; print x }"], b"");
    assert_case("diveq_var_still_works", 0, b"6.57143\x0a", b"", &out);
}

#[test]
fn diveq_var_chain_works() {
    // C-verified: awk 'BEGIN { x = 46; x /= 7; x /= 2; print x }' (C exit 0)
    let dir = TempDir::new("dq_var_chain");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 46; x /= 7; x /= 2; print x }"], b"");
    assert_case("diveq_var_chain_works", 0, b"3.28571\x0a", b"", &out);
}

#[test]
fn diveq_var_zero_still_div_zero_fatal() {
    // C-verified: awk 'BEGIN { x = 1; x /= 0 }'   (C exit 2)
    // REGRESSION pin: for a NON-constant left side the div-by-zero check
    // still fires with its own message (the CON test must not preempt it).
    let dir = TempDir::new("dq_var_zero");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 1; x /= 0 }"], b"");
    assert_case(
        "diveq_var_zero_still_div_zero_fatal",
        2,
        b"",
        &subst_bin(b"%BIN%: division by zero in /=\x0a source line number 1\x0a"),
        &out,
    );
}

#[test]
fn diveq_array_element_works() {
    // C-verified: awk 'BEGIN { a[1] = 46; a[1] /= 7; print a[1] }' (C exit 0)
    let dir = TempDir::new("dq_array_elem");
    let out = run_awk(dir.path(), &[b"BEGIN { a[1] = 46; a[1] /= 7; print a[1] }"], b"");
    assert_case("diveq_array_element_works", 0, b"6.57143\x0a", b"", &out);
}

#[test]
fn diveq_field_works() {
    // C-verified: echo 8 | awk '{ $1 /= 2; print }'   (C exit 0, stdout "4\n")
    // fields are FLD cells, never CON: unchanged behavior on record input.
    let dir = TempDir::new("dq_field");
    let out = run_awk(dir.path(), &[b"{ $1 /= 2; print }"], b"8\x0a");
    assert_case("diveq_field_works", 0, b"4\x0a", b"", &out);
}

#[test]
fn diveq_loop_var_works() {
    // C-verified: awk 'BEGIN { for (i=0;i<3;i++) { i /= 1 } }'   (C exit 0)
    let dir = TempDir::new("dq_loop_var");
    let out = run_awk(dir.path(), &[b"BEGIN { for (i=0;i<3;i++) { i /= 1 } }"], b"");
    assert_case("diveq_loop_var_works", 0, b"", b"", &out);
}

#[test]
fn diveq_small_frac_prints_convfmt() {
    // C-verified: awk 'BEGIN { x = 1; x /= 3; print x }'   (C exit 0)
    let dir = TempDir::new("dq_small_frac");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 1; x /= 3; print x }"], b"");
    assert_case("diveq_small_frac_prints_convfmt", 0, b"0.333333\x0a", b"", &out);
}

#[test]
fn plain_division_untouched() {
    // C-verified: awk 'BEGIN { y = 46 / 7; print y }'   (C exit 0)
    let dir = TempDir::new("dq_plain_div");
    let out = run_awk(dir.path(), &[b"BEGIN { y = 46 / 7; print y }"], b"");
    assert_case("plain_division_untouched", 0, b"6.57143\x0a", b"", &out);
}

// --- Other compound ops on constants: compile-time syntax errors at this
// --- commit (grammar requires `var` on the left, awkgram.y:200/222; the
// --- DIVEQ-only grammar exception at awkgram.y:360 is what lets constants
// --- reach assign() for /= only).  Pinned so the DIVEQ-only scope of the
// --- CON check can never silently widen.

#[test]
fn addeq_const_is_parse_error_not_runtime() {
    // C-verified: awk 'BEGIN { 46 += 1; print 46 }'   (C exit 2)
    let dir = TempDir::new("dq_addeq_const");
    let out = run_awk(dir.path(), &[b"BEGIN { 46 += 1; print 46 }"], b"");
    assert_case(
        "addeq_const_is_parse_error_not_runtime",
        2,
        b"",
        &subst_bin(
            b"%BIN%: syntax error at source line 1\x0a context is\x0a\tBEGIN { 46 >>>  += <<< \x0a%BIN%: illegal statement at source line 1\x0a%BIN%: illegal statement at source line 1\x0a",
        ),
        &out,
    );
}

#[test]
fn subeq_const_is_parse_error() {
    // C-verified: awk 'BEGIN { 46 -= 5; print 46 }'   (C exit 2)
    let dir = TempDir::new("dq_subeq_const");
    let out = run_awk(dir.path(), &[b"BEGIN { 46 -= 5; print 46 }"], b"");
    assert_case(
        "subeq_const_is_parse_error",
        2,
        b"",
        &subst_bin(
            b"%BIN%: syntax error at source line 1\x0a context is\x0a\tBEGIN { 46 >>>  -= <<< \x0a%BIN%: illegal statement at source line 1\x0a%BIN%: illegal statement at source line 1\x0a",
        ),
        &out,
    );
}

#[test]
fn multeq_const_is_parse_error() {
    // C-verified: awk 'BEGIN { 46 *= 2; print 46 }'   (C exit 2)
    let dir = TempDir::new("dq_multeq_const");
    let out = run_awk(dir.path(), &[b"BEGIN { 46 *= 2; print 46 }"], b"");
    assert_case(
        "multeq_const_is_parse_error",
        2,
        b"",
        &subst_bin(
            b"%BIN%: syntax error at source line 1\x0a context is\x0a\tBEGIN { 46 >>>  *= <<< \x0a%BIN%: illegal statement at source line 1\x0a%BIN%: illegal statement at source line 1\x0a",
        ),
        &out,
    );
}

#[test]
fn modeq_const_is_parse_error() {
    // C-verified: awk 'BEGIN { 46 %= 2; print 46 }'   (C exit 2)
    let dir = TempDir::new("dq_modeq_const");
    let out = run_awk(dir.path(), &[b"BEGIN { 46 %= 2; print 46 }"], b"");
    assert_case(
        "modeq_const_is_parse_error",
        2,
        b"",
        &subst_bin(
            b"%BIN%: syntax error at source line 1\x0a context is\x0a\tBEGIN { 46 >>>  %= <<< \x0a%BIN%: illegal statement at source line 1\x0a%BIN%: illegal statement at source line 1\x0a",
        ),
        &out,
    );
}

#[test]
fn poweq_const_is_parse_error() {
    // C-verified: awk 'BEGIN { 46 ^= 2; print 46 }'   (C exit 2)
    let dir = TempDir::new("dq_poweq_const");
    let out = run_awk(dir.path(), &[b"BEGIN { 46 ^= 2; print 46 }"], b"");
    assert_case(
        "poweq_const_is_parse_error",
        2,
        b"",
        &subst_bin(
            b"%BIN%: syntax error at source line 1\x0a context is\x0a\tBEGIN { 46 >>>  ^= <<< \x0a%BIN%: illegal statement at source line 1\x0a%BIN%: illegal statement at source line 1\x0a",
        ),
        &out,
    );
}

#[test]
fn assign_const_is_parse_error() {
    // C-verified: awk 'BEGIN { 46 = 1; print 46 }'   (C exit 2)
    // ordinary ASSIGN to a constant is a parse error too (its grammar
    // production also requires an lvalue) — the untouched n==ASSIGN branch
    // of assign() is unreachable for constants.
    let dir = TempDir::new("dq_assign_const");
    let out = run_awk(dir.path(), &[b"BEGIN { 46 = 1; print 46 }"], b"");
    assert_case(
        "assign_const_is_parse_error",
        2,
        b"",
        &subst_bin(
            b"%BIN%: syntax error at source line 1\x0a context is\x0a\tBEGIN { 46 >>>  = <<<  1; print 46 }\x0a%BIN%: illegal statement at source line 1\x0a",
        ),
        &out,
    );
}
