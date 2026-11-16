// Durable integration tests for the `awk` binary (crate `awk`) pinning the
// a212ffa41ce5f ("fix error line number mismatch") lineno semantics of the
// lexer: unput() no longer decrements lineno for a pushed-back '\n' and yylex's
// '#' arm no longer compensates with a lineno++ hack.  Net fixed behaviour:
// unput never touches lineno; every physical newline is counted exactly once
// when it is re-read as the NL token; a '\\'-continuation newline is counted by
// the backslash arm; an EOF-ended comment never counts.
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built AT THIS COMMIT from the per-unit C view (/tmp/chorus/
// awk-head/a.out = C@a212ffa4, the capture unit's view HEAD, whose main.c:25
// read "version 20250107"; the view HEAD has since advanced to 0eeec23
// ("adjust version date: 20250116", which prints "awk version 20250116" but
// touches only that literal — no golden byte below moves) from an
// empty scratch dir under LC_ALL=C on the identical argv/stdin/file input, and
// diffed byte-for-byte against the Rust binary invoked with the SAME argv0:
// stdout, stderr and exit code match on all 13 cases (0 disagreements).  The C
// stderr prints its own argv0 (cmdname), so the captured bytes carry the
// marker %BIN% in argv0 position and subst_bin() substitutes the real Rust
// binary path at runtime.  DISCRIMINATOR CHECK: 10 of the 13 cases were also
// run against the PRE-FIX C reference (parent 91f35d25, rebuilt as /tmp/chorus/
// awkbuild-91f35d25/a.out, whose lex.c retains unput's '\n' lineno-- at lex.c
// 623 and the '#'-case lineno++ hack at lex.c 222): probe_a 4->5, probe_c 1->3,
// probe_d 1->3, probe_e 1->3, probe_f 2->3, probe_j 2->5, probe_k 1->2, probe_l 2->3
// (fixed-vs-pre-fix source-line shift); probes G/H/I are behaviour pins with no
// post-comment error to expose the pre-fix count (both Cs exit 0 silently);
// probe_b is the T.misc regression pin (both Cs report line 2).  A lexer that
// regressed to the pre-fix pushback accounting fails probes A/C/D/E/F/J/K/L
// immediately.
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

fn run_awk(
    dir: &Path,
    args: &[&[u8]],
    stdin: &[u8],
    stdout_redir: Option<&Path>,
    stderr_redir: Option<&Path>,
) -> Output {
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
    if let Some(p) = stdout_redir {
        cmd.stdout(Stdio::from(std::fs::File::create(p).unwrap()));
    }
    if let Some(p) = stderr_redir {
        cmd.stderr(Stdio::from(std::fs::File::create(p).unwrap()));
    }
    let mut child = cmd.spawn().unwrap();
    // The awk child can exit before the parent writes stdin (immediate
    // syntax-error/usage exits never read stdin), closing its read end and
    // raising EPIPE here.  The child's real status/stdout/stderr are still
    // captured by wait_with_output and asserted by the caller, so dropping
    // a broken pipe cannot mask a failure — only a scheduler race.
    if let Some(mut si) = child.stdin.take() {
        if let Err(e) = si.write_all(stdin) {
            if e.kind() != std::io::ErrorKind::BrokenPipe {
                panic!("writing awk stdin: {e}");
            }
        }
    }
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

fn subst_bin(template: &[u8]) -> Vec<u8> {
    let marker = b"%BIN%";
    let mut out = Vec::new();
    let mut i = 0;
    while i < template.len() {
        if template[i..].starts_with(marker) {
            out.extend_from_slice(bin().as_bytes());
            i += marker.len();
        } else {
            out.push(template[i]);
            i += 1;
        }
    }
    out
}

#[test]
fn probe_a() {
    // T.misc probe (a) verbatim: a '\\'-continuated BEGIN action followed by extra closing braces.
    // Pre-fix C (parent 91f35d25, lex.c unput decremented lineno on '\n'): 'extra } at source line 4';
    // fixed C reports line 5 (T.misc grep updated 4 -> 5).
    let dir = TempDir::new("probe_a");
    let out = run_awk(dir.path(), &[b"BEGIN \\\x0a\x09{\x0a\x09\x09print \"hello, world\"\x0a\x09}\x0a}}}"], b"", None, None);
    let want_err = subst_bin(b"%BIN%: extra } at source line 5\x0a context is\x0a\x09 >>> } <<< \x0a%BIN%: syntax error at source line 5\x0a\x093 extra }'s\x0a%BIN%: bailing out at source line 5\x0a");
    assert_case("probe_a", 2, b"", &want_err, &out);
}

#[test]
fn probe_b() {
    // T.misc probe (b) verbatim: 'if ()' must be reported at source line 2.  Regression pin added by
    // this commit (both the pre-fix and the fixed C report line 2 for this parser error; the probe
    // pins the committed value byte-for-byte incl. the two 'illegal statement' recovery lines).
    let dir = TempDir::new("probe_b");
    let out = run_awk(dir.path(), &[b"BEGIN {\x0a\x09if () {\x0a\x09\x09print \"foo\"\x0a\x09}\x0a}"], b"", None, None);
    let want_err = subst_bin(b"%BIN%: syntax error at source line 2\x0a context is\x0a\x09\x09if >>>  () <<< \x0a%BIN%: illegal statement at source line 2\x0a%BIN%: illegal statement at source line 2\x0a");
    assert_case("probe_b", 2, b"", &want_err, &out);
}

#[test]
fn probe_c_number_nl_pushback() {
    // 'x=1\ny=2\n)\n': the NUMBER scans of 1 and 2 consume and push back (unput) their trailing
    // newlines; the re-read NL tokens count each physical newline exactly once.  Pre-fix C:
    // 'extra ) at source line 1'; fixed C: line 3.
    let dir = TempDir::new("probe_c_number_nl_pushback");
    let out = run_awk(dir.path(), &[b"x=1\x0ay=2\x0a)\x0a"], b"", None, None);
    let want_err = subst_bin(b"%BIN%: extra ) at source line 3\x0a context is\x0a\x09 >>> ) <<< \x0a%BIN%: syntax error at source line 3\x0a\x09extra )\x0a%BIN%: bailing out at source line 3\x0a");
    assert_case("probe_c_number_nl_pushback", 2, b"", &want_err, &out);
}

#[test]
fn probe_d_word_nl_pushback() {
    // 'BEGIN { x = 1 }\ny\n)\n': the WORD scan of y terminates on and pushes back its newline.
    // Pre-fix C: line 1; fixed C: line 3.
    let dir = TempDir::new("probe_d_word_nl_pushback");
    let out = run_awk(dir.path(), &[b"BEGIN { x = 1 }\x0ay\x0a)\x0a"], b"", None, None);
    let want_err = subst_bin(b"%BIN%: extra ) at source line 3\x0a context is\x0a\x09 >>> ) <<< \x0a%BIN%: syntax error at source line 3\x0a\x09extra )\x0a%BIN%: bailing out at source line 3\x0a");
    assert_case("probe_d_word_nl_pushback", 2, b"", &want_err, &out);
}

#[test]
fn probe_e_comment_then_word() {
    // '# c1\nx\n)\n': '#'-comment line (its terminator is unput and re-read as NL) followed by a word
    // line then an extra ')'.  Pre-fix C: line 1; fixed C: line 3.
    let dir = TempDir::new("probe_e_comment_then_word");
    let out = run_awk(dir.path(), &[b"# c1\x0ax\x0a)\x0a"], b"", None, None);
    let want_err = subst_bin(b"%BIN%: extra ) at source line 3\x0a context is\x0a\x09 >>> ) <<< \x0a%BIN%: syntax error at source line 3\x0a\x09extra )\x0a%BIN%: bailing out at source line 3\x0a");
    assert_case("probe_e_comment_then_word", 2, b"", &want_err, &out);
}

#[test]
fn probe_f_comment_then_number() {
    // '# c\nx=1\n)\n': comment line + number-terminator line + error.  Pre-fix C: line 2; fixed C: line 3.
    let dir = TempDir::new("probe_f_comment_then_number");
    let out = run_awk(dir.path(), &[b"# c\x0ax=1\x0a)\x0a"], b"", None, None);
    let want_err = subst_bin(b"%BIN%: extra ) at source line 3\x0a context is\x0a\x09 >>> ) <<< \x0a%BIN%: syntax error at source line 3\x0a\x09extra )\x0a%BIN%: bailing out at source line 3\x0a");
    assert_case("probe_f_comment_then_number", 2, b"", &want_err, &out);
}

#[test]
fn probe_g_eof_ended_comment() {
    // EOF-ended comment '# no newline' as the whole program: the comment scan hits c==0, pushes 0 back
    // and no NL token is ever counted; no error follows.  exit 0, stdout/stderr empty.
    let dir = TempDir::new("probe_g_eof_ended_comment");
    let out = run_awk(dir.path(), &[b"# no newline"], b"", None, None);
    assert_case("probe_g_eof_ended_comment", 0, b"", b"", &out);
}

#[test]
fn probe_h_eof_comment_after_prog() {
    // Valid program whose LAST line is an EOF-terminated '# ...' comment: comment never counts a line
    // (no re-read NL) and lexing just ends.  stdout '1', exit 0.
    let dir = TempDir::new("probe_h_eof_comment_after_prog");
    let out = run_awk(dir.path(), &[b"BEGIN { print 1 }\x0a# trailing comment"], b"", None, None);
    assert_case("probe_h_eof_comment_after_prog", 0, b"1\x0a", b"", &out);
}

#[test]
fn probe_i_comment_then_prog_ok() {
    // A newline-ended comment followed by a valid program: the comment's newline is re-read as the NL
    // token (counted once) and parsing proceeds normally.  stdout '2', exit 0.
    let dir = TempDir::new("probe_i_comment_then_prog_ok");
    let out = run_awk(dir.path(), &[b"# c\x0aBEGIN { print 2 }\x0a"], b"", None, None);
    assert_case("probe_i_comment_then_prog_ok", 0, b"2\x0a", b"", &out);
}

#[test]
fn probe_j_comment_cont_mix() {
    // Mix of both fixed paths: '#'-comment line (comment pushback path), then a '\\'-continuation
    // (the backslash arm counts that newline) plus number/word token terminators, then an extra ')'.
    // Pre-fix C: line 2; fixed C: line 5.
    let dir = TempDir::new("probe_j_comment_cont_mix");
    let out = run_awk(dir.path(), &[b"# c1\x0ax = 1 + \\\x0a  2\x0ay = 3\x0a)\x0a"], b"", None, None);
    let want_err = subst_bin(b"%BIN%: extra ) at source line 5\x0a context is\x0a\x09 >>> ) <<< \x0a%BIN%: syntax error at source line 5\x0a\x09extra )\x0a%BIN%: bailing out at source line 5\x0a");
    assert_case("probe_j_comment_cont_mix", 2, b"", &want_err, &out);
}

#[test]
fn probe_k_regexpr_nl_pushback() {
    // regexpr() runs across a newline inside an unterminated regex: SYNTAX 'newline in regular
    // expression', then unput('\n') (the regexpr pushback path) and the re-read NL; the extra ')'
    // follows.  Pre-fix C: line 1; fixed C: line 2.
    let dir = TempDir::new("probe_k_regexpr_nl_pushback");
    let out = run_awk(dir.path(), &[b"y ~ /ab\x0a)\x0a"], b"", None, None);
    let want_err = subst_bin(b"%BIN%: newline in regular expression ab... at source line 1\x0a context is\x0a\x09y ~ /ab >>> \x0a <<< \x0a%BIN%: extra ) at source line 2\x0a%BIN%: syntax error at source line 2\x0a\x09extra )\x0a");
    assert_case("probe_k_regexpr_nl_pushback", 2, b"", &want_err, &out);
}

#[test]
fn probe_l_cont_after_code() {
    // '\\'-continuation inside a running program (backslash arm consumes+counts the newline), then an
    // extra ')' on the following line.  Pre-fix C: line 2; fixed C: line 3.
    let dir = TempDir::new("probe_l_cont_after_code");
    let out = run_awk(dir.path(), &[b"BEGIN { print \\\x0a 1 }\x0a)\x0a"], b"", None, None);
    let want_err = subst_bin(b"%BIN%: extra ) at source line 3\x0a context is\x0a\x09 >>> ) <<< \x0a%BIN%: syntax error at source line 3\x0a\x09extra )\x0a%BIN%: bailing out at source line 3\x0a");
    assert_case("probe_l_cont_after_code", 2, b"", &want_err, &out);
}

#[test]
fn probe_m_dashf_csv_runtime_warn() {
    // awk -f p.awk --csv with file bytes '{ print $1\n  FS = ","\n}\n': the runtime FS/CSV warning
    // context 'source line number 2' — the y19 shape.  C@a212ffa4 reports line 2 because every
    // physical newline is now counted exactly once (pre-fix C reported line 0: the parse ended with
    // lineno decremented by the unput hack).  Also re-captured independently in tests/tester_csv.rs
    // y19 at this commit.
    let dir = TempDir::new("probe_m_dashf_csv_runtime_warn");
    write_files(dir.path(), &[("p.awk", b"{ print $1\x0a  FS = \",\"\x0a}\x0a")]);
    let out = run_awk(dir.path(), &[b"--csv", b"-f", b"p.awk"], b"a,b\x0ac,d\x0a", None, None);
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a input record number 1, file \x0a source line number 2\x0a%BIN%: danger: don't set FS when --csv is in effect\x0a input record number 2, file \x0a source line number 2\x0a");
    assert_case("probe_m_dashf_csv_runtime_warn", 0, b"a\x0ac\x0a", &want_err, &out);
}
