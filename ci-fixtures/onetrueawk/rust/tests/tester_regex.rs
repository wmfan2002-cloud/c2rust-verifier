// Durable integration tests for the `awk` binary (crate `awk`).
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary /tmp/chorus/awkbuild/a.out (built 2026-09-04) on the
// identical input.  That binary is a pre-577a67cc one-true-awk build (awk
// version 20211208) whose regexpr() retains the owned yylval.s =
// tostring(buf) copy — i.e. it exhibits the fixed behavior of the C at every
// unit mirrored in this file (see the rx04-block provenance note below); the
// 577a67cc-era no-copy handoff and the grammar free()s of merge ddfd88a5 are
// absent but behavior-neutral for these probes.  The generator diffed the
// Rust binary against those C bytes: stdout, stderr, exit code and output
// files must match byte-for-byte.  argv0 appears only in messages; C output
// was captured with the binary path normalized to %BIN% and the tests
// substitute the real path at runtime.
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

#[allow(dead_code)]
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

#[allow(dead_code)]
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
fn rx01_match_meta() {
    // C-verified command: awk {\n  n = match($0, /a+/); print "match", NR, n, RSTART, RLENGTH;\n  n = match($0, /[0-9]{2,3}/); print "brace", NR, n, RSTART, RLENGTH;\n  n = match($0, /^b/); print "anchor", NR, n, RSTART, RLENGTH;\n  n = match($0, /q$/); print "end", NR, n, RSTART, RLENGTH;\n  n = match($0, /(ab|cd)+/); print "alt", NR, n, RSTART, RLENGTH;\n  n = match($0, /[[:digit:]]+/); print "posix", NR, n, RSTART, RLENGTH;\n  n = match($0, /x*/); print "star-empty", NR, n, RSTART, RLENGTH;\n  n = match($0, //); print "empty-re", NR, n, RSTART, RLENGTH;\n  n = match($0, /\./); print "dot", NR, n, RSTART, RLENGTH;\n  n = match($0, /[^a-z]+/); print "classneg", NR, n, RSTART, RLENGTH;\n}  (stdin: 22 bytes)   (C exit 0)
    // match() RSTART/RLENGTH incl. {n,m}, anchors, POSIX classes, empty // (match at 1 len 0), no-match -> RSTART 0 RLENGTH -1
    let dir = TempDir::new("rx01_match_meta");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{\x0a  n = match($0, /a+/); print \x22match\x22, NR, n, RSTART, RLENGTH;\x0a  n = match($0, /[0-9]{2,3}/); print \x22brace\x22, NR, n, RSTART, RLENGTH;\x0a  n = match($0, /^b/); print \x22anchor\x22, NR, n, RSTART, RLENGTH;\x0a  n = match($0, /q$/); print \x22end\x22, NR, n, RSTART, RLENGTH;\x0a  n = match($0, /(ab|cd)+/); print \x22alt\x22, NR, n, RSTART, RLENGTH;\x0a  n = match($0, /[[:digit:]]+/); print \x22posix\x22, NR, n, RSTART, RLENGTH;\x0a  n = match($0, /x*/); print \x22star-empty\x22, NR, n, RSTART, RLENGTH;\x0a  n = match($0, //); print \x22empty-re\x22, NR, n, RSTART, RLENGTH;\x0a  n = match($0, /\x5c./); print \x22dot\x22, NR, n, RSTART, RLENGTH;\x0a  n = match($0, /[^a-z]+/); print \x22classneg\x22, NR, n, RSTART, RLENGTH;\x0a}"], b"ab12cd34ef\x0abanana\x0azzz\x0a", None, None);
    assert_case("rx01_match_meta", 0, b"match 1 1 1 1\x0abrace 1 3 3 2\x0aanchor 1 0 0 -1\x0aend 1 0 0 -1\x0aalt 1 1 1 2\x0aposix 1 3 3 2\x0astar-empty 1 1 1 0\x0aempty-re 1 1 1 0\x0adot 1 0 0 -1\x0aclassneg 1 3 3 2\x0amatch 2 2 2 1\x0abrace 2 0 0 -1\x0aanchor 2 1 1 1\x0aend 2 0 0 -1\x0aalt 2 0 0 -1\x0aposix 2 0 0 -1\x0astar-empty 2 1 1 0\x0aempty-re 2 1 1 0\x0adot 2 0 0 -1\x0aclassneg 2 0 0 -1\x0amatch 3 0 0 -1\x0abrace 3 0 0 -1\x0aanchor 3 0 0 -1\x0aend 3 0 0 -1\x0aalt 3 0 0 -1\x0aposix 3 0 0 -1\x0astar-empty 3 1 1 0\x0aempty-re 3 1 1 0\x0adot 3 0 0 -1\x0aclassneg 3 0 0 -1\x0a", &want_err, &out);
}

#[test]
fn rx02_split_gsub_sub() {
    // C-verified command: awk BEGIN{\n  s = "a1b22c333d";\n  print "split:", split(s, a, /[0-9]+/), a[1], a[2], a[3], a[4];\n  print "split sp:", split("a b  c", b, " "), b[1], "[" b[2] "]", "[" b[3] "]", b[4];\n  print "split empty:", split("abc", c, ""), c[1], c[2], c[3];\n  n = gsub(/[0-9]+/, "X", s); print "gsub", n, s;\n  s2 = "hello world"; n = sub(/o/, "0", s2); print "sub", n, s2;\n  s3 = "aaa"; n = gsub(/a/, "b", s3); print "gsub2", n, s3;\n  s4 = "abcabc"; n = sub(/^abc/, "", s4); print "sub2", n, s4;\n  s5 = "hello"; print "sub no match ret:", sub(/z/, "q", s5), s5;\n  s6 = "aba"; gsub(/a/, "&X&", s6); print "amp repl:", s6;\n  s7 = "abab"; gsub(/(a)(b)/, "\2\1", s7); print "backref:", s7;\n  s8 = "abab"; gsub(/(a)(b)/, "[&]", s8); print "amp2:", s8;\n  print "match ignorecase?", match("HELLO", /hello/);\n  IGNORECASE = 1;\n  print "match ic:", match("HELLO", /hello/), match("aXb", /x/);\n  split("A-B", t, /a/); print "split ic n=", length(t), t[1], "[" t[2] "]";\n  IGNORECASE = 0;\n  s9 = "a1b2"; n = gsub(/[0-9]/, "#", s9); print "gsub in var:", n, s9;\n  s10 = "aaa"; print "gsub empty pat:", gsub(//, "-", s10), s10;\n  print "match set RSTART:", match("xxabcxx", /abc/), RSTART, RLENGTH;\n  print "match empty RSTART:", match("", /abc/), RSTART, RLENGTH;\n  s0 = ""; print "sub with ^$ :", sub(/^$/, "E", s0), s0;\n  n = split("a:b:c", d, ":"); print "split ret", n, d[1], d[2], d[3];\n  n = split("", e, ","); print "split empty ret", n, (1 in e), "[" e[1] "]";\n}   (C exit 0)
    // split/gsub/sub counts & replacements: & in replacement, \1 backrefs, empty //, IGNORECASE bracket-only quirk, RSTART/RLENGTH state
    let dir = TempDir::new("rx02_split_gsub_sub");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  s = \x22a1b22c333d\x22;\x0a  print \x22split:\x22, split(s, a, /[0-9]+/), a[1], a[2], a[3], a[4];\x0a  print \x22split sp:\x22, split(\x22a b  c\x22, b, \x22 \x22), b[1], \x22[\x22 b[2] \x22]\x22, \x22[\x22 b[3] \x22]\x22, b[4];\x0a  print \x22split empty:\x22, split(\x22abc\x22, c, \x22\x22), c[1], c[2], c[3];\x0a  n = gsub(/[0-9]+/, \x22X\x22, s); print \x22gsub\x22, n, s;\x0a  s2 = \x22hello world\x22; n = sub(/o/, \x220\x22, s2); print \x22sub\x22, n, s2;\x0a  s3 = \x22aaa\x22; n = gsub(/a/, \x22b\x22, s3); print \x22gsub2\x22, n, s3;\x0a  s4 = \x22abcabc\x22; n = sub(/^abc/, \x22\x22, s4); print \x22sub2\x22, n, s4;\x0a  s5 = \x22hello\x22; print \x22sub no match ret:\x22, sub(/z/, \x22q\x22, s5), s5;\x0a  s6 = \x22aba\x22; gsub(/a/, \x22&X&\x22, s6); print \x22amp repl:\x22, s6;\x0a  s7 = \x22abab\x22; gsub(/(a)(b)/, \x22\x5c2\x5c1\x22, s7); print \x22backref:\x22, s7;\x0a  s8 = \x22abab\x22; gsub(/(a)(b)/, \x22[&]\x22, s8); print \x22amp2:\x22, s8;\x0a  print \x22match ignorecase?\x22, match(\x22HELLO\x22, /hello/);\x0a  IGNORECASE = 1;\x0a  print \x22match ic:\x22, match(\x22HELLO\x22, /hello/), match(\x22aXb\x22, /x/);\x0a  split(\x22A-B\x22, t, /a/); print \x22split ic n=\x22, length(t), t[1], \x22[\x22 t[2] \x22]\x22;\x0a  IGNORECASE = 0;\x0a  s9 = \x22a1b2\x22; n = gsub(/[0-9]/, \x22#\x22, s9); print \x22gsub in var:\x22, n, s9;\x0a  s10 = \x22aaa\x22; print \x22gsub empty pat:\x22, gsub(//, \x22-\x22, s10), s10;\x0a  print \x22match set RSTART:\x22, match(\x22xxabcxx\x22, /abc/), RSTART, RLENGTH;\x0a  print \x22match empty RSTART:\x22, match(\x22\x22, /abc/), RSTART, RLENGTH;\x0a  s0 = \x22\x22; print \x22sub with ^$ :\x22, sub(/^$/, \x22E\x22, s0), s0;\x0a  n = split(\x22a:b:c\x22, d, \x22:\x22); print \x22split ret\x22, n, d[1], d[2], d[3];\x0a  n = split(\x22\x22, e, \x22,\x22); print \x22split empty ret\x22, n, (1 in e), \x22[\x22 e[1] \x22]\x22;\x0a}"], b"", None, None);
    assert_case("rx02_split_gsub_sub", 0, b"split: 4 a b c d\x0asplit sp: 3 a [b] [c] \x0asplit empty: 3 a b c\x0agsub 3 aXbXcXd\x0asub 1 hell0 world\x0agsub2 3 bbb\x0asub2 1 abc\x0asub no match ret: 0 hello\x0aamp repl: aXabaXa\x0abackref: \x02\x01\x02\x01\x0aamp2: [ab][ab]\x0amatch ignorecase? 0\x0amatch ic: 0 0\x0asplit ic n= 1 A-B []\x0agsub in var: 2 a#b#\x0agsub empty pat: 4 -a-a-a-\x0amatch set RSTART: 3 3 3\x0amatch empty RSTART: 0 0 -1\x0asub with ^$ : 1 E\x0asplit ret 3 a b c\x0asplit empty ret 0 0 []\x0a", &want_err, &out);
}

#[test]
fn rx03_fs_variants() {
    // C-verified command: awk BEGIN{\n  FS="."; n=split("a.b", x); print n, x[1], x[2];\n  $0="a.b.c"; print NF, $1, $2, $3;\n  FS="[.]"; $0="d.e.f"; print NF, $1, $2, $3;\n  FS="XX"; n=split("abXXcdXXef", q); print "multi:", n, q[1], q[2], q[3];\n  FS=", "; $0="1, 2, 3"; print NF, $1, $2, $3;\n}   (C exit 0)
    // single-char FS is literal; regex FS needs brackets; multi-char FS is a regex
    let dir = TempDir::new("rx03_fs_variants");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  FS=\x22.\x22; n=split(\x22a.b\x22, x); print n, x[1], x[2];\x0a  $0=\x22a.b.c\x22; print NF, $1, $2, $3;\x0a  FS=\x22[.]\x22; $0=\x22d.e.f\x22; print NF, $1, $2, $3;\x0a  FS=\x22XX\x22; n=split(\x22abXXcdXXef\x22, q); print \x22multi:\x22, n, q[1], q[2], q[3];\x0a  FS=\x22, \x22; $0=\x221, 2, 3\x22; print NF, $1, $2, $3;\x0a}"], b"", None, None);
    assert_case("rx03_fs_variants", 0, b"2 a b\x0a3 a b c\x0a3 d e f\x0amulti: 3 ab cd ef\x0a3 1 2 3\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// Unit ddfd88a5 (merge of 4236e5a "Fix regular expression clobbering in the
// lexer"): lex.c regexpr() again hands the grammar an owned copy —
// yylval.s = tostring(buf) (lex.c:557) — instead of a pointer into its reused
// function-static buffer, and the grammar actions free those copies after
// makedfa (awkgram.y).  The mirror's regexpr() has always transferred an owned
// SemVal::S(tran::tostring(...)) copy (per-call buffer), which is the required
// ownership shape; these tests pin the observable FIXED behavior so any future
// regression toward clobbering semantics (the pre-fix C printed "a1" instead
// of "1b" for the T.misc case) fails loudly.
// GOLDEN PROVENANCE (this block): every expected byte below was captured by
// running the C reference binary /tmp/chorus/awkbuild/a.out — a pre-577a67cc
// one-true-awk build (awk version 20211208) that retains the tostring() copy,
// i.e. it exhibits the fixed behavior of the C at THIS unit — with LC_ALL=C on
// the identical program/stdin pair: stdout, stderr and exit code recorded
// byte-for-byte (exit 0 and empty stderr for every case below).  The buggy
// intermediate (577a67cc..4236e5a, yylval.s = buf) would print "a1" on the
// sub(/a/, "b" ~ /b/) cases.  The Rust binary was diffed against the C
// reference on every case below: byte-identical.

#[test]
fn rx04_tmisc_lexer_re_clobber_sub() {
    // C-verified command: awk '{ sub(/a/, "b" ~ /b/); print }'   (stdin: ab)   (C exit 0)
    // testdir/T.misc regression added by this unit: the /b/ scan (replacement
    // expression) must not clobber the still-stacked /a/ pattern of the sub;
    // fixed behavior replaces a -> "1", prints "1b" (buggy C: "a1").
    let dir = TempDir::new("rx04_tmisc_clobber_sub");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{ sub(/a/, \x22b\x22 ~ /b/); print }"], b"ab\x0a", None, None);
    assert_case("rx04_tmisc_lexer_re_clobber_sub", 0, b"1b\x0a", &want_err, &out);
}

#[test]
fn rx05_tmisc_lexer_re_clobber_gsub() {
    // C-verified command: awk '{ gsub(/a/, "b" ~ /b/); print }'   (stdin: ab)   (C exit 0)
    // gsub variant of the T.misc case (same subop '(' reg_expr comma pattern ')'
    // grammar arm, awkgram.y:408): every 'a' replaced by the ~ result "1".
    let dir = TempDir::new("rx05_tmisc_clobber_gsub");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{ gsub(/a/, \x22b\x22 ~ /b/); print }"], b"ab\x0a", None, None);
    assert_case("rx05_tmisc_lexer_re_clobber_gsub", 0, b"1b\x0a", &want_err, &out);
}

#[test]
fn rx06_tmisc_lexer_re_clobber_sub3() {
    // C-verified command: awk '{ s = $0; sub(/a/, "b" ~ /b/, s); print s }'   (stdin: ab)   (C exit 0)
    // three-argument sub (grammar arm with comma var, awkgram.y:416): the
    // /b/ of the replacement expression must not clobber the /a/ pattern even
    // when the target is an explicit variable.
    let dir = TempDir::new("rx06_tmisc_clobber_sub3");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{ s = $0; sub(/a/, \x22b\x22 ~ /b/, s); print s }"], b"ab\x0a", None, None);
    assert_case("rx06_tmisc_lexer_re_clobber_sub3", 0, b"1b\x0a", &want_err, &out);
}

#[test]
fn rx07_tmisc_lexer_re_clobber_matchop_pair() {
    // C-verified command: awk '{ print (/a/ ~ /b/) }'   (stdin: ab)   (C exit 0)
    // two stacked regexes joined by ~ (ppattern/pattern MATCHOP reg_expr arms,
    // awkgram.y:207/235): $0 ~ /a/ is 1, "1" ~ /b/ is 0 -> prints 0.
    let dir = TempDir::new("rx07_tmisc_clobber_matchop");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{ print (/a/ ~ /b/) }"], b"ab\x0a", None, None);
    assert_case("rx07_tmisc_lexer_re_clobber_matchop_pair", 0, b"0\x0a", &want_err, &out);
}

#[test]
fn rx08_tmisc_lexer_re_clobber_two_match_calls() {
    // C-verified command: awk '{ print match($0, /a/), match($0, /b/) }'   (stdin: ab)   (C exit 0)
    // two MATCHFCN reg_expr operands (awkgram.y:391) per record: /b/ scan must
    // leave /a/ intact; match positions 1 and 2.
    let dir = TempDir::new("rx08_tmisc_clobber_two_match");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{ print match($0, /a/), match($0, /b/) }"], b"ab\x0a", None, None);
    assert_case("rx08_tmisc_lexer_re_clobber_two_match_calls", 0, b"1 2\x0a", &want_err, &out);
}

#[test]
fn rx09_tmisc_lexer_re_clobber_begin_two_match() {
    // C-verified command: awk 'BEGIN { print match("xa", /a/), match("yb", /b/) }'   (no stdin)   (C exit 0)
    // same as rx08 but both regexes parsed in the BEGIN rule with no input;
    // match() returns the 1-based start position -> 2 2.
    let dir = TempDir::new("rx09_tmisc_clobber_begin_match");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN { print match(\x22xa\x22, /a/), match(\x22yb\x22, /b/) }"], b"", None, None);
    assert_case("rx09_tmisc_lexer_re_clobber_begin_two_match", 0, b"2 2\x0a", &want_err, &out);
}

#[test]
fn rx10_tmisc_lexer_re_clobber_split_sub() {
    // C-verified command: awk '{ n = split($0, x, /a/); sub(/b/, "b" ~ /a/); print n, x[1], x[2], $0 }'   (stdin: ab)   (C exit 0)
    // SPLIT const-/regexp/ arm (awkgram.y:402) followed by a sub whose
    // replacement carries another ~ /a/: split("ab", x, /a/) -> n=2, x[1]="",
    // x[2]="b"; then sub(/b/, "0", $0) -> $0="a0"; prints "2  b a0".
    let dir = TempDir::new("rx10_tmisc_clobber_split_sub");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{ n = split($0, x, /a/); sub(/b/, \x22b\x22 ~ /a/); print n, x[1], x[2], $0 }"], b"ab\x0a", None, None);
    assert_case("rx10_tmisc_lexer_re_clobber_split_sub", 0, b"2  b a0\x0a", &want_err, &out);
}

#[test]
fn rx11_tmisc_lexer_re_clobber_file_e2e() {
    // C-verified command (testdir/T.misc, verbatim from this unit):
    //   echo 1b >foo1
    //   echo ab | $awk '{ sub(/a/, "b" ~ /b/); print }' >foo2
    //   cmp -s foo1 foo2 || echo 'BAD: T.misc lexer regex buffer clobbered'
    // (C exit 0, no 'BAD' line)  — reproduced with stdout redirected to foo2,
    // then cmp-equivalent byte compare of foo1 vs foo2.
    let dir = TempDir::new("rx11_tmisc_clobber_e2e");
    let want_err = subst_bin(b"");
    std::fs::write(dir.path().join("foo1"), b"1b\x0a").unwrap();
    let out = run_awk(
        dir.path(),
        &[b"{ sub(/a/, \x22b\x22 ~ /b/); print }"],
        b"ab\x0a",
        Some(&dir.path().join("foo2")),
        None,
    );
    assert_case("rx11_tmisc_lexer_re_clobber_file_e2e", 0, b"", &want_err, &out);
    let gotf = std::fs::read(dir.path().join("foo2")).unwrap_or_default();
    assert_eq!(gotf, b"1b\x0a", "foo2 content mismatch: lexer regex buffer clobbered");
}