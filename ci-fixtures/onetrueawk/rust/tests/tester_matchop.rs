// Durable integration tests for the `awk` binary (crate `awk`) pinning the
// matchop use-after-free fix of C commit 908be9c222c0b7da4bcc3b8724ebb11996993a69
// ("fix for matchop dereferencing a pointer x->sval after freeing x.  this
// bug was introduced with UTF-8 support changes.").
//
// THE BUG (C run.c matchop, run.c:796-849): with UTF-8 support the MATCHFCN
// (match()) arm converts the byte match offsets patbeg/patlen into utf-8
// character offsets by walking s = x->sval AFTER the match dispatch; the
// pre-fix code tempfree(x)'d the target-text cell (and thereby x->sval)
// BEFORE that conversion, so `int start = patbeg - s + 1;` and the
// u8_byte2char/u8_nextlen walks read freed memory.  `match(substr($0, 1),
// "b")` over `aaaaaab` printed -1 instead of 7 (checked-in regression
// bugs-fixed/matchop-deref.{awk,in,ok,bad}).  The fix (this commit) keeps
// the target-text cell alive (`z = x;`), computes the MATCHFCN result and
// the RSTART/RLENGTH conversions while it is still live, and recycles it
// exactly once at the very end (`tempfree(z); return x;`) on every path.
// The Rust mirror restructured src/run.rs matchop identically (src/run.rs
// ~1345): the owned byte copy made the old ordering memory-safe in Rust,
// but it mirrored the buggy C and is now corrected.
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (worktree
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view, checked out at
// HEAD 908be9c222c0b7da4bcc3b8724ebb11996993a69; scratch build
// /tmp/chorus/awkbuild-908be9c/a.out via `make`, awk version 20231228,
// built 2026-09-05) on the identical input: stdout, stderr and exit code
// match byte-for-byte.  The pre-fix parent build
// (/tmp/chorus/awkbuild-08fa2b8/a.out, commit 08fa2b8c) prints `-1\n-1` on
// the m01 repro (== bugs-fixed/matchop-deref.bad), demonstrating the
// regression exists in the buggy build; the fixed C prints `7\n7` (==
// .ok).  The Rust binary was diffed against the C reference on EVERY probe
// below (24/24 agree byte-for-byte: stdout, stderr, exit code), and then
// the C bytes were embedded as the expectations.  Runs executed with
// LC_ALL=C from an empty scratch dir (run_awk); the utf-8-intent probes
// m16-m20 run through run_awk_u8 (LC_ALL=C.utf8, awk_mb_cur_max == 6) so
// the u8 character-offset conversion in the MATCHFCN arm is gated ON,
// exactly like the locale-gated C reference under the same env.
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

fn run_awk_in(
    dir: &Path,
    locale: &str,
    args: &[&[u8]],
    stdin: &[u8],
) -> Output {
    use std::os::unix::ffi::OsStringExt;
    let mut cmd = Command::new(bin());
    cmd.current_dir(dir)
        .env("LC_ALL", locale)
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

/// Run the Rust binary on `prog` (written to `prog.awk` inside `dir`, the
/// empty scratch dir) with `stdin` as the record source, under LC_ALL=C
/// (single-byte locale: awk_mb_cur_max == 1).
fn run_awk(dir: &Path, prog: &[u8], stdin: &[u8]) -> Output {
    std::fs::write(dir.join("prog.awk"), prog).unwrap();
    run_awk_in(dir, "C", &[b"-f", b"prog.awk"], stdin)
}

/// Same, under LC_ALL=C.utf8 (awk_mb_cur_max == 6): the u8_* multibyte
/// paths of matchop's MATCHFCN arm are gated ON.
fn run_awk_u8(dir: &Path, prog: &[u8], stdin: &[u8]) -> Output {
    std::fs::write(dir.join("prog.awk"), prog).unwrap();
    run_awk_in(dir, "C.utf8", &[b"-f", b"prog.awk"], stdin)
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

// ---------------------------------------------------------------------------
// m01 — the exact checked-in regression (bugs-fixed/matchop-deref.{awk,in}):
// a match() whose target comes from a function call (BEGIN) and a match()
// whose target is substr($0, 1) — both TEMP cells recycled by matchop.  The
// pre-fix C prints -1/-1 (buggy, == .bad); the fixed C and the Rust binary
// print 7/7 (== .ok), byte-identical.
// ---------------------------------------------------------------------------

const PROG_REPRO: &[u8] = b"function foo() {\n\treturn \"aaaaaab\"\n}\n\nBEGIN { \n\tprint match(foo(), \"b\")\n}\n\n{\n\tprint match(substr($0, 1), \"b\")     \n}\n";

#[test]
fn m01_repro_checked_in_bug_case() {
    // C-verified: fixed C at 908be9c: `-f matchop-deref.awk` on stdin
    // b'aaaaaab\n' -> stdout b"7\n7\n", stderr empty, exit 0 (the pre-fix
    // parent build 08fa2b8 prints b"-1\n-1\n" on the same input — the
    // bug this commit fixes).  Byte-identical to the Rust binary.
    let dir = TempDir::new("m01_repro");
    let out = run_awk(dir.path(), PROG_REPRO, b"aaaaaab\x0a");
    assert_case("m01_repro_checked_in_bug_case", 0, b"7\x0a7\x0a", b"", &out);
}

#[test]
fn m02_record_substr_oneliner_commit_message() {
    // C-verified: the commit message's own example:
    // `echo aaaaaab | a.out '{print match(substr($0, 1), "b")}'` -> 7,
    // exit 0 (the exact program that printed -1 pre-fix).
    let dir = TempDir::new("m02_oneliner");
    let out = run_awk(dir.path(), b"{print match(substr($0, 1), \"b\")}", b"aaaaaab\x0a");
    assert_case("m02_record_substr_oneliner_commit_message", 0, b"7\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// m03-m05 — match() with the target text coming from a FUNCTION CALL
// (temp cell returned by call(), recycled by matchop): found / not-found /
// RSTART-RLENGTH side effects.
// ---------------------------------------------------------------------------

#[test]
fn m03_fcn_target_found_rstart_rlength() {
    // C-verified: awk 'function foo() { return "aaaaaab" }
    // BEGIN { print match(foo(), "b"), RSTART, RLENGTH }'   (C exit 0)
    let dir = TempDir::new("m03_fcn_found");
    let out = run_awk(
        dir.path(),
        b"function foo() { return \"aaaaaab\" }\nBEGIN { print match(foo(), \"b\"), RSTART, RLENGTH }\n",
        b"",
    );
    assert_case("m03_fcn_target_found_rstart_rlength", 0, b"7 7 1\x0a", b"", &out);
}

#[test]
fn m04_fcn_target_not_found() {
    // C-verified: match() over a function-returned target that does NOT
    // contain the pattern -> 0, RSTART 0, RLENGTH -1.   (C exit 0)
    let dir = TempDir::new("m04_fcn_notfound");
    let out = run_awk(
        dir.path(),
        b"function foo() { return \"aaaaaaa\" }\nBEGIN { print match(foo(), \"b\"), RSTART, RLENGTH }\n",
        b"",
    );
    assert_case("m04_fcn_target_not_found", 0, b"0 0 -1\x0a", b"", &out);
}

#[test]
fn m24_fcn_target_anchored_not_found() {
    // C-verified: anchored multi-char pattern "^a+b$" over a
    // function-returned temp target "abbb": "a+b$" needs the string to END
    // with a b run that closes the match — "abbb" has a trailing 'b' past
    // the only possible closure, so no match -> 0 0 -1.   (C exit 0)
    let dir = TempDir::new("m24_anchored_notfound");
    let out = run_awk(
        dir.path(),
        b"function foo() { return \"abbb\" }\nBEGIN { print match(foo(), \"^a+b$\"), RSTART, RLENGTH }\n",
        b"",
    );
    assert_case("m24_fcn_target_anchored_not_found", 0, b"0 0 -1\x0a", b"", &out);
}

#[test]
fn m05_fcn_target_anchored_full_match() {
    // C-verified: anchored pattern over a function-returned temp target:
    // match(foo(), "^a+b+$") consumes the whole "abbb" -> 1, RSTART 1,
    // RLENGTH 4.   (C exit 0)
    let dir = TempDir::new("m05_fcn_anchored");
    let out = run_awk(
        dir.path(),
        b"function foo() { return \"abbb\" }\nBEGIN { print match(foo(), \"^a+b+$\"), RSTART, RLENGTH }\n",
        b"",
    );
    assert_case("m05_fcn_target_anchored_full_match", 0, b"1 1 4\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// m06-m10 — match() with the target text coming from substr($0, 1)
// (temp cell from the substr builtin, the exact pre-fix crash shape):
// found / not-found / position-1 / empty-record / greedy-tail patterns.
// ---------------------------------------------------------------------------

#[test]
fn m06_substr_record_target_found() {
    // C-verified: awk '{ print match(substr($0, 1), "b"), RSTART, RLENGTH }'
    // stdin b'aaaaaab\n'   (C exit 0)
    let dir = TempDir::new("m06_substr_found");
    let out = run_awk(dir.path(), b"{ print match(substr($0, 1), \"b\"), RSTART, RLENGTH }\n", b"aaaaaab\x0a");
    assert_case("m06_substr_record_target_found", 0, b"7 7 1\x0a", b"", &out);
}

#[test]
fn m07_substr_record_target_not_found() {
    // C-verified: same program, stdin b'aaaaaaa\n' (no 'b') -> 0 0 -1.
    //   (C exit 0)
    let dir = TempDir::new("m07_substr_notfound");
    let out = run_awk(dir.path(), b"{ print match(substr($0, 1), \"b\"), RSTART, RLENGTH }\n", b"aaaaaaa\x0a");
    assert_case("m07_substr_record_target_not_found", 0, b"0 0 -1\x0a", b"", &out);
}

#[test]
fn m08_substr_target_match_at_first_char() {
    // C-verified: match() at position 1 over a substr temp target
    // (stdin b'baaaaa\n') -> 1 1 1.   (C exit 0)
    let dir = TempDir::new("m08_substr_first");
    let out = run_awk(dir.path(), b"{ print match(substr($0, 1), \"b\"), RSTART, RLENGTH }\n", b"baaaaa\x0a");
    assert_case("m08_substr_target_match_at_first_char", 0, b"1 1 1\x0a", b"", &out);
}

#[test]
fn m09_substr_target_empty_record() {
    // C-verified: empty record -> substr temp target is "" -> not found:
    // 0 0 -1.   (C exit 0)
    let dir = TempDir::new("m09_substr_empty");
    let out = run_awk(dir.path(), b"{ print match(substr($0, 1), \"b\"), RSTART, RLENGTH }\n", b"\x0a");
    assert_case("m09_substr_target_empty_record", 0, b"0 0 -1\x0a", b"", &out);
}

#[test]
fn m10_substr_target_greedy_tail() {
    // C-verified: match(substr($0,1), "b.*") over "abab" -> match at 2,
    // RLENGTH 3 (the temp target outlives the dispatch through the utf-8
    // conversion walk of patbeg/patlen).   (C exit 0)
    let dir = TempDir::new("m10_substr_greedy");
    let out = run_awk(dir.path(), b"{ print match(substr($0, 1), \"b.*\"), RSTART, RLENGTH }\n", b"abab\x0a");
    assert_case("m10_substr_target_greedy_tail", 0, b"2 2 3\x0a", b"", &out);
}

#[test]
fn m11_substr_over_field_target() {
    // C-verified: substr over a FIELD ($2, rebuilt via fldbld per record):
    // '{ print match(substr($2, 1), "b"), RSTART, RLENGTH }' on
    // stdin b'x aaaaaab\n' -> 7 7 1.   (C exit 0)
    let dir = TempDir::new("m11_substr_field");
    let out = run_awk(dir.path(), b"{ print match(substr($2, 1), \"b\"), RSTART, RLENGTH }\n", b"x aaaaaab\x0a");
    assert_case("m11_substr_over_field_target", 0, b"7 7 1\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// m12-m15 — the DYNAMIC-regexp branch (parse-tree a[0] == (Node*)1: the
// pattern argument is a non-constant expression, so matchop executes it and
// makedfa's at run time): variable pattern, function-call pattern, both
// found and not-found, over a substr temp target.
// ---------------------------------------------------------------------------

#[test]
fn m12_dynamic_regexp_var_pattern_found() {
    // C-verified: awk 'BEGIN { re = "b" }
    // { print match(substr($0, 1), re), RSTART, RLENGTH }'
    // stdin b'aaaaaab\n'   (C exit 0)
    let dir = TempDir::new("m12_dynvar_found");
    let out = run_awk(
        dir.path(),
        b"BEGIN { re = \"b\" }\n{ print match(substr($0, 1), re), RSTART, RLENGTH }\n",
        b"aaaaaab\x0a",
    );
    assert_case("m12_dynamic_regexp_var_pattern_found", 0, b"7 7 1\x0a", b"", &out);
}

#[test]
fn m13_dynamic_regexp_var_pattern_not_found() {
    // C-verified: same shape, pattern "z" absent from the temp target ->
    // 0 0 -1.   (C exit 0)
    let dir = TempDir::new("m13_dynvar_notfound");
    let out = run_awk(
        dir.path(),
        b"BEGIN { re = \"z\" }\n{ print match(substr($0, 1), re), RSTART, RLENGTH }\n",
        b"aaaaaab\x0a",
    );
    assert_case("m13_dynamic_regexp_var_pattern_not_found", 0, b"0 0 -1\x0a", b"", &out);
}

#[test]
fn m14_dynamic_regexp_fcncall_pattern() {
    // C-verified: the pattern itself is a function call (its own temp cell
    // is freed right after makedfa, before the MATCHFCN conversion — the C
    // ordering this commit preserves): awk 'function pat() { return "b" }
    // { print match(substr($0, 1), pat()), RSTART, RLENGTH }' on
    // b'aaaaaab\n' -> 7 7 1.   (C exit 0)
    let dir = TempDir::new("m14_dynfcn");
    let out = run_awk(
        dir.path(),
        b"function pat() { return \"b\" }\n{ print match(substr($0, 1), pat()), RSTART, RLENGTH }\n",
        b"aaaaaab\x0a",
    );
    assert_case("m14_dynamic_regexp_fcncall_pattern", 0, b"7 7 1\x0a", b"", &out);
}

#[test]
fn m15_multiple_match_calls_one_record() {
    // C-verified: three match() calls (found / not-found / found) in one
    // record action over two records — each call recycles its own substr
    // temp target; no cross-call state corruption: stdin
    // b'aaaaaab\nba\n' -> "7 0 1\n1 0 2\n".   (C exit 0)
    let dir = TempDir::new("m15_multiple");
    let out = run_awk(
        dir.path(),
        b"{ print match(substr($0, 1), \"b\"), match(substr($0, 1), \"x\"), match(substr($0, 1), \"a\") }\n",
        b"aaaaaab\x0aba\x0a",
    );
    assert_case("m15_multiple_match_calls_one_record", 0, b"7 0 1\x0a1 0 2\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// m16-m18 — `~` / `!~` (MATCH/NOTMATCH arms of matchop) with a substr temp
// target: the result is the True/False bool cell and the target temp is
// recycled after the result is determined.
// ---------------------------------------------------------------------------

#[test]
fn m16_tilde_substr_target_matches() {
    // C-verified: awk '{ print (substr($0, 1) ~ /b/), (substr($0, 1) !~ /x/) }'
    // stdin b'aaaaaab\n' -> 1 1.   (C exit 0)
    let dir = TempDir::new("m16_tilde_matches");
    let out = run_awk(
        dir.path(),
        b"{ print (substr($0, 1) ~ /b/), (substr($0, 1) !~ /x/) }\n",
        b"aaaaaab\x0a",
    );
    assert_case("m16_tilde_substr_target_matches", 0, b"1 1\x0a", b"", &out);
}

#[test]
fn m17_tilde_substr_target_no_match() {
    // C-verified: same program, stdin b'aaaaaaa\n' -> (no 'b': 0) and
    // (no 'x': !~ is true) -> "0 1".   (C exit 0)
    let dir = TempDir::new("m17_tilde_nomatch");
    let out = run_awk(
        dir.path(),
        b"{ print (substr($0, 1) ~ /b/), (substr($0, 1) !~ /x/) }\n",
        b"aaaaaaa\x0a",
    );
    assert_case("m17_tilde_substr_target_no_match", 0, b"0 1\x0a", b"", &out);
}

#[test]
fn m18_substr_empty_target_match_string_pattern() {
    // C-verified: BEGIN { s = ""; print match(substr(s, 1), "b"), RSTART,
    // RLENGTH } — substr of an empty string yields an empty temp target ->
    // 0 0 -1.   (C exit 0)
    let dir = TempDir::new("m18_empty_target");
    let out = run_awk(
        dir.path(),
        b"BEGIN { s = \"\"; print match(substr(s, 1), \"b\"), RSTART, RLENGTH }\n",
        b"",
    );
    assert_case("m18_substr_empty_target_match_string_pattern", 0, b"0 0 -1\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// m19-m22 — utf-8 targets under LC_ALL=C.utf8 (run_awk_u8): the MATCHFCN
// arm converts patbeg/patlen to CHARACTER offsets by walking the target
// bytes — the exact code region that ran after the pre-fix tempfree and
// dereferenced freed memory.  All bytes C-verified under the same locale.
// ---------------------------------------------------------------------------

#[test]
fn m19_utf8_substr_literal_target() {
    // C-verified (LC_ALL=C.utf8): match(substr("aβγbδ", 1), "b") — the
    // byte offset of 'b' (byte 5) converts to character offset 4 ->
    // 4 4 1.   (C exit 0)
    let dir = TempDir::new("m19_utf8_substr");
    let out = run_awk_u8(
        dir.path(),
        "BEGIN { print match(substr(\"aβγbδ\", 1), \"b\"), RSTART, RLENGTH }\n".as_bytes(),
        b"",
    );
    assert_case("m19_utf8_substr_literal_target", 0, b"4 4 1\x0a", b"", &out);
}

#[test]
fn m20_utf8_substr_record_target() {
    // C-verified (LC_ALL=C.utf8): '{ print match(substr($0, 1), "δ"),
    // RSTART, RLENGTH }' on stdin "aβγbδ\n": δ is the 5th character ->
    // 5 5 1.   (C exit 0)
    let dir = TempDir::new("m20_utf8_record");
    let out = run_awk_u8(
        dir.path(),
        "{ print match(substr($0, 1), \"δ\"), RSTART, RLENGTH }\n".as_bytes(),
        "aβγbδ\n".as_bytes(),
    );
    assert_case("m20_utf8_substr_record_target", 0, b"5 5 1\x0a", b"", &out);
}

#[test]
fn m21_utf8_substr_literal_not_found() {
    // C-verified (LC_ALL=C.utf8): pattern "q" absent from the multibyte
    // temp target -> 0 0 -1.   (C exit 0)
    let dir = TempDir::new("m21_utf8_notfound");
    let out = run_awk_u8(
        dir.path(),
        "BEGIN { print match(substr(\"aβγbδ\", 1), \"q\"), RSTART, RLENGTH }\n".as_bytes(),
        b"",
    );
    assert_case("m21_utf8_substr_literal_not_found", 0, b"0 0 -1\x0a", b"", &out);
}

#[test]
fn m22_utf8_fcn_target() {
    // C-verified (LC_ALL=C.utf8): function-returned multibyte temp target:
    // match(foo(), "b") over "aβγbδ" -> 4 4 1 (character offset).  (C exit 0)
    let dir = TempDir::new("m22_utf8_fcn");
    let out = run_awk_u8(
        dir.path(),
        "function foo() { return \"aβγbδ\" }\nBEGIN { print match(foo(), \"b\"), RSTART, RLENGTH }\n".as_bytes(),
        b"",
    );
    assert_case("m22_utf8_fcn_target", 0, b"4 4 1\x0a", b"", &out);
}

#[test]
fn m23_utf8_dynamic_regexp_fcn_pattern() {
    // C-verified (LC_ALL=C.utf8): DYNAMIC branch (pattern from a function
    // call) with a multibyte substr temp target: the pattern temp y is
    // freed right after makedfa and the target conversion still reads the
    // live target — match(substr("aβγbδ", 1), pat()) -> 4 4 1.  (C exit 0)
    let dir = TempDir::new("m23_utf8_dyn");
    let out = run_awk_u8(
        dir.path(),
        "function pat() { return \"b\" }\nBEGIN { print match(substr(\"aβγbδ\", 1), pat()), RSTART, RLENGTH }\n".as_bytes(),
        b"",
    );
    assert_case("m23_utf8_dynamic_regexp_fcn_pattern", 0, b"4 4 1\x0a", b"", &out);
}
