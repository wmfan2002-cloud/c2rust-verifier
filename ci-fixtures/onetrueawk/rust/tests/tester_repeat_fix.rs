// Durable integration tests for the `awk` binary (crate `awk`) pinning the
// 11b1b8ba71b6 ("Allard/Millert regex fixes") semantics of the b.c regexp
// lexer's repetition handling:
//   1. `repeat()` (b.c:1215-1216) gains `if (atom == NULL) return 0;`: a
//      `{n,m}` repetition with NO preceding atom (C's file-static `lastatom`
//      is still NULL — only possible on the first-ever regexp compile of a
//      fresh process when the regex text itself starts with `{`) is no
//      longer "rewritten" with a NULL atom; relex eats the `{...}` text and
//      falls through to PLUS, which fails downstream as a parse error
//      ("illegal primary in regular expression").
//   2. `relex()` digit accumulation (b.c:1463-1468) now FATALs `repetition
//      count %.20s too large` (with lastre) the moment `num > 255`: the
//      POSIX 255 ceiling on BOTH the `{n}` bound and the `{n,m}` second
//      bound.  The repo-shipped regression fixtures for this commit
//      (bugs-fixed/repetition-no-atom.awk = `/{00}/` and
//      bugs-fixed/repetition-overflow.awk = `/a{256}/`) are reproduced as
//      probes a and b below.
// GOLDEN PROVENANCE: every expected byte below was captured by running the
// C reference binary built AT THIS COMMIT from the per-unit C view
// (/tmp/chorus/awkbuild-11b1b8b/a.out = C@11b1b8ba71b6, built from the
// view whose b.c carries both hunks above) from an empty scratch dir
// (/tmp/chorus/t11b1) under LC_ALL=C with identical argv/stdin/file input.
// Each case was run TWICE and produced identical bytes (stable).  The C
// binary was invoked with argv0 set to the literal marker "%BIN%" (bash
// `exec -a %BIN%`), because awk's FATAL prefixes its own argv0 (cmdname);
// subst_bin() below substitutes the real Rust binary path at runtime, the
// same argv0 convention as tests/tester_lex_lineno.rs / tester_strings.rs.
// Every case was ALSO run against the Rust binary (target/release/awk) with
// the same argv0 convention: stdout, stderr and exit code match on all 17
// cases (0 disagreements) — so a green run of this file is transitive
// byte-equality with the C reference.  DISCRIMINATOR CHECK: the pre-fix C
// (parent 61a7c75e) has neither the atom==NULL guard nor the num>255 FATAL,
// so probes a/b/d/f (which require the fixed messages) and e1 cannot pass
// against it, and probe a's `/{00}/` input is the exact crash the guard
// fixes (lastatom==NULL pointer arithmetic in replace_repeat).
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
            "chorus-awk-repf-{}-{}-{}",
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

// ---------------------------------------------------------------------------
// probe a — repo fixture bugs-fixed/repetition-no-atom.awk: the regex text
// `/{00}/` IS the first regexp this fresh process compiles, so C's lastatom
// is still NULL when relex reaches the `{`; repeat()'s new guard returns 0,
// relex eats the `{00}` and returns PLUS, and parse fails with 'illegal
// primary in regular expression {00} at ' (note the trailing space before
// the newline, byte-matching the shipped .ok fixture) + the source/context
// block.  Exit 2.
#[test]
fn probe_a_brace_no_atom_illegal_primary() {
    let dir = TempDir::new("pA");
    write_files(dir.path(), &[("pA.awk", b"/{00}/\n")]);
    let out = run_awk(dir.path(), &[b"-f", b"pA.awk"], b"", None, None);
    let want_err = subst_bin(
        b"%BIN%: illegal primary in regular expression {00} at \n source line number 1 source file pA.awk\n context is\n\t >>> /{00}/ <<< \n",
    );
    assert_case("probe_a", 2, b"", &want_err, &out);
}

// ---------------------------------------------------------------------------
// probe b — repo fixture bugs-fixed/repetition-overflow.awk: the `{256}`
// single bound crosses the POSIX 255 ceiling while relex accumulates digits
// (num = 256 > 255), FATALing `repetition count a{256} too large` — lastre
// is the literal text WITHOUT the surrounding slashes.  Exit 2.
#[test]
fn probe_b_count_256_overflow() {
    let dir = TempDir::new("pB");
    write_files(dir.path(), &[("pB.awk", b"/a{256}/\n")]);
    let out = run_awk(dir.path(), &[b"-f", b"pB.awk"], b"", None, None);
    let want_err = subst_bin(
        b"%BIN%: repetition count a{256} too large\n source line number 1 source file pB.awk\n context is\n\t >>> /a{256}/ <<< \n",
    );
    assert_case("probe_b", 2, b"", &want_err, &out);
}

// ---------------------------------------------------------------------------
// probe c — the 255 boundary must NOT FATAL: `/a{255}/` compiles and the
// program runs to completion (exit 0, stdout 'run255').
#[test]
fn probe_c_boundary_255_ok() {
    let dir = TempDir::new("pC");
    write_files(
        dir.path(),
        &[("pC.awk", b"BEGIN { print \"run255\" }\n/a{255}/ { x = 1 }\n")],
    );
    let out = run_awk(dir.path(), &[b"-f", b"pC.awk"], b"", None, None);
    assert_case("probe_c", 0, b"run255\n", b"", &out);
}

// ---------------------------------------------------------------------------
// probe c2 — runtime semantics of the 255-wide ERE repeat() builds:
// /a{255}/ must MATCH a 255-'a' string and NOT match a 254-'a' string
// ('1 0'), proving the rewrite expands to exactly 255 copies (an off-by-one
// would flip one of the two).
#[test]
fn probe_c2_boundary_255_match_semantics() {
    let dir = TempDir::new("pC2");
    write_files(
        dir.path(),
        &[(
            "pC2.awk",
            b"BEGIN { a255=\"\"; a254=\"\"; for (i=0;i<255;i++){ a255=a255 \"a\"; if (i<254) a254=a254 \"a\" } print (a255 ~ /a{255}/), (a254 ~ /a{255}/) }\n",
        )],
    );
    let out = run_awk(dir.path(), &[b"-f", b"pC2.awk"], b"", None, None);
    assert_case("probe_c2", 0, b"1 0\n", b"", &out);
}

// ---------------------------------------------------------------------------
// probe c3/c4 — second-bound-at-255 boundary: `/a{255,255}/` ({n,n}) and
// `/a{0,255}/` ({n,m} with m == 255) both compile and run (exit 0).
#[test]
fn probe_c3_bound_255_255_ok() {
    let dir = TempDir::new("pC3");
    write_files(
        dir.path(),
        &[("pC3.awk", b"BEGIN { print \"ok255n\" }\n/a{255,255}/ { x = 1 }\n")],
    );
    let out = run_awk(dir.path(), &[b"-f", b"pC3.awk"], b"", None, None);
    assert_case("probe_c3", 0, b"ok255n\n", b"", &out);
}

#[test]
fn probe_c4_bound_0_255_ok() {
    let dir = TempDir::new("pC4");
    write_files(
        dir.path(),
        &[("pC4.awk", b"BEGIN { print \"ok255m\" }\n/a{0,255}/ { x = 1 }\n")],
    );
    let out = run_awk(dir.path(), &[b"-f", b"pC4.awk"], b"", None, None);
    assert_case("probe_c4", 0, b"ok255m\n", b"", &out);
}

// ---------------------------------------------------------------------------
// probe d1/d2/d3 — overflow variants of the {n} and {n,m} bounds, all as
// regex LITERALS in program text: lastre prints the literal text without
// the surrounding slashes.  Each exits 2 with the source/context block.
#[test]
fn probe_d1_count_300_overflow() {
    let dir = TempDir::new("pD1");
    write_files(dir.path(), &[("pD1.awk", b"/a{300}/\n")]);
    let out = run_awk(dir.path(), &[b"-f", b"pD1.awk"], b"", None, None);
    let want_err = subst_bin(
        b"%BIN%: repetition count a{300} too large\n source line number 1 source file pD1.awk\n context is\n\t >>> /a{300}/ <<< \n",
    );
    assert_case("probe_d1", 2, b"", &want_err, &out);
}

#[test]
fn probe_d2_second_bound_256_overflow() {
    let dir = TempDir::new("pD2");
    write_files(dir.path(), &[("pD2.awk", b"/a{1,256}/\n")]);
    let out = run_awk(dir.path(), &[b"-f", b"pD2.awk"], b"", None, None);
    let want_err = subst_bin(
        b"%BIN%: repetition count a{1,256} too large\n source line number 1 source file pD2.awk\n context is\n\t >>> /a{1,256}/ <<< \n",
    );
    assert_case("probe_d2", 2, b"", &want_err, &out);
}

#[test]
fn probe_d3_second_bound_300_overflow() {
    let dir = TempDir::new("pD3");
    write_files(dir.path(), &[("pD3.awk", b"/a{2,300}/\n")]);
    let out = run_awk(dir.path(), &[b"-f", b"pD3.awk"], b"", None, None);
    let want_err = subst_bin(
        b"%BIN%: repetition count a{2,300} too large\n source line number 1 source file pD3.awk\n context is\n\t >>> /a{2,300}/ <<< \n",
    );
    assert_case("probe_d3", 2, b"", &want_err, &out);
}

// ---------------------------------------------------------------------------
// probe e1 — RUNTIME string-regex compile via match(): the string argument
// is the whole regex text INCLUDING its slashes, so lastre prints
// '/a{256}/' with the slashes.  The compile happens inside BEGIN (this is
// the first regexp of the process, but it has a leading '/' atom), num
// crosses 255, FATAL at runtime: exit 2, message + 'source line number 1'
// + a context line showing the surrounding statement with the string
// between >>> and <<< (note the two spaces after >>> and the trailing
// space+newline after <<<).
#[test]
fn probe_e1_runtime_match_overflow() {
    let dir = TempDir::new("pE1");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { m = match(\"aaa\", \"/a{256}/\"); print m }"],
        b"",
        None,
        None,
    );
    let want_err = subst_bin(
        b"%BIN%: repetition count /a{256}/ too large\n source line number 1\n context is\n\tBEGIN { m = match(\"aaa\", >>>  \"/a{256}/\") <<< \n",
    );
    assert_case("probe_e1", 2, b"", &want_err, &out);
}

// ---------------------------------------------------------------------------
// probe e2 — a string regex STARTING with '/' has a real atom (the '/'),
// so there is no NULL-atom case: the {00} after it collapses (zero-width)
// and does not match.  match() on 'aaa' fails: RSTART/RLENGTH stay 0/-1,
// prints '0 0 -1', exit 0.
#[test]
fn probe_e2_runtime_match_slash_atom_zero_width() {
    let dir = TempDir::new("pE2");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { m = match(\"aaa\", \"/{00}/\"); print m, RSTART, RLENGTH }"],
        b"",
        None,
        None,
    );
    assert_case("probe_e2", 0, b"0 0 -1\n", b"", &out);
}

// ---------------------------------------------------------------------------
// probe f — the FATAL formats the repetition text with %.20s: a literal
// whose regex text is 30 'a's followed by {256} prints only the FIRST 20
// chars ('a' x 20) in the message, while the source context block still
// shows the full 30-'a' literal.  byte-exact from C.
#[test]
fn probe_f_long_literal_20char_truncation() {
    let dir = TempDir::new("pF");
    // regex literal /aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa{256}/ — 30 a's, then {256}
    let mut prog = Vec::new();
    prog.extend_from_slice(b"/");
    prog.extend_from_slice(b"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"); // 30 a's
    prog.extend_from_slice(b"{256}/\n");
    write_files(dir.path(), &[("pF.awk", &prog)]);
    let out = run_awk(dir.path(), &[b"-f", b"pF.awk"], b"", None, None);
    let want_err = subst_bin(
        b"%BIN%: repetition count aaaaaaaaaaaaaaaaaaaa too large\n source line number 1 source file pF.awk\n context is\n\t >>> /aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa{256}/ <<< \n",
    );
    assert_case("probe_f", 2, b"", &want_err, &out);
}

// ---------------------------------------------------------------------------
// probe g* — POSITIVE controls: bounded repetitions that must compile, run
// and print (exit 0).  Awk regexes are leftmost-longest, so /a{1,2}/ on
// 'aaa' matches 'aa' (true), /x{0}/ is a legal ZERO-width repeat AFTER an
// atom and matches the empty string, and class atoms repeat like chars.
#[test]
fn probe_g1_positive_a2() {
    let dir = TempDir::new("pG1");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { if ((\"aa\" ~ /a{2}/)) print \"y1\" }"],
        b"",
        None,
        None,
    );
    assert_case("probe_g1", 0, b"y1\n", b"", &out);
}

#[test]
fn probe_g2_positive_a1_2() {
    let dir = TempDir::new("pG2");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { if ((\"aaa\" ~ /a{1,2}/)) print \"y2\" }"],
        b"",
        None,
        None,
    );
    assert_case("probe_g2", 0, b"y2\n", b"", &out);
}

#[test]
fn probe_g3_positive_x0_zero_width() {
    let dir = TempDir::new("pG3");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { print (\"\" ~ /x{0}/) }"],
        b"",
        None,
        None,
    );
    assert_case("probe_g3", 0, b"1\n", b"", &out);
}

#[test]
fn probe_g4_positive_class_repeat() {
    let dir = TempDir::new("pG4");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { if ((\"abc\" ~ /[a-c]{2}/)) print \"y3\" }"],
        b"",
        None,
        None,
    );
    assert_case("probe_g4", 0, b"y3\n", b"", &out);
}

#[test]
fn probe_g5_positive_n_open_plus() {
    // {n,} open-ended repeat: 2 or more 'a's must match 'aaa' (rewrite
    // appends PLUS: n-1 copies + one-or-more).
    let dir = TempDir::new("pG5");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { if ((\"aaa\" ~ /a{2,}/)) print \"y4\" }"],
        b"",
        None,
        None,
    );
    assert_case("probe_g5", 0, b"y4\n", b"", &out);
}
