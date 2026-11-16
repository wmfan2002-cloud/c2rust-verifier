// Durable integration tests for the `awk` binary (crate `awk`) covering the
// --csv option: CSV record reads (readcsvrec), CSV field splitting (fldbld), split() under --csv, RS/FS assignment warnings, and getline under --csv.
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
// csvs18_explicit_empty_multibyte and x12_utf_csv_lengths were switched
// run_awk -> run_awk_u8 (LC_ALL=C.utf8); their pre-cf7cbbb expectations
// survived C-under-C.utf8 byte-for-byte (verified by running the swapped-in C
// reference through this file's tests).
// a964213 ADDENDUM ("Wilbert van der Poel's fixes to inconsistent handling of
// -F and --csv"): AT THAT COMMIT the option-loop arms warned PER OCCURRENCE —
// the --csv arm when a -F had already set fs (old main.c:160-161) and the -F
// arm when CSV was already on (old main.c:183-184) — the -F/--csv option-order
// WARNING cases (csvw09, x01, x04; stderr "%BIN%: danger: don't set FS when
// --csv is in effect\n" with NO record/source context, because option
// processing runs while compile_time == ERROR_PRINTING) were re-captured
// byte-for-byte from the C reference built at a964213, and csvs24 was
// re-captured (--csv now CSV-splits even under a multi-char regexp FS —
// fldbld's regexp branch is gated `!CSV`).  csvw10 (two -F after --csv) and
// x05 (two --csv after -F) pinned the then-current DOUBLE message.
// 08fa2b8 ADDENDUM ("adjust version date: 20231228" / "Fix inconsistent
// handling of --csv and FS set via -v"): the per-occurrence WARNINGs were
// REMOVED from both option-loop arms and replaced by ONE post-loop check right
// after the option loop, before any program handling: main.c:203-204
// `if (CSV && (fs != NULL || lookup("FS", symtab) != NULL))
// WARNING("danger: don't set FS when --csv is in effect")`.  That is: at most
// ONE warning, whenever --csv is in effect AND the separator was set via -F
// (the local fs) OR via `-v FS=...` (the -v arm's setclvar already inserted
// "FS" into symtab; syminit has not run yet, and `-v x=1` does NOT trigger).
// The check runs before compile_time is set to COMPILING (main.c:220), so
// the warning still carries NO record/source context — identical to the
// removed a964213 arms.  Re-captured AT THIS COMMIT byte-for-byte from the C
// reference built from the per-unit view (/tmp/chorus/awkbuild-08fa2b8/a.out,
// awk version 20231228): csvw10 and x05 now expect exactly ONE warning (was
// two); the --csv-plus--v-FS cases csvs21..csvs26, csvw08 and x13 — which
// a964213 left warning-free because its arms only tested the -F `fs` global,
// missing FS set via -v (the inconsistency this commit fixes) — now carry the
// one post-loop warning on stderr with their stdout unchanged; csvs24/csvs26/
// csvs27 (the `!CSV` fldbld gate) keep their a964213 stdout; x08 and csvw14
// were added at 08fa2b8 to pin the FS-via--v orderings the other vectors do
// not cover.  All other cases below are untouched by a964213/08fa2b8 and
// keep their earlier provenance.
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
fn csv01_two_records() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "]" }'   (C exit 0)
    // stdin: b'a,b\nc,d\n'
    let dir = TempDir::new("csv01_two_records");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"]\" }"], b"a,b\x0ac,d\x0a", None, None);
    assert_case("csv01_two_records", 0, b"1-[a,b]\x0a2-[c,d]\x0a", b"", &out);
}

#[test]
fn csv02_no_newline_final() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "]" }'   (C exit 0)
    // stdin: b'a,b\nc'
    let dir = TempDir::new("csv02_no_newline_final");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"]\" }"], b"a,b\x0ac", None, None);
    assert_case("csv02_no_newline_final", 0, b"1-[a,b]\x0a2-[c]\x0a", b"", &out);
}

#[test]
fn csv03_single_no_newline() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "]" }'   (C exit 0)
    // stdin: b'abc'
    let dir = TempDir::new("csv03_single_no_newline");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"]\" }"], b"abc", None, None);
    assert_case("csv03_single_no_newline", 0, b"1-[abc]\x0a", b"", &out);
}

#[test]
fn csv04_empty_stdin() {
    // C-verified: awk '--csv' '{ print NR } END{ print "end " NR }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("csv04_empty_stdin");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR } END{ print \"end \" NR }"], b"", None, None);
    assert_case("csv04_empty_stdin", 0, b"end 0\x0a", b"", &out);
}

#[test]
fn csv05_only_newline() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "] NF=" NF }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csv05_only_newline");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"] NF=\" NF }"], b"\x0a", None, None);
    assert_case("csv05_only_newline", 0, b"1-[] NF=0\x0a", b"", &out);
}

#[test]
fn csv06_empty_crlf_line() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "] NF=" NF }'   (C exit 0)
    // stdin: b'\r\n'
    let dir = TempDir::new("csv06_empty_crlf_line");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"] NF=\" NF }"], b"\x0d\x0a", None, None);
    assert_case("csv06_empty_crlf_line", 0, b"1-[] NF=0\x0a", b"", &out);
}

#[test]
fn csv07_two_empty_lines() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "]" }'   (C exit 0)
    // stdin: b'\n\n'
    let dir = TempDir::new("csv07_two_empty_lines");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"]\" }"], b"\x0a\x0a", None, None);
    assert_case("csv07_two_empty_lines", 0, b"1-[]\x0a2-[]\x0a", b"", &out);
}

#[test]
fn csv08_crlf_records() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "]" }'   (C exit 0)
    // stdin: b'a,b\r\nc,d\r\n'
    let dir = TempDir::new("csv08_crlf_records");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"]\" }"], b"a,b\x0d\x0ac,d\x0d\x0a", None, None);
    assert_case("csv08_crlf_records", 0, b"1-[a,b]\x0a2-[c,d]\x0a", b"", &out);
}

#[test]
fn csv09_crlf_in_quotes_collapses() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "]" }'   (C exit 0)
    // stdin: b'"x\r\ny",2\r\n'
    let dir = TempDir::new("csv09_crlf_in_quotes_collapses");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"]\" }"], b"\"x\x0d\x0ay\",2\x0d\x0a", None, None);
    assert_case("csv09_crlf_in_quotes_collapses", 0, b"1-[\"x\x0ay\",2]\x0a", b"", &out);
}

#[test]
fn csv10_bare_cr_kept() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "]" }'   (C exit 0)
    // stdin: b'a\rb\n'
    let dir = TempDir::new("csv10_bare_cr_kept");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"]\" }"], b"a\x0db\x0a", None, None);
    assert_case("csv10_bare_cr_kept", 0, b"1-[a\x0db]\x0a", b"", &out);
}

#[test]
fn csv11_quoted_multiline_record() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "]" }'   (C exit 0)
    // stdin: b'"line1\nline2",x\n'
    let dir = TempDir::new("csv11_quoted_multiline_record");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"]\" }"], b"\"line1\x0aline2\",x\x0a", None, None);
    assert_case("csv11_quoted_multiline_record", 0, b"1-[\"line1\x0aline2\",x]\x0a", b"", &out);
}

#[test]
fn csv12_unclosed_quote_to_eof() {
    // C-verified: awk '--csv' '{ print NR "-[" $0 "]" } END{ print "NR=" NR }'   (C exit 0)
    // stdin: b'a,"rest\nof\nfile'
    let dir = TempDir::new("csv12_unclosed_quote_to_eof");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \"-[\" $0 \"]\" } END{ print \"NR=\" NR }"], b"a,\"rest\x0aof\x0afile", None, None);
    assert_case("csv12_unclosed_quote_to_eof", 0, b"1-[a,\"rest\x0aof\x0afile]\x0aNR=1\x0a", b"", &out);
}

#[test]
fn csv13_f_plain() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'a,b\n'
    let dir = TempDir::new("csv13_f_plain");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"a,b\x0a", None, None);
    assert_case("csv13_f_plain", 0, b"[a][b]|NF=2\x0a", b"", &out);
}

#[test]
fn csv14_f_leading_comma() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b',a\n'
    let dir = TempDir::new("csv14_f_leading_comma");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b",a\x0a", None, None);
    assert_case("csv14_f_leading_comma", 0, b"[][a]|NF=2\x0a", b"", &out);
}

#[test]
fn csv15_f_trailing_comma() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'a,\n'
    let dir = TempDir::new("csv15_f_trailing_comma");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"a,\x0a", None, None);
    assert_case("csv15_f_trailing_comma", 0, b"[a][]|NF=2\x0a", b"", &out);
}

#[test]
fn csv16_f_bare_comma() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b',\n'
    let dir = TempDir::new("csv16_f_bare_comma");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b",\x0a", None, None);
    assert_case("csv16_f_bare_comma", 0, b"[][]|NF=2\x0a", b"", &out);
}

#[test]
fn csv17_f_two_commas() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b',,\n'
    let dir = TempDir::new("csv17_f_two_commas");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b",,\x0a", None, None);
    assert_case("csv17_f_two_commas", 0, b"[][][]|NF=3\x0a", b"", &out);
}

#[test]
fn csv18_f_quoted() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'"abc"\n'
    let dir = TempDir::new("csv18_f_quoted");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"abc\"\x0a", None, None);
    assert_case("csv18_f_quoted", 0, b"[abc]|NF=1\x0a", b"", &out);
}

#[test]
fn csv19_f_quoted_doubled() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'"a""b"\n'
    let dir = TempDir::new("csv19_f_quoted_doubled");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"a\"\"b\"\x0a", None, None);
    assert_case("csv19_f_quoted_doubled", 0, b"[a\"b]|NF=1\x0a", b"", &out);
}

#[test]
fn csv20_f_unquoted_doubled_quotes() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'a""b\n'
    let dir = TempDir::new("csv20_f_unquoted_doubled_quotes");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"a\"\"b\x0a", None, None);
    assert_case("csv20_f_unquoted_doubled_quotes", 0, b"[a\"\"b]|NF=1\x0a", b"", &out);
}

#[test]
fn csv21_f_quoted_with_comma() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'"a,b"\n'
    let dir = TempDir::new("csv21_f_quoted_with_comma");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"a,b\"\x0a", None, None);
    assert_case("csv21_f_quoted_with_comma", 0, b"[a,b]|NF=1\x0a", b"", &out);
}

#[test]
fn csv22_f_four_quotes() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'""""\n'
    let dir = TempDir::new("csv22_f_four_quotes");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"\"\"\"\x0a", None, None);
    assert_case("csv22_f_four_quotes", 0, b"[\"]|NF=1\x0a", b"", &out);
}

#[test]
fn csv23_f_six_quotes() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'""""""\n'
    let dir = TempDir::new("csv23_f_six_quotes");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"\"\"\"\"\"\x0a", None, None);
    assert_case("csv23_f_six_quotes", 0, b"[\"\"]|NF=1\x0a", b"", &out);
}

#[test]
fn csv24_f_quote_x_quote() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'"""x"""\n'
    let dir = TempDir::new("csv24_f_quote_x_quote");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"\"\"x\"\"\"\x0a", None, None);
    assert_case("csv24_f_quote_x_quote", 0, b"[\"x\"]|NF=1\x0a", b"", &out);
}

#[test]
fn csv25_f_quotecomma_quote() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'""","""\n'
    let dir = TempDir::new("csv25_f_quotecomma_quote");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"\"\",\"\"\"\x0a", None, None);
    assert_case("csv25_f_quotecomma_quote", 0, b"[\",\"]|NF=1\x0a", b"", &out);
}

#[test]
fn csv26_f_quoted_empty_then_field() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'"",x\n'
    let dir = TempDir::new("csv26_f_quoted_empty_then_field");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"\",x\x0a", None, None);
    assert_case("csv26_f_quoted_empty_then_field", 0, b"[][x]|NF=2\x0a", b"", &out);
}

#[test]
fn csv27_f_quoted_empty_only() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'""\n'
    let dir = TempDir::new("csv27_f_quoted_empty_only");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"\"\x0a", None, None);
    assert_case("csv27_f_quoted_empty_only", 0, b"[]|NF=1\x0a", b"", &out);
}

#[test]
fn csv28_f_quote_mid_unquoted() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'a"b\n'
    let dir = TempDir::new("csv28_f_quote_mid_unquoted");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"a\"b\x0a", None, None);
    assert_case("csv28_f_quote_mid_unquoted", 0, b"[a\"b\x0a]|NF=1\x0a", b"", &out);
}

#[test]
fn csv29_f_spaces_preserved() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'  a , b  \n'
    let dir = TempDir::new("csv29_f_spaces_preserved");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"  a , b  \x0a", None, None);
    assert_case("csv29_f_spaces_preserved", 0, b"[  a ][ b  ]|NF=2\x0a", b"", &out);
}

#[test]
fn csv30_f_quote_space_after() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'"x" , y\n'
    let dir = TempDir::new("csv30_f_quote_space_after");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"x\" , y\x0a", None, None);
    assert_case("csv30_f_quote_space_after", 0, b"[x\" , y]|NF=1\x0a", b"", &out);
}

#[test]
fn csv31_f_empty_record_nf() {
    // C-verified: awk '--csv' '{ print "NF=" NF }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csv31_f_empty_record_nf");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print \"NF=\" NF }"], b"\x0a", None, None);
    assert_case("csv31_f_empty_record_nf", 0, b"NF=0\x0a", b"", &out);
}

#[test]
fn csv32_f_quote_then_comma_no_close() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'a,"b,c\n'
    let dir = TempDir::new("csv32_f_quote_then_comma_no_close");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"a,\"b,c\x0a", None, None);
    assert_case("csv32_f_quote_then_comma_no_close", 0, b"[a][b,c\x0a]|NF=2\x0a", b"", &out);
}

#[test]
fn csv33_f_quote_multi_field_multiline() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'"p\nq",2\n'
    let dir = TempDir::new("csv33_f_quote_multi_field_multiline");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"\"p\x0aq\",2\x0a", None, None);
    assert_case("csv33_f_quote_multi_field_multiline", 0, b"[p\x0aq][2]|NF=2\x0a", b"", &out);
}

#[test]
fn csv34_f_dos_whole() {
    // C-verified: awk '--csv' '{ for (i=1; i<=NF; i++) printf("[%s]", $i); printf("|NF=%d\\n", NF) }'   (C exit 0)
    // stdin: b'a,b\r\n"x\r\ny",2\r\n'
    let dir = TempDir::new("csv34_f_dos_whole");
    let out = run_awk(dir.path(), &[b"--csv", b"{ for (i=1; i<=NF; i++) printf(\"[%s]\", $i); printf(\"|NF=%d\\n\", NF) }"], b"a,b\x0d\x0a\"x\x0d\x0ay\",2\x0d\x0a", None, None);
    assert_case("csv34_f_dos_whole", 0, b"[a][b]|NF=2\x0a[x\x0ay][2]|NF=2\x0a", b"", &out);
}

#[test]
fn csv35_f_field_number_is_number() {
    // C-verified: awk '--csv' '{ print $1+0, $2+0 }'   (C exit 0)
    // stdin: b'12,34\n'
    let dir = TempDir::new("csv35_f_field_number_is_number");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print $1+0, $2+0 }"], b"12,34\x0a", None, None);
    assert_case("csv35_f_field_number_is_number", 0, b"12 34\x0a", b"", &out);
}

#[test]
fn csv36_f_quoted_numeric() {
    // C-verified: awk '--csv' '{ print $1+0 }'   (C exit 0)
    // stdin: b'"007"\n'
    let dir = TempDir::new("csv36_f_quoted_numeric");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print $1+0 }"], b"\"007\"\x0a", None, None);
    assert_case("csv36_f_quoted_numeric", 0, b"7\x0a", b"", &out);
}

#[test]
fn csvs01_split_plain() {
    // C-verified: awk '--csv' '{ n=split($0,a); printf("n=%d", n); for (i=1; i<=n; i++) printf("[%s]", a[i]); printf("\\n") }'   (C exit 0)
    // stdin: b'a,b\n'
    let dir = TempDir::new("csvs01_split_plain");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); printf(\"n=%d\", n); for (i=1; i<=n; i++) printf(\"[%s]\", a[i]); printf(\"\\n\") }"], b"a,b\x0a", None, None);
    assert_case("csvs01_split_plain", 0, b"n=2[a][b]\x0a", b"", &out);
}

#[test]
fn csvs02_split_lead_comma() {
    // C-verified: awk '--csv' '{ n=split($0,a); printf("n=%d", n); for (i=1; i<=n; i++) printf("[%s]", a[i]); printf("\\n") }'   (C exit 0)
    // stdin: b',a\n'
    let dir = TempDir::new("csvs02_split_lead_comma");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); printf(\"n=%d\", n); for (i=1; i<=n; i++) printf(\"[%s]\", a[i]); printf(\"\\n\") }"], b",a\x0a", None, None);
    assert_case("csvs02_split_lead_comma", 0, b"n=2[][a]\x0a", b"", &out);
}

#[test]
fn csvs03_split_trail_comma() {
    // C-verified: awk '--csv' '{ n=split($0,a); printf("n=%d", n); for (i=1; i<=n; i++) printf("[%s]", a[i]); printf("\\n") }'   (C exit 0)
    // stdin: b'a,\n'
    let dir = TempDir::new("csvs03_split_trail_comma");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); printf(\"n=%d\", n); for (i=1; i<=n; i++) printf(\"[%s]\", a[i]); printf(\"\\n\") }"], b"a,\x0a", None, None);
    assert_case("csvs03_split_trail_comma", 0, b"n=2[a][]\x0a", b"", &out);
}

#[test]
fn csvs04_split_bare_comma() {
    // C-verified: awk '--csv' '{ n=split($0,a); printf("n=%d", n); for (i=1; i<=n; i++) printf("[%s]", a[i]); printf("\\n") }'   (C exit 0)
    // stdin: b',\n'
    let dir = TempDir::new("csvs04_split_bare_comma");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); printf(\"n=%d\", n); for (i=1; i<=n; i++) printf(\"[%s]\", a[i]); printf(\"\\n\") }"], b",\x0a", None, None);
    assert_case("csvs04_split_bare_comma", 0, b"n=2[][]\x0a", b"", &out);
}

#[test]
fn csvs05_split_quoted() {
    // C-verified: awk '--csv' '{ n=split($0,a); printf("n=%d", n); for (i=1; i<=n; i++) printf("[%s]", a[i]); printf("\\n") }'   (C exit 0)
    // stdin: b'"a,b",c\n'
    let dir = TempDir::new("csvs05_split_quoted");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); printf(\"n=%d\", n); for (i=1; i<=n; i++) printf(\"[%s]\", a[i]); printf(\"\\n\") }"], b"\"a,b\",c\x0a", None, None);
    assert_case("csvs05_split_quoted", 0, b"n=2[a,b][c]\x0a", b"", &out);
}

#[test]
fn csvs06_split_quoted_doubled() {
    // C-verified: awk '--csv' '{ n=split($0,a); printf("n=%d", n); for (i=1; i<=n; i++) printf("[%s]", a[i]); printf("\\n") }'   (C exit 0)
    // stdin: b'"a""b"\n'
    let dir = TempDir::new("csvs06_split_quoted_doubled");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); printf(\"n=%d\", n); for (i=1; i<=n; i++) printf(\"[%s]\", a[i]); printf(\"\\n\") }"], b"\"a\"\"b\"\x0a", None, None);
    assert_case("csvs06_split_quoted_doubled", 0, b"n=1[a\"b]\x0a", b"", &out);
}

#[test]
fn csvs07_split_spaces() {
    // C-verified: awk '--csv' '{ n=split($0,a); printf("n=%d", n); for (i=1; i<=n; i++) printf("[%s]", a[i]); printf("\\n") }'   (C exit 0)
    // stdin: b'  a , b  \n'
    let dir = TempDir::new("csvs07_split_spaces");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); printf(\"n=%d\", n); for (i=1; i<=n; i++) printf(\"[%s]\", a[i]); printf(\"\\n\") }"], b"  a , b  \x0a", None, None);
    assert_case("csvs07_split_spaces", 0, b"n=2[  a ][ b  ]\x0a", b"", &out);
}

#[test]
fn csvs08_split_empty_rec() {
    // C-verified: awk '--csv' '{ n=split($0,a); printf("n=%d", n); for (i=1; i<=n; i++) printf("[%s]", a[i]); printf("\\n") }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs08_split_empty_rec");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); printf(\"n=%d\", n); for (i=1; i<=n; i++) printf(\"[%s]\", a[i]); printf(\"\\n\") }"], b"\x0a", None, None);
    assert_case("csvs08_split_empty_rec", 0, b"n=1[]\x0a", b"", &out);
}

#[test]
fn csvs09_split_quote_empty() {
    // C-verified: awk '--csv' '{ n=split($0,a); printf("n=%d", n); for (i=1; i<=n; i++) printf("[%s]", a[i]); printf("\\n") }'   (C exit 0)
    // stdin: b'""\n'
    let dir = TempDir::new("csvs09_split_quote_empty");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); printf(\"n=%d\", n); for (i=1; i<=n; i++) printf(\"[%s]\", a[i]); printf(\"\\n\") }"], b"\"\"\x0a", None, None);
    assert_case("csvs09_split_quote_empty", 0, b"n=1[]\x0a", b"", &out);
}

#[test]
fn csvs11_split_numeric_fields() {
    // C-verified: awk '--csv' '{ n=split("12,\\"34\\",x",a); print n, a[1]+0, a[2]+0, a[3] }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs11_split_numeric_fields");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split(\"12,\\\"34\\\",x\",a); print n, a[1]+0, a[2]+0, a[3] }"], b"\x0a", None, None);
    assert_case("csvs11_split_numeric_fields", 0, b"3 12 34 x\x0a", b"", &out);
}

#[test]
fn csvs12_split_no3rd_default_fs_tab() {
    // C-verified: awk '--csv' '{ n=split("a\\tb",a); print n, "[" a[1] "]" }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs12_split_no3rd_default_fs_tab");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split(\"a\\tb\",a); print n, \"[\" a[1] \"]\" }"], b"\x0a", None, None);
    assert_case("csvs12_split_no3rd_default_fs_tab", 0, b"1 [a\x09b]\x0a", b"", &out);
}

#[test]
fn csvs13_explicit_comma() {
    // C-verified: awk '--csv' '{ n=split("a,b",a,","); print n, a[1], a[2] }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs13_explicit_comma");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split(\"a,b\",a,\",\"); print n, a[1], a[2] }"], b"\x0a", None, None);
    assert_case("csvs13_explicit_comma", 0, b"2 a b\x0a", b"", &out);
}

#[test]
fn csvs14_explicit_comma_quotes_not_special() {
    // C-verified: awk '--csv' '{ n=split("\\"a,b\\",c",a,","); print n, "[" a[1] "]", "[" a[2] "]" }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs14_explicit_comma_quotes_not_special");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split(\"\\\"a,b\\\",c\",a,\",\"); print n, \"[\" a[1] \"]\", \"[\" a[2] \"]\" }"], b"\x0a", None, None);
    assert_case("csvs14_explicit_comma_quotes_not_special", 0, b"3 [\"a] [b\"]\x0a", b"", &out);
}

#[test]
fn csvs15_explicit_space() {
    // C-verified: awk '--csv' '{ n=split("a,b c",a," "); print n, a[1] }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs15_explicit_space");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split(\"a,b c\",a,\" \"); print n, a[1] }"], b"\x0a", None, None);
    assert_case("csvs15_explicit_space", 0, b"2 a,b\x0a", b"", &out);
}

#[test]
fn csvs16_explicit_regex() {
    // C-verified: awk '--csv' '{ n=split("a,b;c",a,/[.,;]/); print n, a[1], a[2], a[3] }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs16_explicit_regex");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split(\"a,b;c\",a,/[.,;]/); print n, a[1], a[2], a[3] }"], b"\x0a", None, None);
    assert_case("csvs16_explicit_regex", 0, b"3 a b c\x0a", b"", &out);
}

#[test]
fn csvs17_explicit_empty() {
    // C-verified: awk '--csv' '{ n=split("ab",a,""); print n, a[1], a[2] }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs17_explicit_empty");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split(\"ab\",a,\"\"); print n, a[1], a[2] }"], b"\x0a", None, None);
    assert_case("csvs17_explicit_empty", 0, b"2 a b\x0a", b"", &out);
}

#[test]
fn csvs18_explicit_empty_multibyte() {
    // C-verified: awk '--csv' '{ n=split("αβγ",a,""); print n, a[1], a[2], a[3] }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs18_explicit_empty_multibyte");
    let out = run_awk_u8(dir.path(), &[b"--csv", b"{ n=split(\"\xce\xb1\xce\xb2\xce\xb3\",a,\"\"); print n, a[1], a[2], a[3] }"], b"\x0a", None, None);
    assert_case("csvs18_explicit_empty_multibyte", 0, b"3 \xce\xb1 \xce\xb2 \xce\xb3\x0a", b"", &out);
}

#[test]
fn csvs19_empty_string_csv() {
    // C-verified: awk '--csv' '{ n=split("",a); print n, (1 in a) }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs19_empty_string_csv");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split(\"\",a); print n, (1 in a) }"], b"\x0a", None, None);
    assert_case("csvs19_empty_string_csv", 0, b"1 1\x0a", b"", &out);
}

#[test]
fn csvs20_empty_string_normal() {
    // C-verified: awk '{ n=split("",a); print n, (1 in a) }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvs20_empty_string_normal");
    let out = run_awk(dir.path(), &[b"{ n=split(\"\",a); print n, (1 in a) }"], b"\x0a", None, None);
    assert_case("csvs20_empty_string_normal", 0, b"0 0\x0a", b"", &out);
}

#[test]
fn csvs21_csv_fs_regex_wins() {
    // C-verified: awk '--csv' '-v' 'FS=,' '{ n=split($0,a); print n, a[1], a[2] }'   (C exit 0)
    // stdin: b'x,y\n'
    // Commit 08fa2b8: --csv with FS set via -v now emits the ONE post-loop
    // warning (main.c:203-204 — the -v arm's setclvar inserted "FS" into
    // symtab before the check runs, so lookup finds it; a964213 left this
    // order warning-free because its --csv arm only tested the -F `fs`
    // global).  Re-captured vs the 08fa2b8 C reference.
    let dir = TempDir::new("csvs21_csv_fs_regex_wins");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-v", b"FS=,", b"{ n=split($0,a); print n, a[1], a[2] }"], b"x,y\x0a", None, None);
    assert_case("csvs21_csv_fs_regex_wins", 0, b"2 x y\x0a", &want_err, &out);
}

#[test]
fn csvs22_csv_fs_2char_regex() {
    // C-verified: awk '--csv' '-v' 'FS=, ' '{ n=split($0,a); print n, "[" a[1] "]" }'   (C exit 0)
    // stdin: b'x, y\n'
    // Commit 08fa2b8: one post-loop warning (main.c:203-204) because FS was
    // set via -v while --csv is in effect; re-captured vs the 08fa2b8 C
    // reference (stderr gains exactly the one warning line; stdout/exit are
    // unchanged from the earlier capture).
    let dir = TempDir::new("csvs22_csv_fs_2char_regex");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-v", b"FS=, ", b"{ n=split($0,a); print n, \"[\" a[1] \"]\" }"], b"x, y\x0a", None, None);
    assert_case("csvs22_csv_fs_2char_regex", 0, b"2 [x]\x0a", &want_err, &out);
}

#[test]
fn csvs23_csv_fs_multi_regex_split_implicit() {
    // C-verified: awk '--csv' '-v' 'FS=ab' '{ n=split($0,a); print n, a[1], a[2] }'   (C exit 0)
    // stdin: b'xaby\n'
    // Commit 08fa2b8: one post-loop warning (main.c:203-204) because FS was
    // set via -v while --csv is in effect; re-captured vs the 08fa2b8 C
    // reference (stderr gains exactly the one warning line).
    let dir = TempDir::new("csvs23_csv_fs_multi_regex_split_implicit");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-v", b"FS=ab", b"{ n=split($0,a); print n, a[1], a[2] }"], b"xaby\x0a", None, None);
    assert_case("csvs23_csv_fs_multi_regex_split_implicit", 0, b"2 x y\x0a", &want_err, &out);
}

#[test]
fn csvs24_csv_fs_regex_fields() {
    // C-verified: awk '--csv' '-v' 'FS=, ' '{ print NF, "[" $1 "]", "[" $2 "]" }'   (C exit 0)
    // stdin: b'x, y\n'
    // Commit a964213 (Wilbert van der Poel's -F/--csv consistency fix):
    // under --csv a multi-char (regexp) FS no longer wins over CSV
    // splitting — fldbld's regexp branch is gated `!CSV`, so the record is
    // CSV-split and $2 keeps its leading space.  Re-captured vs the a964213
    // C reference: `2 [x] [ y]`.
    // Commit 08fa2b8: stderr gains exactly ONE post-loop warning (main.c:
    // 203-204, FS set via -v while --csv is in effect); stdout/exit
    // unchanged.  Re-captured vs the 08fa2b8 C reference.
    let dir = TempDir::new("csvs24_csv_fs_regex_fields");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-v", b"FS=, ", b"{ print NF, \"[\" $1 \"]\", \"[\" $2 \"]\" }"], b"x, y\x0a", None, None);
    assert_case("csvs24_csv_fs_regex_fields", 0, b"2 [x] [ y]\x0a", &want_err, &out);
}

#[test]
fn csvs25_csv_fs_single_comma_ignored_for_fields() {
    // C-verified: awk '--csv' '-v' 'FS=,' '{ print NF, "[" $1 "]" }'   (C exit 0)
    // stdin: b'"p,q",r\n'
    // Commit 08fa2b8: one post-loop warning (main.c:203-204, FS set via -v
    // while --csv is in effect); re-captured vs the 08fa2b8 C reference
    // (stderr gains exactly the one warning line; stdout/exit unchanged).
    let dir = TempDir::new("csvs25_csv_fs_single_comma_ignored_for_fields");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-v", b"FS=,", b"{ print NF, \"[\" $1 \"]\" }"], b"\"p,q\",r\x0a", None, None);
    assert_case("csvs25_csv_fs_single_comma_ignored_for_fields", 0, b"2 [p,q]\x0a", &want_err, &out);
}

#[test]
fn csvs26_fs_regex_fields_multirec() {
    // C-verified: awk '--csv' '-v' 'FS=, ' '{ print NF, "[" $1 "]", "[" $2 "]" }'   (C exit 0)
    // stdin: b'"p,q", r\nx, y\n'
    // Commit a964213: the `!CSV` gate on fldbld's regexp branch (lib.c:402)
    // holds PER RECORD — every record of a multi-record stream CSV-splits
    // under the two-char (regexp) FS ", ", and quoted fields still merge
    // into one field (record 1: [p,q] [ r]).  Captured vs the a964213 C
    // reference: `2 [p,q] [ r]\n2 [x] [ y]`.
    // Commit 08fa2b8: stderr gains exactly ONE post-loop warning (main.c:
    // 203-204, FS set via -v while --csv is in effect); stdout/exit
    // unchanged.  Re-captured vs the 08fa2b8 C reference.
    let dir = TempDir::new("csvs26_fs_regex_fields_multirec");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-v", b"FS=, ", b"{ print NF, \"[\" $1 \"]\", \"[\" $2 \"]\" }"], b"\"p,q\", r\x0ax, y\x0a", None, None);
    assert_case("csvs26_fs_regex_fields_multirec", 0, b"2 [p,q] [ r]\x0a2 [x] [ y]\x0a", &want_err, &out);
}

#[test]
fn csvs27_fs_regex_dashF_multirec() {
    // C-verified: awk '--csv' '-F, ' '{ print NF, "[" $1 "]", "[" $2 "]" }'   (C exit 0)
    // stdin: b'"p,q", r\nx, y\n'
    // Commit a964213 headline scenario: a MULTI-CHAR (regexp) FS given via
    // -F after --csv warns (main.c:183-184 `if (CSV) WARNING(...)`) yet no
    // longer steals the record from CSV splitting (fldbld's regexp branch is
    // gated `!CSV`) — stdout is exactly the csvs26 CSV split, stderr carries
    // the one -F warning.  Captured vs the a964213 C reference.
    let dir = TempDir::new("csvs27_fs_regex_dashF_multirec");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-F, ", b"{ print NF, \"[\" $1 \"]\", \"[\" $2 \"]\" }"], b"\"p,q\", r\x0ax, y\x0a", None, None);
    assert_case("csvs27_fs_regex_dashF_multirec", 0, b"2 [p,q] [ r]\x0a2 [x] [ y]\x0a", &want_err, &out);
}

#[test]
fn csvw01_begin_fs() {
    // C-verified: awk '--csv' 'BEGIN { FS = "," }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("csvw01_begin_fs");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN { FS = \",\" }"], b"", None, None);
    assert_case("csvw01_begin_fs", 0, b"", &want_err, &out);
}

#[test]
fn csvw02_begin_rs() {
    // C-verified: awk '--csv' 'BEGIN { RS = "\\n" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("csvw02_begin_rs");
    let want_err = subst_bin(b"%BIN%: danger: don't set RS when --csv is in effect\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN { RS = \"\\n\" }"], b"", None, None);
    assert_case("csvw02_begin_rs", 0, b"", &want_err, &out);
}

#[test]
fn csvw03_begin_both_order() {
    // C-verified: awk '--csv' 'BEGIN { RS = "\\n"; FS = "," }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("csvw03_begin_both_order");
    let want_err = subst_bin(b"%BIN%: danger: don't set RS when --csv is in effect\x0a source line number 1\x0a%BIN%: danger: don't set FS when --csv is in effect\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN { RS = \"\\n\"; FS = \",\" }"], b"", None, None);
    assert_case("csvw03_begin_both_order", 0, b"", &want_err, &out);
}

#[test]
fn csvw04_begin_both_rev() {
    // C-verified: awk '--csv' 'BEGIN { FS = ","; RS = "\\n" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("csvw04_begin_both_rev");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a source line number 1\x0a%BIN%: danger: don't set RS when --csv is in effect\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN { FS = \",\"; RS = \"\\n\" }"], b"", None, None);
    assert_case("csvw04_begin_both_rev", 0, b"", &want_err, &out);
}

#[test]
fn csvw05_record_assign() {
    // C-verified: awk '--csv' '{ FS = "," }'   (C exit 0)
    // stdin: b'a,b\nc,d\n'
    let dir = TempDir::new("csvw05_record_assign");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a input record number 1, file \x0a source line number 1\x0a%BIN%: danger: don't set FS when --csv is in effect\x0a input record number 2, file \x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"{ FS = \",\" }"], b"a,b\x0ac,d\x0a", None, None);
    assert_case("csvw05_record_assign", 0, b"", &want_err, &out);
}

#[test]
fn csvw06_rs_in_func() {
    // C-verified: awk '--csv' 'function f(){ RS="\\n" } BEGIN{ f() }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("csvw06_rs_in_func");
    let want_err = subst_bin(b"%BIN%: danger: don't set RS when --csv is in effect\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"function f(){ RS=\"\\n\" } BEGIN{ f() }"], b"", None, None);
    assert_case("csvw06_rs_in_func", 0, b"", &want_err, &out);
}

#[test]
fn csvw07_nocsv_no_warn() {
    // C-verified: awk 'BEGIN { FS = ","; RS = "x" }'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("csvw07_nocsv_no_warn");
    let out = run_awk(dir.path(), &[b"BEGIN { FS = \",\"; RS = \"x\" }"], b"", None, None);
    assert_case("csvw07_nocsv_no_warn", 0, b"", b"", &out);
}

#[test]
fn csvw08_dashv_fs() {
    // C-verified: awk '--csv' '-v' 'FS=,' 'BEGIN{ print 1 }'   (C exit 0)
    // stdin: b''
    // Commit 08fa2b8: `--csv` with FS set via -v emits the ONE post-loop
    // warning (main.c:203-204 — lookup("FS", symtab) finds the symbol the -v
    // arm's setclvar inserted; pre-08fa2b8 C never warned for this order
    // because its --csv arm only checked the -F `fs` global — the exact
    // inconsistency this commit fixes).  Re-captured vs the 08fa2b8 C
    // reference: stderr = the one warning line, stdout "1", exit 0.
    let dir = TempDir::new("csvw08_dashv_fs");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-v", b"FS=,", b"BEGIN{ print 1 }"], b"", None, None);
    assert_case("csvw08_dashv_fs", 0, b"1\x0a", &want_err, &out);
}

#[test]
fn csvw09_dashF() {
    // C-verified: awk '--csv' '-F,' 'BEGIN{ print 1 }'   (C exit 0)
    // stdin: b''
    // Commit a964213: a -F after --csv now warns (main.c:183-184 `if (CSV)
    // WARNING(...)`); re-captured vs the a964213 C reference.
    let dir = TempDir::new("csvw09_dashF");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-F,", b"BEGIN{ print 1 }"], b"", None, None);
    assert_case("csvw09_dashF", 0, b"1\x0a", &want_err, &out);
}

#[test]
fn csvw10_dashF_twice() {
    // C-verified: awk '--csv' '-F,' '-F;' 'BEGIN{ print 1 }'   (C exit 0)
    // stdin: b''
    // Commit 08fa2b8 ("Fix inconsistent handling of --csv and FS set via
    // -v"): the per-occurrence -F-arm WARNING a964213 added (old main.c:183-
    // 184, two -F options after --csv -> message twice) was REMOVED; the ONE
    // post-loop check (main.c:203-204) fires on the fs != NULL arm only once
    // regardless of how many -F options ran.  Re-captured vs the 08fa2b8 C
    // reference: stderr = the warning exactly ONCE (no record/source context
    // at option-processing time), stdout "1", exit 0.
    let dir = TempDir::new("csvw10_dashF_twice");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-F,", b"-F;", b"BEGIN{ print 1 }"], b"", None, None);
    assert_case("csvw10_dashF_twice", 0, b"1\x0a", &want_err, &out);
}

#[test]
fn csvw11_assign_in_end() {
    // C-verified: awk '--csv' 'END { FS = "," }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("csvw11_assign_in_end");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a input record number 1, file \x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"END { FS = \",\" }"], b"\x0a", None, None);
    assert_case("csvw11_assign_in_end", 0, b"", &want_err, &out);
}

#[test]
fn csvw13_lineno2() {
    // C-verified: awk '--csv' 'BEGIN {\n FS = ","\n}'   (C exit 0)
    // stdin: b''
    let dir = TempDir::new("csvw13_lineno2");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a source line number 2\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN {\x0a FS = \",\"\x0a}"], b"", None, None);
    assert_case("csvw13_lineno2", 0, b"", &want_err, &out);
}

#[test]
fn csvw14_dashv_fs_no_csv() {
    // C-verified: awk '-v' 'FS=,' 'BEGIN{ print 1 }'   (C exit 0)
    // stdin: b''
    // Commit 08fa2b8: with NO --csv, setting FS via -v must NOT warn — the
    // post-loop check (main.c:203-204) requires CSV in effect; csvw08 is the
    // CSV twin of this vector (there the one warning fires).  Re-captured vs
    // the 08fa2b8 C reference: stderr empty, stdout "1", exit 0.
    let dir = TempDir::new("csvw14_dashv_fs_no_csv");
    let out = run_awk(dir.path(), &[b"-v", b"FS=,", b"BEGIN{ print 1 }"], b"", None, None);
    assert_case("csvw14_dashv_fs_no_csv", 0, b"1\x0a", b"", &out);
}

#[test]
fn csvg01_getline_file_no_nl() {
    // C-verified: awk '--csv' 'BEGIN{ while ((getline x < "g.csv") > 0) print ">" x }'   (C exit 0)
    // stdin: b''
    // file g.csv: b'a,b\nc'
    let dir = TempDir::new("csvg01_getline_file_no_nl");
    write_files(dir.path(), &[
        ("g.csv", b"a,b\x0ac"),
    ]);
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN{ while ((getline x < \"g.csv\") > 0) print \">\" x }"], b"", None, None);
    assert_case("csvg01_getline_file_no_nl", 0, b">a,b\x0a", b"", &out);
}

#[test]
fn csvg02_getline_file_with_nl() {
    // C-verified: awk '--csv' 'BEGIN{ while ((getline x < "g.csv") > 0) print ">" x }'   (C exit 0)
    // stdin: b''
    // file g.csv: b'a,b\nc\n'
    let dir = TempDir::new("csvg02_getline_file_with_nl");
    write_files(dir.path(), &[
        ("g.csv", b"a,b\x0ac\x0a"),
    ]);
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN{ while ((getline x < \"g.csv\") > 0) print \">\" x }"], b"", None, None);
    assert_case("csvg02_getline_file_with_nl", 0, b">a,b\x0a>c\x0a", b"", &out);
}

#[test]
fn csvg04_getline_no_var_file() {
    // C-verified: awk '--csv' 'BEGIN{ while ((getline < "g.csv") > 0) print ">" $0 }'   (C exit 0)
    // stdin: b''
    // file g.csv: b'a,b\nc'
    let dir = TempDir::new("csvg04_getline_no_var_file");
    write_files(dir.path(), &[
        ("g.csv", b"a,b\x0ac"),
    ]);
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN{ while ((getline < \"g.csv\") > 0) print \">\" $0 }"], b"", None, None);
    assert_case("csvg04_getline_no_var_file", 0, b">a,b\x0a", b"", &out);
}

#[test]
fn csvg05_getline_mixed_csv_embedded() {
    // C-verified: awk '--csv' 'BEGIN{ n=(getline x < "g.csv"); print n "[" x "]"; n=(getline x < "g.csv"); print n "[" x "]" }'   (C exit 0)
    // stdin: b''
    // file g.csv: b'"x\ny",2\nz\n'
    let dir = TempDir::new("csvg05_getline_mixed_csv_embedded");
    write_files(dir.path(), &[
        ("g.csv", b"\"x\x0ay\",2\x0az\x0a"),
    ]);
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN{ n=(getline x < \"g.csv\"); print n \"[\" x \"]\"; n=(getline x < \"g.csv\"); print n \"[\" x \"]\" }"], b"", None, None);
    assert_case("csvg05_getline_mixed_csv_embedded", 0, b"1[\"x\x0ay\",2]\x0a1[z]\x0a", b"", &out);
}

#[test]
fn csvg06_main_loop_big_unterminated() {
    // The commit-3c2e168a fix subject ("readcvsrec called with the wrong
    // pointers, causing awk to crash when the buffer is reallocated to read
    // longer than 8k csv records") at the awk-program level: a csv data
    // file whose FINAL record (no trailing newline) exceeds the 8192-byte
    // initial buffer is still delivered by the main loop.  C-verified at
    // 3c2e168a (awkbuild-3c2e168/a.out): records "x,y" (3 bytes) and
    // 9000 'A's (no trailing newline) print "1:3" and "2:9000", exit 0,
    // empty stderr.  Deterministic in C: even where readrec's CSV isrec
    // test would return 0 at EOF, getrec's `c != 0 || buf[0] != '\0'`
    // fallback (lib.c:182) keeps the record (content IS in the buffer).
    // stdin: b''
    // file g.csv: b'x,y\n' + 9000 x 'A'   (9004 bytes total)
    let dir = TempDir::new("csvg06_main_loop_big_unterminated");
    let mut data: Vec<u8> = b"x,y\x0a".to_vec();
    data.extend(std::iter::repeat(b'A').take(9000));
    write_files(dir.path(), &[("g.csv", &data)]);
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \":\" length($0) }", b"g.csv"], b"", None, None);
    assert_case("csvg06_main_loop_big_unterminated", 0, b"1:3\x0a2:9000\x0a", b"", &out);
}

#[test]
fn csvg07_main_loop_grown_buffer_reuse() {
    // commit-3c2e168a growth propagation across RECORDS: the middle record
    // (9000 'A' + '\n') grows the 8192-byte initial buffer inside
    // readcsvrec; the FOLLOWING short record ("z\n") is then read into the
    // grown buffer through the same getrec/readrec state.  Pre-fix C
    // republished the stale freed pointer after the growth, so the post-
    // growth reads (record 3 AND the record-2 tail itself) were corrupted;
    // post-fix the buffer handoff survives.  C-verified at 3c2e168a
    // (awkbuild-3c2e168/a.out, LC_ALL=C): prints "1:1\n2:9000\n3:1\n",
    // exit 0, empty stderr.  \n-terminated records throughout, so readrec's
    // CSV isrec returns 1 on c == '\n' — deterministic in C (no EOF-lottery).
    // stdin: b''
    // file g.csv: b'a\n' + 9000 x 'A' + b'\n' + b'z\n'   (9006 bytes total)
    let dir = TempDir::new("csvg07_main_loop_grown_buffer_reuse");
    let mut data: Vec<u8> = b"a\x0a".to_vec();
    data.extend(std::iter::repeat(b'A').take(9000));
    data.extend_from_slice(b"\x0az\x0a");
    write_files(dir.path(), &[("g.csv", &data)]);
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \":\" length($0) }", b"g.csv"], b"", None, None);
    assert_case("csvg07_main_loop_grown_buffer_reuse", 0, b"1:1\x0a2:9000\x0a3:1\x0a", b"", &out);
}

#[test]
fn csvg08_getline_big_terminated_record() {
    // commit-3c2e168a at the `getline v < file` path: a 9000-byte
    // \n-TERMINATED csv record read through awkgetline.  awkgetline sizes
    // its record window from recsize (8192) and calls readrec; the growth
    // propagates back through readrec's locals (fix subject) and the
    // getline return is 1 on c == '\n' — deterministic in C (the
    // move-vs-in-place EOF lottery only exists for UNTERMINATED >= entry
    // records, which this vector deliberately avoids).  C-verified at
    // 3c2e168a (awkbuild-3c2e168/a.out, LC_ALL=C): prints "1 9000", exit 0,
    // empty stderr.
    // stdin: b''
    // file g.csv: 9000 x 'A' + b'\n'
    let dir = TempDir::new("csvg08_getline_big_terminated_record");
    let mut data: Vec<u8> = std::iter::repeat(b'A').take(9000).collect();
    data.push(b'\n');
    write_files(dir.path(), &[("g.csv", &data)]);
    let out = run_awk(dir.path(), &[b"--csv", b"BEGIN{ n=(getline x < \"g.csv\"); print n, length(x) }"], b"", None, None);
    assert_case("csvg08_getline_big_terminated_record", 0, b"1 9000\x0a", b"", &out);
}

#[test]
fn csvg09_grown_window_then_unterminated_fits() {
    // commit-3c2e168a entry-size relativity at the main-loop level: the
    // first record (10000 'A' + '\n') grows the persistent getrec window
    // from 8192 to 16384 (adjbuf quantum recsize); the FINAL record (9000
    // 'B', no trailing newline) then FITS the grown window, so readrec's
    // CSV isrec test (lib.c:235) returns 0 for it (no adjbuf is attempted —
    // deterministic in C, no realloc ⇒ no move-vs-in-place lottery) and the
    // record is kept only by getrec's `c != 0 || buf[0] != '\0'` fallback
    // (lib.c:182).  The main-loop observable is identical for a fresh-8192
    // window (csvg06) — what differs here is the heap trajectory: the
    // unterminated tail is read from the ALREADY-GROWN window that the
    // 3c2e168a fix propagates through readrec's locals (pre-fix, record 1's
    // growth republished the stale freed pointer and corrupted the tail
    // read).  C-verified at 3c2e168a (awkbuild-3c2e168/a.out, LC_ALL=C):
    // prints "1:10000\n2:9000\n", exit 0, empty stderr.
    // stdin: b''
    // file g.csv: 10000 x 'A' + b'\n' + 9000 x 'B'   (19001 bytes total)
    let dir = TempDir::new("csvg09_grown_window_then_unterminated_fits");
    let mut data: Vec<u8> = std::iter::repeat(b'A').take(10000).collect();
    data.push(b'\n');
    data.extend(std::iter::repeat(b'B').take(9000));
    write_files(dir.path(), &[("g.csv", &data)]);
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \":\" length($0) }", b"g.csv"], b"", None, None);
    assert_case("csvg09_grown_window_then_unterminated_fits", 0, b"1:10000\x0a2:9000\x0a", b"", &out);
}

#[test]
fn x01_csv_pos_after_F() {
    // C-verified: awk '-F,' '--csv' '{ print NF }'   (C exit 0)
    // stdin: b'a,b\n'
    // Commit a964213 (Wilbert van der Poel's -F/--csv consistency fix):
    // --csv seen AFTER a -F warns "danger: don't set FS when --csv is in
    // effect" (main.c:160-161 `if (fs) WARNING(...)`) — re-captured vs the
    // a964213 C reference (stderr = message + error()'s newline; option
    // processing runs at compile_time == ERROR_PRINTING so no record/source
    // context follows).
    let dir = TempDir::new("x01_csv_pos_after_F");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"-F,", b"--csv", b"{ print NF }"], b"a,b\x0a", None, None);
    assert_case("x01_csv_pos_after_F", 0, b"2\x0a", &want_err, &out);
}

#[test]
fn x02_csv_twice() {
    // C-verified: awk '--csv' '--csv' '{ print NF }'   (C exit 0)
    // stdin: b'a,b\n'
    let dir = TempDir::new("x02_csv_twice");
    let out = run_awk(dir.path(), &[b"--csv", b"--csv", b"{ print NF }"], b"a,b\x0a", None, None);
    assert_case("x02_csv_twice", 0, b"2\x0a", b"", &out);
}

#[test]
fn x03_csv_after_dashv() {
    // C-verified: awk '-v' 'x=1' '--csv' '{ print x, NF }'   (C exit 0)
    // stdin: b'a,b\n'
    let dir = TempDir::new("x03_csv_after_dashv");
    let out = run_awk(dir.path(), &[b"-v", b"x=1", b"--csv", b"{ print x, NF }"], b"a,b\x0a", None, None);
    assert_case("x03_csv_after_dashv", 0, b"1 2\x0a", b"", &out);
}

#[test]
fn x04_csv_with_F_ignored() {
    // C-verified: awk '--csv' '-F;' '{ print NF }'   (C exit 0)
    // stdin: b'a,b\n'
    // Commit a964213: a -F after --csv now warns (main.c:183-184 `if (CSV)
    // WARNING(...)`); re-captured vs the a964213 C reference.  The CSV
    // splitting itself is unchanged: the single-char FS stays ignored and
    // NF is 2.
    let dir = TempDir::new("x04_csv_with_F_ignored");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-F;", b"{ print NF }"], b"a,b\x0a", None, None);
    assert_case("x04_csv_with_F_ignored", 0, b"2\x0a", &want_err, &out);
}

#[test]
fn x05_csv_twice_after_dashF() {
    // C-verified: awk '-F,' '--csv' '--csv' '{ print NF }'   (C exit 0)
    // stdin: b'a,b\n'
    // Commit 08fa2b8 ("Fix inconsistent handling of --csv and FS set via
    // -v"): the per-occurrence --csv-arm WARNING a964213 added (old main.c:
    // 160-161, a second --csv after -F warned again even though CSV was
    // already on) was REMOVED; the ONE post-loop check (main.c:203-204)
    // fires on the fs != NULL arm only once no matter how many --csv
    // options ran.  Re-captured vs the 08fa2b8 C reference: stderr = the
    // warning exactly ONCE, stdout "2", exit 0.  Contrast x02 (--csv --csv
    // with no -F at all: no warning) and x01 (a single --csv after -F: one
    // warning — unchanged at 08fa2b8).
    let dir = TempDir::new("x05_csv_twice_after_dashF");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"-F,", b"--csv", b"--csv", b"{ print NF }"], b"a,b\x0a", None, None);
    assert_case("x05_csv_twice_after_dashF", 0, b"2\x0a", &want_err, &out);
}

#[test]
fn x06_csv_argv_fs_assign() {
    // C-verified: awk '--csv' 'FS=,' '{ print NF }'   (C exit 2)
    // stdin: b'a,b\n'
    let dir = TempDir::new("x06_csv_argv_fs_assign");
    let want_err = subst_bin(b"%BIN%: syntax error at source line 1\x0a context is\x0a\x09 >>> FS=, <<< \x0a%BIN%: bailing out at source line 1\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"FS=,", b"{ print NF }"], b"a,b\x0a", None, None);
    assert_case("x06_csv_argv_fs_assign", 2, b"", &want_err, &out);
}

#[test]
fn x07_csv_dashv_RS() {
    // C-verified: awk '--csv' '-v' 'RS=x' '{ print NR }'   (C exit 0)
    // stdin: b'a,b\n'
    // Commit 08fa2b8: -v RS=x inserts "RS" (not "FS") into symtab, so the
    // post-loop check (main.c:203-204) does NOT fire — no warning, exactly
    // like the a964213 era.  Unchanged at 08fa2b8.
    let dir = TempDir::new("x07_csv_dashv_RS");
    let out = run_awk(dir.path(), &[b"--csv", b"-v", b"RS=x", b"{ print NR }"], b"a,b\x0a", None, None);
    assert_case("x07_csv_dashv_RS", 0, b"1\x0a", b"", &out);
}

#[test]
fn x08_dashv_fs_then_csv() {
    // C-verified: awk '-v' 'FS=,' '--csv' '{ print NF }'   (C exit 0)
    // stdin: b'a,b\n'
    // Commit 08fa2b8: FS set via -v BEFORE --csv also triggers the ONE
    // post-loop warning — main.c:203-204's `lookup("FS", symtab)` finds the
    // symbol the -v arm's setclvar inserted, regardless of option ORDER (the
    // a964213-era --csv arm only tested the -F `fs` global, so this exact
    // order was warning-free — the inconsistency this commit fixes).  The
    // single-char FS stays ignored under CSV splitting: NF is 2.  Re-captured
    // vs the 08fa2b8 C reference: stderr = the warning exactly ONCE, stdout
    // "2", exit 0.  Contrast x03 (-v x=1 --csv: no warning).
    let dir = TempDir::new("x08_dashv_fs_then_csv");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"-v", b"FS=,", b"--csv", b"{ print NF }"], b"a,b\x0a", None, None);
    assert_case("x08_dashv_fs_then_csv", 0, b"2\x0a", &want_err, &out);
}

#[test]
fn x09_utf_csv_field() {
    // C-verified: awk '--csv' '{ print NF ":" $1 ":" $2 }'   (C exit 0)
    // stdin: b'\xce\xb1,\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("x09_utf_csv_field");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NF \":\" $1 \":\" $2 }"], b"\xce\xb1,\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("x09_utf_csv_field", 0, b"2:\xce\xb1:\xce\xb2\xce\xb3\x0a", b"", &out);
}

#[test]
fn x10_utf_csv_quoted() {
    // C-verified: awk '--csv' '{ print NF ":" $1 }'   (C exit 0)
    // stdin: b'"\xce\xb1,\xce\xb2",x\n'
    let dir = TempDir::new("x10_utf_csv_quoted");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NF \":\" $1 }"], b"\"\xce\xb1,\xce\xb2\",x\x0a", None, None);
    assert_case("x10_utf_csv_quoted", 0, b"2:\xce\xb1,\xce\xb2\x0a", b"", &out);
}

#[test]
fn x11_utf_csv_quoted_emoji() {
    // C-verified: awk '--csv' '{ print NF; for(i=1;i<=NF;i++) printf "[%s]", $i; print "" }'   (C exit 0)
    // stdin: b'"\xf0\x9f\x98\x80,x",y\n'
    let dir = TempDir::new("x11_utf_csv_quoted_emoji");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NF; for(i=1;i<=NF;i++) printf \"[%s]\", $i; print \"\" }"], b"\"\xf0\x9f\x98\x80,x\",y\x0a", None, None);
    assert_case("x11_utf_csv_quoted_emoji", 0, b"2\x0a[\xf0\x9f\x98\x80,x][y]\x0a", b"", &out);
}

#[test]
fn x12_utf_csv_lengths() {
    // C-verified: awk '--csv' '{ print length($1), length($0) }'   (C exit 0)
    // stdin: b'\xce\xb1,\xce\xb2\xce\xb3\n'
    let dir = TempDir::new("x12_utf_csv_lengths");
    let out = run_awk_u8(dir.path(), &[b"--csv", b"{ print length($1), length($0) }"], b"\xce\xb1,\xce\xb2\xce\xb3\x0a", None, None);
    assert_case("x12_utf_csv_lengths", 0, b"1 4\x0a", b"", &out);
}

#[test]
fn x13_utf_fsempty_csv_ignored() {
    // C-verified: awk '--csv' '-v' 'FS=' '{ print NF }'   (C exit 0)
    // stdin: b'\xce\xb1,\xce\xb2\n'
    // Commit 08fa2b8: even an EMPTY -v FS= inserts "FS" into symtab (the -v
    // arm's setclvar runs unconditionally for an isclvar name), so the ONE
    // post-loop warning (main.c:203-204, lookup("FS", symtab)) fires; the
    // CSV splitting of the record is untouched (NF=2 on the utf-8 record).
    // Re-captured vs the 08fa2b8 C reference.
    let dir = TempDir::new("x13_utf_fsempty_csv_ignored");
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-v", b"FS=", b"{ print NF }"], b"\xce\xb1,\xce\xb2\x0a", None, None);
    assert_case("x13_utf_fsempty_csv_ignored", 0, b"2\x0a", &want_err, &out);
}

#[test]
fn x27_csv_getline_record_after() {
    // C-verified: awk '--csv' '{ print NR ":" NF ":" $1 }'   (C exit 0)
    // stdin: b'"a\nb",c\nd,e\n'
    let dir = TempDir::new("x27_csv_getline_record_after");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \":\" NF \":\" $1 }"], b"\"a\x0ab\",c\x0ad,e\x0a", None, None);
    assert_case("x27_csv_getline_record_after", 0, b"1:2:a\x0ab\x0a2:2:d\x0a", b"", &out);
}

#[test]
fn x28_csv_nf_after_empty_then_data() {
    // C-verified: awk '--csv' '{ print NR ":" NF ":" "[" $0 "]" }'   (C exit 0)
    // stdin: b'\na,b\n'
    let dir = TempDir::new("x28_csv_nf_after_empty_then_data");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \":\" NF \":\" \"[\" $0 \"]\" }"], b"\x0aa,b\x0a", None, None);
    assert_case("x28_csv_nf_after_empty_then_data", 0, b"1:0:[]\x0a2:2:[a,b]\x0a", b"", &out);
}

#[test]
fn x29_dollar0_reassign_fields() {
    // C-verified: awk '--csv' '{ $0 = "x,y"; print NF, $1, $2 }'   (C exit 0)
    // stdin: b'p,q\n'
    let dir = TempDir::new("x29_dollar0_reassign_fields");
    let out = run_awk(dir.path(), &[b"--csv", b"{ $0 = \"x,y\"; print NF, $1, $2 }"], b"p,q\x0a", None, None);
    assert_case("x29_dollar0_reassign_fields", 0, b"2 x y\x0a", b"", &out);
}

#[test]
fn x30_dollar0_reassign_csv_nq() {
    // C-verified: awk '--csv' '{ $0 = "\\"a,b\\",c"; print NF, $1, $2 }'   (C exit 0)
    // stdin: b'\n'
    let dir = TempDir::new("x30_dollar0_reassign_csv_nq");
    let out = run_awk(dir.path(), &[b"--csv", b"{ $0 = \"\\\"a,b\\\",c\"; print NF, $1, $2 }"], b"\x0a", None, None);
    assert_case("x30_dollar0_reassign_csv_nq", 0, b"2 a,b c\x0a", b"", &out);
}

#[test]
fn x32_split_csv_implicit_quoted_embedded_nl() {
    // C-verified: awk '--csv' '{ n=split($0,a); printf "n=%d", n; for(i=1;i<=n;i++) printf "[%s]", a[i]; print "" }'   (C exit 0)
    // stdin: b'"x\ny",2\n'
    let dir = TempDir::new("x32_split_csv_implicit_quoted_embedded_nl");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); printf \"n=%d\", n; for(i=1;i<=n;i++) printf \"[%s]\", a[i]; print \"\" }"], b"\"x\x0ay\",2\x0a", None, None);
    assert_case("x32_split_csv_implicit_quoted_embedded_nl", 0, b"n=2[x\x0ay][2]\x0a", b"", &out);
}

#[test]
fn y17_csv_warn_in_f_prog() {
    // C-verified: awk '--csv' '-f' 'p.awk'   (C exit 0)
    // stdin: b'a,b\n'
    // file p.awk: b'BEGIN { FS = "," }\n{ print $1 }\n'
    let dir = TempDir::new("y17_csv_warn_in_f_prog");
    write_files(dir.path(), &[
        ("p.awk", b"BEGIN { FS = \",\" }\x0a{ print $1 }\x0a"),
    ]);
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-f", b"p.awk"], b"a,b\x0a", None, None);
    assert_case("y17_csv_warn_in_f_prog", 0, b"a\x0a", &want_err, &out);
}

#[test]
fn y18_csv_warn_f_prog_line2() {
    // C-verified: awk '--csv' '-f' 'p.awk'   (C exit 0)
    // stdin: b''
    // file p.awk: b'BEGIN {\n FS = ","\n}\n'
    let dir = TempDir::new("y18_csv_warn_f_prog_line2");
    write_files(dir.path(), &[
        ("p.awk", b"BEGIN {\x0a FS = \",\"\x0a}\x0a"),
    ]);
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a source line number 2\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-f", b"p.awk"], b"", None, None);
    assert_case("y18_csv_warn_f_prog_line2", 0, b"", &want_err, &out);
}

#[test]
fn y19_csv_warn_f_prog_action() {
    // C-verified: awk '--csv' '-f' 'p.awk'   (C exit 0)
    // stdin: b'a,b\nc,d\n'
    // file p.awk: b'{ print $1\n  FS = ","\n}\n'
    // "source line number 2" is C@a212ffa4 (lex.c fix removing unput's
    // '\n' lineno-- and yylex's compensating hack): the pre-fix C left
    // lineno at 0 when the parse ended, so the runtime warning printed
    // "source line number 0"; the fixed lexer counts every newline.
    let dir = TempDir::new("y19_csv_warn_f_prog_action");
    write_files(dir.path(), &[
        ("p.awk", b"{ print $1\x0a  FS = \",\"\x0a}\x0a"),
    ]);
    let want_err = subst_bin(b"%BIN%: danger: don't set FS when --csv is in effect\x0a input record number 1, file \x0a source line number 2\x0a%BIN%: danger: don't set FS when --csv is in effect\x0a input record number 2, file \x0a source line number 2\x0a");
    let out = run_awk(dir.path(), &[b"--csv", b"-f", b"p.awk"], b"a,b\x0ac,d\x0a", None, None);
    assert_case("y19_csv_warn_f_prog_action", 0, b"a\x0ac\x0a", &want_err, &out);
}

#[test]
fn y31_csv_trailing_quote_open_nl() {
    // C-verified: awk '--csv' '{ print NR ":" NF }'   (C exit 0)
    // stdin: b'a,"x\ny\n'
    let dir = TempDir::new("y31_csv_trailing_quote_open_nl");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \":\" NF }"], b"a,\"x\x0ay\x0a", None, None);
    assert_case("y31_csv_trailing_quote_open_nl", 0, b"1:2\x0a", b"", &out);
}

#[test]
fn y32_csv_two_records_second_quoted() {
    // C-verified: awk '--csv' '{ print NR ":" NF ":" $1 }'   (C exit 0)
    // stdin: b'p,q\n"r,s",t\n'
    let dir = TempDir::new("y32_csv_two_records_second_quoted");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \":\" NF \":\" $1 }"], b"p,q\x0a\"r,s\",t\x0a", None, None);
    assert_case("y32_csv_two_records_second_quoted", 0, b"1:2:p\x0a2:2:r,s\x0a", b"", &out);
}

#[test]
fn y33_csv_record_with_utf8_quote_after() {
    // C-verified: awk '--csv' '{ print NF }'   (C exit 0)
    // stdin: b'\xce\xb1"\xce\xb2\n'
    let dir = TempDir::new("y33_csv_record_with_utf8_quote_after");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NF }"], b"\xce\xb1\"\xce\xb2\x0a", None, None);
    assert_case("y33_csv_record_with_utf8_quote_after", 0, b"1\x0a", b"", &out);
}

#[test]
fn y34_utf8_in_single_quote_field() {
    // C-verified: awk '--csv' '{ print NF }'   (C exit 0)
    // stdin: b"'a,b'\n"
    let dir = TempDir::new("y34_utf8_in_single_quote_field");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NF }"], b"'a,b'\x0a", None, None);
    assert_case("y34_utf8_in_single_quote_field", 0, b"2\x0a", b"", &out);
}

#[test]
fn z23_csv_quote_newline_then_blank() {
    // C-verified: awk '--csv' '{ print NR ":[" $0 "]" }'   (C exit 0)
    // stdin: b'"x\n\n",y\n'
    let dir = TempDir::new("z23_csv_quote_newline_then_blank");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR \":[\" $0 \"]\" }"], b"\"x\x0a\x0a\",y\x0a", None, None);
    assert_case("z23_csv_quote_newline_then_blank", 0, b"1:[\"x\x0a\x0a\",y]\x0a", b"", &out);
}

#[test]
fn z24_csv_dbl_quote_plus_comma() {
    // C-verified: awk '--csv' '{ print NF }'   (C exit 0)
    // stdin: b'""""",x\n'
    let dir = TempDir::new("z24_csv_dbl_quote_plus_comma");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NF }"], b"\"\"\"\"\",x\x0a", None, None);
    assert_case("z24_csv_dbl_quote_plus_comma", 0, b"1\x0a", b"", &out);
}

#[test]
fn z25_csv_field_just_commas_quotes() {
    // C-verified: awk '--csv' '{ n=split($0,a); print n }'   (C exit 0)
    // stdin: b'",,"\n'
    let dir = TempDir::new("z25_csv_field_just_commas_quotes");
    let out = run_awk(dir.path(), &[b"--csv", b"{ n=split($0,a); print n }"], b"\",,\"\x0a", None, None);
    assert_case("z25_csv_field_just_commas_quotes", 0, b"1\x0a", b"", &out);
}

#[test]
fn y30_csv_quote_after_space_field() {
    // C-verified: awk '--csv' '{ print NF }'   (C exit 0)
    // stdin: b' "x" ,y\n'
    let dir = TempDir::new("y30_csv_quote_after_space_field");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NF }"], b" \"x\" ,y\x0a", None, None);
    assert_case("y30_csv_quote_after_space_field", 0, b"2\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// Long-record cases.  Provenance history: these were written as RUST-DEFINED
// at the csv-merge unit (0a497bc5), where the C reference really did have a
// use-after-free on --csv records longer than the 8192-byte initial record
// buffer: pre-fix readrec() called readcsvrec with its OUTER pbuf/pbufsize,
// so readcsvrec's adjbuf realloc landed in the caller's variables while
// readrec()'s tail `*pbuf = buf` (lib.c:284) republished readrec's STALE
// entry pointer — the freed original allocation (observable: length($0)==1
// with a garbage tail; `getline x < file` aborting with a double free).
// Commit 3c2e168a FIXES that in C (readcsvrec now takes &buf/&bufsize, the
// growth propagates through readrec's locals).  RE-CAPTURED AT 3c2e168a from
// the C reference built at this commit (/tmp/chorus/awkbuild-3c2e168/a.out,
// awk version 20240623, LC_ALL=C): every expectation below now holds on the
// fixed C byte-for-byte (n=8191/8192/9000/100000 'x' + '\n' each print
// "1 n 1"; the 20000-byte quoted field prints "1 2 20000 z"; all exit 0 with
// empty stderr).  All five cases are \n-TERMINATED records, so readrec's CSV
// isrec test (lib.c:235) returns 1 on c == '\n' regardless of any realloc
// move-vs-in-place lottery — deterministic goldens.  The Rust mirror keeps
// owned Vec buffers and delivers the full record on both sides of the fix;
// pre-3c2e168a C these tests would FAIL, which is exactly the crash the
// commit fixes.

#[test]
fn csv_long_record_8191() {
    // C-verified at 3c2e168a (awkbuild-3c2e168/a.out): 8191 'x' + '\n' under
    // --csv prints "1 8191 1" — the largest record that fits the 8192-byte
    // initial buffer WITHOUT any adjbuf growth (no realloc is ever attempted
    // for it in readcsvrec: the append loop's rr-buf+1 test stays <= 8192
    // and the final NUL-room adjbuf "readcsvrec 4" needs 8192 <= 8192).
    let dir = TempDir::new("csvlong8191");
    let mut data = vec![b'x'; 8191];
    data.push(b'\n');
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR, length($0), ($0 ~ /x+$/) }"], &data, None, None);
    assert_case("csv_long_8191", 0, b"1 8191 1\x0a", b"", &out);
}

#[test]
fn csv_long_record_8192() {
    // C-verified at 3c2e168a (awkbuild-3c2e168/a.out): 8192 'x' + '\n' under
    // --csv prints "1 8192 1".  The record body exactly fills the 8192-byte
    // buffer, so the final NUL-room adjbuf "readcsvrec 4" (lib.c:327, needs
    // rr+1 = 8193 > 8192) grows it to 16384 — the buffer REALLOCATION this
    // commit's fix propagates through readrec's locals (pre-fix: stale
    // *pbuf = freed 8192-byte block).
    let dir = TempDir::new("csvlong8192");
    let mut data = vec![b'x'; 8192];
    data.push(b'\n');
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR, length($0), ($0 ~ /x+$/) }"], &data, None, None);
    assert_case("csv_long_8192", 0, b"1 8192 1\x0a", b"", &out);
}

#[test]
fn csv_long_record_9000() {
    // C-verified at 3c2e168a (awkbuild-3c2e168/a.out): 9000 'x' + '\n' under
    // --csv prints "1 9000 1".  The record grows the buffer in readcsvrec's
    // APPEND loop (byte 8193 needs rr-buf+1 = 8193 > 8192, adjbuf
    // "readcsvrec 1") — the >8k "longer than 8k csv records" crash-fix
    // subject at its most direct.
    let dir = TempDir::new("csvlong9000");
    let mut data = vec![b'x'; 9000];
    data.push(b'\n');
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR, length($0), ($0 ~ /x+$/) }"], &data, None, None);
    assert_case("csv_long_9000", 0, b"1 9000 1\x0a", b"", &out);
}

#[test]
fn csv_long_record_100000() {
    // C-verified at 3c2e168a (awkbuild-3c2e168/a.out): 100000 'x' + '\n'
    // under --csv prints "1 100000 1" — several successive adjbuf growths
    // from the 8192-byte entry buffer (recsize quantum), the multi-growth
    // case the pre-fix stale-pointer republish corrupted worst.
    let dir = TempDir::new("csvlong100000");
    let mut data = vec![b'x'; 100000];
    data.push(b'\n');
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR, length($0), ($0 ~ /x+$/) }"], &data, None, None);
    assert_case("csv_long_100000", 0, b"1 100000 1\x0a", b"", &out);
}

#[test]
fn csv_long_quoted_field() {
    // C-verified at 3c2e168a (awkbuild-3c2e168/a.out): a QUOTED field of
    // 20000 'q's (record "\"qqq...q\",z\n", 20003 bytes) under --csv prints
    // "1 2 20000 z" — the record's growth happens while readcsvrec's
    // in_quote state is live (the \n never terminates inside "..."), and the
    // subsequent CSV field split of the grown $0 delivers the full field.
    let dir = TempDir::new("csvlongq");
    let mut data = vec![b'"' ];
    data.extend(std::iter::repeat(b'q').take(20000));
    data.extend_from_slice(b"\",z\n");
    let out = run_awk(dir.path(), &[b"--csv", b"{ print NR, NF, length($1), $2 }"], &data, None, None);
    assert_case("csv_long_quoted_field", 0, b"1 2 20000 z\x0a", b"", &out);
}
