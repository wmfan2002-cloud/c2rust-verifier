// Durable integration tests for the `awk` binary (crate `awk`).
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit a7c1fbd7799d,
// "adjusted version date and help string.", main.c:25 -> "version 20231001"
// AND main.c:122 usage text `-F fs` -> `-F fs | --csv`; scratch
// build /tmp/chorus/awkbuild-a7c1fbd/a.out, `make` of a copied view,
// verified `--version` -> "awk version 20231001", exit 0) on the identical
// input, and re-verified byte-for-byte against that reference at a7c1fbd7799d.
// The C behavior deltas from the earlier reference commit c8b4698d57d7
// ("adjusted version date.", main.c:25 -> "version 20230913", at which these
// cases were previously captured) are BOTH strings this commit touches in
// main.c: (1) main.c:25's `version` initializer is now "version 20231001" —
// the `version` global is consumed only by the -version/--version and -d
// print paths (main.c:146-147,190: printf("awk %s\n", version)); and
// (2) main.c:122's usage text now reads `usage: %s [-F fs | --csv] ...`
// instead of `usage: %s [-F fs] ...` — consumed by the no-arg argc==1 path
// (fprintf(stderr, "usage: %s ...\n", cmdname), exit 1).  BOTH deltas are
// pinned here: op01_version asserts the new version string on stdout
// (C stdout "awk version 20231001\n", exit 0) and op02_noargs_usage asserts
// the new usage template on stderr (C stderr "usage: %BIN% [-F fs | --csv]
// ...\n", exit 1).  The generator diffed the Rust binary against those C
// bytes: stdout, stderr, exit code and output files must match byte-for-byte.
// argv0 appears only in messages; C output was captured with the binary path
// normalized to %BIN% and the tests substitute the real path at runtime.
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
// op01_version was re-captured at THIS commit: main.c:25's `version`
// initializer is now "version 20231030" (was "version 20231001" at
// a7c1fbd7799d).  C-verified: `awk --version` at /tmp/chorus/awkbuild-cf7cbbb
// prints "awk version 20231030\n", exit 0 — byte-identical to the Rust
// binary.  Locale-independent (LC_ALL=C retained for this case).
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
fn op01_version() {
    // C-verified command: awk --version   (C exit 0)
    // awk --version: stdout 'awk version 20260426\n', exit 0 (per main.c:25
    // at commit 5739fd79bcfc, "updated.", which sets the version string to
    // "version 20260426" (bump chain: 20240504 at f8be48fc via the "adjust
    // version date: 20240504" commit -> 20240527 at 5dab287 -> 20240623 at
    // 0fb991a -> 20240728 at da6229b -> 20250104 at e5451b8a -> 20250107 at
    // 91f35d25 -> 20250116 at 0eeec23 -> 20250804 at d7f37646 (parent
    // 04b13ebe) -> 20251225 at 61a7c75e (parent 2648395d) -> 20260426 at
    // THIS commit 5739fd79, parent 11b1b8b); the C reference rebuilt from
    // the per-unit view at THIS commit (/tmp/chorus/awkbuild-5739fd79/a.out)
    // prints exactly "awk version 20260426\n" for BOTH `awk --version` and
    // `awk -version` — the two flag spellings C accepts at main.c:169-170 —
    // with exit 0 and empty stderr; cmp-verified byte-for-byte against the
    // Rust binary on both flags (re-captured; the expected stdout is the
    // changed literal itself).
    let dir = TempDir::new("op01_version");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"--version"], b"", None, None);
    assert_case("op01_version", 0, b"awk version 20260426\x0a", &want_err, &out);
    let out = run_awk(dir.path(), &[b"-version"], b"", None, None);
    assert_case("op01_version_altflag", 0, b"awk version 20260426\x0a", &want_err, &out);
}

#[test]
fn op09_argv_operand_preserved() {
    // C-verified command: awk 'BEGIN { print ARGV[1] } { print ARGV[1] }' name=value FILE
    // (C exit 0) where FILE holds a single newline.  Mar-2022 fix
    // (f3d9187d4e0f): setclvar restores the in-place '=' poke (*e = '=',
    // lib.c:317), so the ARGV[1] operand keeps the FULL "name=value" when the
    // assignment is fulfilled during the getrec loop — both the BEGIN read and
    // the per-record read print "name=value" (pre-fix C printed "name=value"
    // then the truncated "name").
    let dir = TempDir::new("op09_argv_operand_preserved");
    write_files(dir.path(), &[("op09file.txt", b"\x0a")]);
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[
            b"BEGIN { print ARGV[1] } { print ARGV[1] }",
            b"name=value",
            b"op09file.txt",
        ],
        b"",
        None,
        None,
    );
    assert_case("op09_argv_operand_preserved", 0, b"name=value\x0aname=value\x0a", &want_err, &out);
}

#[test]
fn op10_argv_operand_preserved_mid_stream() {
    // C-verified command: awk '{ print ARGV[2] }' f1 x=9 f2   (C exit 0),
    // f1 = "a\n", f2 = "b\n".  The "x=9" operand sits between two data files:
    // it is consumed as a variable assignment by the getrec loop only after
    // f1 is exhausted.  Its ARGV[2] entry must still read back as the full
    // "x=9" for records of f2 (pre-fix C printed "x=9\nx").
    let dir = TempDir::new("op10_argv_operand_preserved_mid_stream");
    write_files(dir.path(), &[("op10f1.txt", b"a\x0a"), ("op10f2.txt", b"b\x0a")]);
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"{ print ARGV[2] }", b"op10f1.txt", b"x=9", b"op10f2.txt"],
        b"",
        None,
        None,
    );
    assert_case("op10_argv_operand_preserved_mid_stream", 0, b"x=9\x0ax=9\x0a", &want_err, &out);
}

#[test]
fn op11_argv_operand_preserved_numeric() {
    // C-verified command: awk '{ print ARGV[1], q+1 }' q=41 FILE   (C exit 0),
    // FILE = "r1\n".  The q=41 operand both assigns the numeric variable q
    // (q+1 == 42) and must leave ARGV[1] holding the full "q=41" (pre-fix C
    // truncated the cell, but ARGV[1] is read here after the assignment is
    // fulfilled, so the fix is observable on the single record of FILE).
    let dir = TempDir::new("op11_argv_operand_preserved_numeric");
    write_files(dir.path(), &[("op11file.txt", b"r1\x0a")]);
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"{ print ARGV[1], q+1 }", b"q=41", b"op11file.txt"],
        b"",
        None,
        None,
    );
    assert_case("op11_argv_operand_preserved_numeric", 0, b"q=41 42\x0a", &want_err, &out);
}

#[test]
fn op12_argv_operand_preserved_stdin_repro() {
    // C-verified command: echo 'r' | awk 'BEGIN { print ARGV[1] } { print ARGV[1] }' name=value
    // (C exit 0) — the EXACT regression from the Mar-2022 commit message
    // (f3d9187d4e0f), with NO file operand: the name=value assignment is
    // fulfilled by initgetrec when the first stdin record is read.  The
    // ARGV[1] cell must read back as the full "name=value" both in BEGIN
    // (assignment not yet run) and on the per-record read (assignment done,
    // cell restored by setclvar's *e = '='); pre-fix C printed "name=value"
    // then the truncated "name".
    let dir = TempDir::new("op12_argv_operand_preserved_stdin_repro");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { print ARGV[1] } { print ARGV[1] }", b"name=value"],
        b"r\x0a",
        None,
        None,
    );
    assert_case("op12_argv_operand_preserved_stdin_repro", 0, b"name=value\x0aname=value\x0a", &want_err, &out);
}

#[test]
fn op13_argv_operand_preserved_escaped_value() {
    // C-verified command: awk '{ print "[" ARGV[1] "] w=[" w "]" }' 'w=\101' FILE
    // (C exit 0), FILE = "r1\n".  The value part of the operand is unescaped
    // by qstring (\101 -> 'A') into the w variable while the ARGV[1] cell
    // keeps its RAW bytes "w=\101" (setclvar restores the '=' poke and never
    // rewrites the cell's value bytes — qstring copies into a fresh buffer).
    // Pre-fix C truncated the cell to "w" (visible in ARGV[1] on the single
    // record read after the assignment is fulfilled).
    let dir = TempDir::new("op13_argv_operand_preserved_escaped_value");
    write_files(dir.path(), &[("op13file.txt", b"r1\x0a")]);
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"{ print \"[\" ARGV[1] \"] w=[\" w \"]\" }", b"w=\\101", b"op13file.txt"],
        b"",
        None,
        None,
    );
    assert_case("op13_argv_operand_preserved_escaped_value", 0, b"[w=\\101] w=[A]\x0a", &want_err, &out);
}

#[test]
fn op02_noargs_usage() {
    // C-verified command: awk    (C exit 1)
    // no arguments: usage line on stderr with argv0, exit 1; text per
    // main.c:122 at commit a7c1fbd7799d ("adjusted version date and help
    // string."), which added the `| --csv` alternative to the -F fs clause
    let dir = TempDir::new("op02_noargs_usage");
    let want_err = subst_bin(b"usage: %BIN% [-F fs | --csv] [-v var=value] [-f progfile | 'prog'] [file ...]\x0a");
    let out = run_awk(dir.path(), &[], b"", None, None);
    assert_case("op02_noargs_usage", 1, b"", &want_err, &out);
}

#[test]
fn op03_dash_v() {
    // C-verified command: awk -v x=42 BEGIN{ print x, x+1 }   (C exit 0)
    // -v var=value assignment before the program runs
    let dir = TempDir::new("op03_dash_v");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"-v", b"x=42", b"BEGIN{ print x, x+1 }"], b"", None, None);
    assert_case("op03_dash_v", 0, b"42 43\x0a", &want_err, &out);
}

#[test]
fn op04_dash_f_comma() {
    // C-verified command: awk -F, {print $2}  (stdin: 6 bytes)   (C exit 0)
    // -F, sets FS to a literal comma
    let dir = TempDir::new("op04_dash_f_comma");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"-F,", b"{print $2}"], b"a,b,c\x0a", None, None);
    assert_case("op04_dash_f_comma", 0, b"b\x0a", &want_err, &out);
}

#[test]
fn op05_dash_f_tab() {
    // C-verified command: awk -Ft {print $2}  (stdin: 8 bytes)   (C exit 0)
    // -Ft is one-true-awk's special 'tab' field separator (C main.c quirk)
    let dir = TempDir::new("op05_dash_f_tab");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"-Ft", b"{print $2}"], b"a\x09b\x0ac\x09d\x0a", None, None);
    assert_case("op05_dash_f_tab", 0, b"b\x0ad\x0a", &want_err, &out);
}

#[test]
fn op06_progfile_missing() {
    // C-verified command: awk -f no-such.awk   (C exit 2)
    // -f of a missing program file: FATAL 'can't open file no-such.awk', exit 2
    let dir = TempDir::new("op06_progfile_missing");
    let want_err = subst_bin(b"%BIN%: can't open file no-such.awk\x0a source line number 1 source file no-such.awk\x0a");
    let out = run_awk(dir.path(), &[b"-f", b"no-such.awk"], b"", None, None);
    assert_case("op06_progfile_missing", 2, b"", &want_err, &out);
}

#[test]
fn op07_datafile_missing() {
    // C-verified command: awk { print "F:" FILENAME ":" $0 } END{ print "done" } f1.txt no-such-file.txt   (C exit 2)
    // missing data file mid-ARGV: earlier files processed; FATAL 'can't open file' with ' input record number 1, file no-such-file.txt', exit 2
    let dir = TempDir::new("op07_datafile_missing");
    write_files(dir.path(), &[("f1.txt", b"x\x0a")]);
    let want_err = subst_bin(b"%BIN%: can't open file no-such-file.txt\x0a input record number 1, file no-such-file.txt\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"{ print \x22F:\x22 FILENAME \x22:\x22 $0 } END{ print \x22done\x22 }", b"f1.txt", b"no-such-file.txt"], b"", None, None);
    assert_case("op07_datafile_missing", 2, b"F:f1.txt:x\x0a", &want_err, &out);
}

#[test]
fn op08_bad_dash_v() {
    // C-verified command: awk -v x=a b BEGIN{print 1}   (C exit 0)
    // malformed -v value is silently ignored; program runs normally
    let dir = TempDir::new("op08_bad_dash_v");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"-v", b"x=a b", b"BEGIN{print 1}"], b"", None, None);
    assert_case("op08_bad_dash_v", 0, b"1\x0a", &want_err, &out);
}

#[test]
fn op14_dash_v_escaped_value() {
    // C-verified command: awk -v 'w=a\tb\101\xq' 'BEGIN { print "[" w "]"; print w+0 }'
    // (C exit 0) against the post-Aug-2022 C reference (commit 13cb1f4, which
    // added free(p) of the qstring result in setclvar).  The -v route is the
    // sole caller of C setclvar (lib.c:298-318): the value bytes are unescaped
    // by qstring (\t -> TAB, octal \101 -> 'A', unknown \x drops the
    // backslash -> 'x') into a transient buffer that C frees at lib.c:316 and
    // the Rust port releases by dropping the owned `val` BStr in
    // setclvar_symtab (src/lib.rs:624).  The cell must hold its OWN copy: the
    // unescaped bytes must still read back intact from the w variable after
    // the assignment completes, and "a<TAB>bAxq" is not a full number, so the
    // is_number check must NOT set NUM (w+0 prints 0).
    let dir = TempDir::new("op14_dash_v_escaped_value");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[
            b"-v",
            b"w=a\\tb\\101\\xq",
            b"BEGIN { print \"[\" w \"]\"; print w+0 }",
        ],
        b"",
        None,
        None,
    );
    assert_case("op14_dash_v_escaped_value", 0, b"[a\x09bAxq]\x0a0\x0a", &want_err, &out);
}