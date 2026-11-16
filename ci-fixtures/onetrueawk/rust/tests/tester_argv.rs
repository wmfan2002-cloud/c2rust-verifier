// Durable integration tests for the ARGV-table delete scenarios of
// one-true-awk commit 829f525 ("merge todd's ARGV use-after-free fixes into
// staging", upstream 1ced796 "Store the Cell containing ARGV instead of the
// ARGV table itself", issue #229; awk version 20240503).
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit 829f5258e666, lib.c
// getargv + tran.c arginit/arginit/envinit + testdir/T.argv; the worktree
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view copied to
// /tmp/chorus/awkbuild-829f525 and `make`d there 2026-09-05, "awk version
// 20240503") on the identical input, with LC_ALL=C.  stdout, stderr and exit
// code must match byte-for-byte; none of these cases emits a FATAL, so no
// %BIN% normalization is needed (the convention is kept for parity with the
// sibling files).
//
// What the commit changed: lib.c getargv() and tran.c arginit() used to keep
// a GLOBAL `Array *ARGVtab` handle on the ARGV table; `delete ARGV` in an awk
// program FREES that table (run.c awkdelete: freesymtab + a fresh
// makesymtab) and installs the replacement inside the ARGV cell, leaving
// ARGVtab dangling.  The post-fix code drops the ARGVtab/ENVtab globals and
// reads the table through the live cell (`ap = (Array *)ARGVcell->sval`,
// lib.c:343, with `ARGVcell = cp` set in arginit, tran.c:129), so the
// input-file walk re-resolves the table on every getargv() call.  The
// mirror's `pub fn getargv(n: i32) -> Option<BStr>` (src/lib.rs) follows the
// same live cell via the g::argvcell() global (src/g.rs ARGVCELL_TLS, written
// by src/tran.rs arginit/awkdelete paths).
//
// PROVENANCE CONTEXT (parent-commit crash): the PARENT-commit C build
// (/tmp/chorus/awkbuild-d11704b3/a.out, d11704b3c3ce, the same awk version
// 20240503 string) SEGFAULTS (exit 139) on the canonical scenario below —
// `awk 'BEGIN { delete ARGV; ... ARGC=2 } { print "bad" }' foo bar baz` and
// on any post-delete getargv call that walks the freed table (verified
// 2026-09-05: parent prints nothing and dies with SIGSEGV on both the
// whole-table delete in BEGIN and a mid-walk rebuild that reopens a file
// from the new table).  All goldens here were captured from the 829f525
// build ONLY; a golden that the parent crashes on is exactly the regression
// this commit fixes.
//
// One deliberate exclusion: a whole-table `delete ARGV` executed MID-WALK
// (in a per-record rule, after the current file was opened) leaves the C
// FILENAME cell's sval ALIASING the freed ARGV entry string (getrec's open
// branch does `*FILENAME = file` with `file` pointing into the ARGV cell, no
// copy) — the fixed C then prints freed-heap garbage for FILENAME on the
// next record (observed: a stable-but-meaningless 0x02 byte on this box;
// read-after-free, not addressed by 829f525).  The Rust mirror keeps an
// owned copy of FILENAME and prints the well-defined "f1"; that C-side UB
// divergence is out of scope for this unit and is NOT pinned here.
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
            "chorus-awk-argv-{}-{}-{}",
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
    match child.stdin.as_mut().unwrap().write_all(stdin) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::BrokenPipe => {
            // The awk child closed its stdin / exited before this write
            // finished — legitimate when the scenario's contract is that
            // stdin is never consumed (e.g. argv_del02: ARGC points the
            // walk at /dev/null, so the record loop ends before any stdin
            // read).  Once the child has closed its read end the remaining
            // bytes are moot; wait_with_output() below collects the exit.
        }
        Err(e) => panic!("write_all(stdin) failed: {e}"),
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

/// Operand set of the new testdir/T.argv "delete ARGV" block: three real
/// empty files named foo bar baz (created by the test, as the C script's
/// harness would; the awk program never opens them — ARGC is overwritten to
/// 2 in BEGIN before the input walk).
const DELETE_ARGV_PROG: &[u8] = b"BEGIN { delete ARGV; ARGV[0]=\"awk\"; ARGV[1]=\"/dev/null\"; ARGC=2 } { print \"bad\" }";

#[test]
fn argv_del01_delete_argv_skips_operands_empty_stdin() {
    // The NEW testdir/T.argv block (added by this commit, T.argv:152-163):
    // deleting the whole ARGV table used to trigger a use-after-free crash
    // when awk iterates over it to read files.  After the delete the table
    // is rebuilt as ARGV[0]="awk" ARGV[1]="/dev/null" ARGC=2, so the input
    // walk opens /dev/null (EOF) and the { print "bad" } rule must NEVER
    // fire.  C@829f525: empty stdout, empty stderr, exit 0.  The PARENT C
    // build (d11704b3) SEGFAULTS on this exact input (exit 139) — this is
    // the regression the commit fixes.  C golden: /tmp/chorus/argvscen a1.
    let dir = TempDir::new("del01");
    write_files(dir.path(), &[("foo", b""), ("bar", b""), ("baz", b"")]);
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[DELETE_ARGV_PROG, b"foo", b"bar", b"baz"],
        b"",
    );
    assert_case(
        "argv_del01_delete_argv_skips_operands_empty_stdin",
        0,
        b"",
        &want_err,
        &out,
    );
}

#[test]
fn argv_del02_delete_argv_stdin_never_read() {
    // Same program with NON-empty stdin: with ARGC=2 the record loop reads
    // only ARGV[1]=/dev/null (EOF immediately) and must never fall back to
    // stdin, so the "noise" bytes must not produce a record and nothing may
    // be printed.  C@829f525: empty stdout, empty stderr, exit 0.  C golden:
    // /tmp/chorus/argvscen a2.
    let dir = TempDir::new("del02");
    write_files(dir.path(), &[("foo", b""), ("bar", b""), ("baz", b"")]);
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[DELETE_ARGV_PROG, b"foo", b"bar", b"baz"],
        b"noise\n",
    );
    assert_case("argv_del02_delete_argv_stdin_never_read", 0, b"", &want_err, &out);
}

#[test]
fn argv_del03_delete_argv_rebuild_real_file_filname() {
    // Whole-table delete, then the rebuilt table points the walk at a REAL
    // data file (f2): FILENAME (set by initgetrec's setsval when the first
    // real file name is found) must read through the NEW table and print
    // "f2".  C@829f525: "f2:two\n", exit 0.  C golden: /tmp/chorus/argvscen
    // a3.
    let dir = TempDir::new("del03");
    write_files(
        dir.path(),
        &[
            ("foo", b""),
            ("bar", b""),
            ("baz", b""),
            ("f2", b"two\n"),
        ],
    );
    let want_err = subst_bin(b"");
    let prog = b"BEGIN { delete ARGV; ARGV[0]=\"awk\"; ARGV[1]=\"f2\"; ARGC=2 } { print FILENAME \":\" $0 }";
    let out = run_awk(dir.path(), &[prog, b"foo", b"bar", b"baz"], b"");
    assert_case(
        "argv_del03_delete_argv_rebuild_real_file_filname",
        0,
        b"f2:two\n",
        &want_err,
        &out,
    );
}

#[test]
fn argv_del04_delete_argv_rebuild_dash_stdin_filname() {
    // Whole-table delete, rebuilt ARGV[1]="-" (stdin operand): the walk
    // falls to stdin and FILENAME is the literal "-" while records flow.
    // C@829f525: "-:x1\n", exit 0.  C golden: /tmp/chorus/argvscen a4.
    let dir = TempDir::new("del04");
    write_files(dir.path(), &[("foo", b""), ("bar", b""), ("baz", b"")]);
    let want_err = subst_bin(b"");
    let prog = b"BEGIN { delete ARGV; ARGV[0]=\"awk\"; ARGV[1]=\"-\"; ARGC=2 } { print FILENAME \":\" $0 }";
    let out = run_awk(dir.path(), &[prog, b"foo", b"bar", b"baz"], b"x1\n");
    assert_case(
        "argv_del04_delete_argv_rebuild_dash_stdin_filname",
        0,
        b"-:x1\n",
        &want_err,
        &out,
    );
}

#[test]
fn argv_del05_delete_argv_rebuild_two_file_walk() {
    // Whole-table delete with a two-file rebuild (no gaps, ARGC=3): the
    // walk must read ARGV[1]=f1 then ARGV[2]=f3 from the NEW table — the
    // old table (which held foo/bar/baz) was freed, and following the freed
    // handle is precisely the crash this commit fixes.  C@829f525:
    // "one\nthree\n", exit 0.  C golden: /tmp/chorus/argvscen e0.
    let dir = TempDir::new("del05");
    write_files(
        dir.path(),
        &[
            ("foo", b""),
            ("bar", b""),
            ("baz", b""),
            ("f1", b"one\n"),
            ("f3", b"three\n"),
        ],
    );
    let want_err = subst_bin(b"");
    let prog = b"BEGIN { delete ARGV; ARGV[0]=\"awk\"; ARGV[1]=\"f1\"; ARGV[2]=\"f3\"; ARGC=3 } { print }";
    let out = run_awk(dir.path(), &[prog, b"foo", b"bar", b"baz"], b"");
    assert_case(
        "argv_del05_delete_argv_rebuild_two_file_walk",
        0,
        b"one\nthree\n",
        &want_err,
        &out,
    );
}

#[test]
fn argv_del06_delete_argv2_file_walk_skips_one() {
    // Single-element delete (pre-existing T.argv "zap"/"delete ARGV[2]"
    // family): deleting ONE operand must not disturb the walk over the
    // others — the record loop reads f1, skips the deleted ARGV[2] (f2) and
    // continues with f3.  C@829f525: "one\nthree\n", exit 0.  C golden:
    // /tmp/chorus/argvscen b1.
    let dir = TempDir::new("del06");
    write_files(
        dir.path(),
        &[("f1", b"one\n"), ("f2", b"two\n"), ("f3", b"three\n")],
    );
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN { delete ARGV[2] } { print }", b"f1", b"f2", b"f3"], b"");
    assert_case(
        "argv_del06_delete_argv2_file_walk_skips_one",
        0,
        b"one\nthree\n",
        &want_err,
        &out,
    );
}

#[test]
fn argv_del07_delete_argv2_argv_print_loop() {
    // Single-element delete in the "echo" style of the first half of
    // testdir/T.argv (numeric loop i over ARGC printing ARGV[i]): after
    // deleting ARGV[2] the loop reads the missing entry as the empty string,
    // so the line prints "f1" + space + "" + space + "f3" (T.argv echoes the
    // operands with single spaces between).  C@829f525: "f1  f3\n", exit 0.
    // C golden: /tmp/chorus/argvscen b2.
    let dir = TempDir::new("del07");
    write_files(
        dir.path(),
        &[("f1", b"one\n"), ("f2", b"two\n"), ("f3", b"three\n")],
    );
    let want_err = subst_bin(b"");
    let prog = b"BEGIN { delete ARGV[2]; for (i = 1; i < ARGC; i++) { printf \"%s\", ARGV[i]; if (i < ARGC-1) printf \" \" } printf \"\\n\" }";
    let out = run_awk(dir.path(), &[prog, b"f1", b"f2", b"f3"], b"");
    assert_case(
        "argv_del07_delete_argv2_argv_print_loop",
        0,
        b"f1  f3\n",
        &want_err,
        &out,
    );
}

#[test]
fn argv_del08_delete_argv2_historical_end_forin() {
    // The pre-existing T.argv "delete ARGV[2]" scenario (T.argv:138-150,
    // arnold's original variant): ARGV[1]=/dev/null ARGV[2]=glotch
    // ARGV[3]=/dev/null ARGC=4, delete ARGV[2] — the input walk must skip
    // the deleted entry ("file open must skip deleted argv") and the END
    // `for (i in ARGV)` prints the surviving table in awk's deterministic
    // hash order (3, 0, 1 here — the same order the historical foo1 golden
    // shows).  ARGV[0] is set to "awk" in BEGIN so the golden is argv0-free.
    // C@829f525: "ARGV[3] is /dev/null\nARGV[0] is awk\nARGV[1] is
    // /dev/null\n", exit 0.  C golden: /tmp/chorus/argvscen b3.
    let dir = TempDir::new("del08");
    let want_err = subst_bin(b"");
    let prog = b"BEGIN { ARGV[0]=\"awk\"; ARGV[1]=\"/dev/null\"; ARGV[2]=\"glotch\"; ARGV[3]=\"/dev/null\"; ARGC=4; delete ARGV[2] } { print \"bad\" } END { for (i in ARGV) printf(\"ARGV[%d] is %s\\n\", i, ARGV[i]) }";
    let out = run_awk(dir.path(), &[prog], b"");
    assert_case(
        "argv_del08_delete_argv2_historical_end_forin",
        0,
        b"ARGV[3] is /dev/null\nARGV[0] is awk\nARGV[1] is /dev/null\n",
        &want_err,
        &out,
    );
}

#[test]
fn argv_del09_delete_argv1_falls_back_to_stdin() {
    // Delete ARGV[1] (the only data-file operand): initgetrec finds no real
    // file (the deleted entry is skipped) and awk falls back to reading
    // stdin; the per-record rule sees the stdin records.  C@829f525:
    // "got:s1\ngot:s2\n", exit 0.  C golden: /tmp/chorus/argvscen c1.
    let dir = TempDir::new("del09");
    write_files(dir.path(), &[("dfile", b"data1\n")]);
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { delete ARGV[1] } { print \"got:\" $0 }", b"dfile"],
        b"s1\ns2\n",
    );
    assert_case(
        "argv_del09_delete_argv1_falls_back_to_stdin",
        0,
        b"got:s1\ngot:s2\n",
        &want_err,
        &out,
    );
}

#[test]
fn argv_del10_delete_argv1_empty_stdin_no_records() {
    // Delete ARGV[1] with EMPTY stdin: awk falls back to stdin, immediately
    // hits EOF, and no record rule fires — clean exit 0 with no output
    // (no spurious record, no crash on the deleted operand).
    // C@829f525: empty stdout, empty stderr, exit 0.  C golden:
    // /tmp/chorus/argvscen c2.
    let dir = TempDir::new("del10");
    write_files(dir.path(), &[("dfile", b"data1\n")]);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN { delete ARGV[1] } { print \"bad\" }", b"dfile"], b"");
    assert_case("argv_del10_delete_argv1_empty_stdin_no_records", 0, b"", &want_err, &out);
}

#[test]
fn argv_del11_deleted_clvar_operand_keeps_default_fs() {
    // Control + delete through initgetrec's clvar skip: with ARGV[1]="FS=,"
    // and ARGV[2]=c1f ("a,b\n"), the control run applies the command-line
    // assignment and $2 splits with "," -> "b".  Deleting ARGV[1] in BEGIN
    // removes the clvar operand, so FS stays the default and the record has
    // a single field -> $2 is the empty string, printed as a blank line.
    // C@829f525: control "b\n"; delete case "\n"; both exit 0.  C goldens:
    // /tmp/chorus/argvscen g0 (control) and g1.
    let dir = TempDir::new("del11");
    write_files(dir.path(), &[("c1f", b"a,b\n")]);
    let want_err = subst_bin(b"");
    // control: the clvar IS applied (no delete)
    let out = run_awk(dir.path(), &[b"{ print $2 }", b"FS=,", b"c1f"], b"");
    assert_case(
        "argv_del11_deleted_clvar_operand_keeps_default_fs",
        0,
        b"b\n",
        &want_err,
        &out,
    );
    // delete ARGV[1] (the clvar): FS never assigned -> default FS -> $2 ""
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { delete ARGV[1] } { print $2 }", b"FS=,", b"c1f"],
        b"",
    );
    assert_case(
        "argv_del11_deleted_clvar_operand_keeps_default_fs",
        0,
        b"\n",
        &want_err,
        &out,
    );
}

#[test]
fn argv_del12_midwalk_delete_argc_capped_at_open_file() {
    // Whole-table delete executed MID-WALK (in the NR==1 rule, after the
    // walk opened m1): the open file handle keeps delivering its records;
    // the rebuilt table (ARGC=2, ARGV[1]=/dev/null) must not crash the next
    // getrec — after m1's EOF, argno advances past the rebuilt ARGC and the
    // walk ends, so m2/m3 are never opened.  All three binaries (parent,
    // fixed C, Rust) agree here because no getargv call happens after the
    // delete; it pins the record-loop continuation semantics.  C@829f525:
    // "1:m1a\n2:m1b\n3:m1c\n", exit 0.  C golden: /tmp/chorus/argvscen mf
    // (f0 variant over m1 m2 m3).
    let dir = TempDir::new("del12");
    write_files(
        dir.path(),
        &[
            ("m1", b"m1a\nm1b\nm1c\n"),
            ("m2", b"m2a\nm2b\n"),
            ("m3", b"m3a\n"),
        ],
    );
    let want_err = subst_bin(b"");
    let prog = b"NR==1 { delete ARGV; ARGV[0]=\"awk\"; ARGV[1]=\"/dev/null\"; ARGC=2 } { print NR \":\" $0 }";
    let out = run_awk(dir.path(), &[prog, b"m1", b"m2", b"m3"], b"");
    assert_case(
        "argv_del12_midwalk_delete_argc_capped_at_open_file",
        0,
        b"1:m1a\n2:m1b\n3:m1c\n",
        &want_err,
        &out,
    );
}
