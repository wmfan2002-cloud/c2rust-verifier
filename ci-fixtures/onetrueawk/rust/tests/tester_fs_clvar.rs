// Durable integration tests for command-line FS=... variable assignments
// (awk 'prog' file FS=x file2) and the lazy field-split FS snapshot in
// getrec (one-true-awk commit 92aee59e6d4a, "FS is not set properly when
// assigned on the command line", PR#163).
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit 92aee59e6d4a, lib.c
// getrec; /tmp/chorus/awkref92/a.out, built 2026-09-04, "awk version
// 20221215") on the identical input, with LC_ALL=C.  The prebuilt
// /tmp/chorus/awkbuild/a.out was found to be STALE (built from the parent
// commit: its lib.c still carries the old entry-time `if (isrecord) {
// donefld=false; donerec=true; savefs(); }` block and lacks the block moved
// to record-read time), so the reference was rebuilt from the unit view and
// the goldens captured from that build.  stdout, stderr and exit code must
// match byte-for-byte.  argv0 appears only in FATAL messages (none of these
// cases produces one); %BIN% normalization is kept for that convention.
//
// What the commit changed (C lib.c:150-197): the `donefld = false;
// donerec = true; savefs();` block moved from getrec ENTRY to RECORD-READ
// time, i.e. to the end of the `if (isrecord)` block inside the normal-record
// branch (`if (c != 0 || buf[0] != '\0')`), after the $0 cell update, before
// the NR/FNR increments.  Consequence under test:
//   * command-line `FS=x` assignments sitting BETWEEN file operands are
//     processed by getrec's ARGV walk only when getrec reaches them; the
//     lazy split of the NEXT record must use the FS in effect when that
//     record was read (POSIX).  Pre-fix, the entry-time savefs had already
//     snapshotted the OLD FS, so the FIRST record of the file following the
//     assignment was split with the pre-assignment FS (fs05/fs06/fs09
//     discriminate: the parent-commit reference prints `x,y`/`c:d`/empty-$2
//     where this commit prints `x`/`c`/`y`).
//   * a getrec call that ends in EOF (true end of input: final main-loop
//     read before END, or a bare `getline` exhausting the input) must NOT
//     re-run the block: it must not clear donefld (forcing a re-split of the
//     still-current $0) nor re-snapshot inputFS with whatever FS the last
//     rule assigned.  fs07/fs08 discriminate: the parent-commit reference
//     re-splits the last record "x,y" with the rule-assigned FS "," in END
//     (prints `x`), while this commit keeps the record-read-time snapshot
//     (prints `x,y`).
// The canonical leading-assignment cases (fs01..fs04, `awk '{print $1}'
// FS=: file`) are pinned too: initgetrec() applies clvars that precede the
// first file operand BEFORE the first record is read, so those outputs are
// identical pre/post fix — they guard the fixed behavior at this commit.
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
            "chorus-awk-fscl-{}-{}-{}",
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
fn fs01_clvar_colon_first_file() {
    // C-verified command: awk '{print $1}' FS=: f1   (f1 = "a:b\n")   (C exit 0)
    // leading clvar, file operand: $1 split with ":" -> "a" (unchanged by
    // the fix; initgetrec applies leading clvars before the first read)
    let dir = TempDir::new("fs01");
    write_files(dir.path(), &[("f1", b"a:b\n")]);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{print $1}", b"FS=:", b"f1"], b"");
    assert_case("fs01_clvar_colon_first_file", 0, b"a\n", &want_err, &out);
}

#[test]
fn fs02_clvar_comma_no_split() {
    // C-verified command: awk '{print $1}' FS=, f1   (f1 = "a:b\n")   (C exit 0)
    // FS=, does not match the record -> whole record is $1
    let dir = TempDir::new("fs02");
    write_files(dir.path(), &[("f1", b"a:b\n")]);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{print $1}", b"FS=,", b"f1"], b"");
    assert_case("fs02_clvar_comma_no_split", 0, b"a:b\n", &want_err, &out);
}

#[test]
fn fs03_clvar_comma_two_records() {
    // C-verified command: awk '{print $2}' FS=, f3   (f3 = "x,y\nz,w\n")   (C exit 0)
    // every record of the file splits with the command-line FS
    let dir = TempDir::new("fs03");
    write_files(dir.path(), &[("f3", b"x,y\nz,w\n")]);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{print $2}", b"FS=,", b"f3"], b"");
    assert_case("fs03_clvar_comma_two_records", 0, b"y\nw\n", &want_err, &out);
}

#[test]
fn fs04_clvar_colon_stdin() {
    // C-verified command: printf 'a:b\n' | awk '{print $1}' FS=:   (C exit 0)
    // no file operands: the leading clvar is applied before the stdin
    // records are read (initgetrec walks all-clvar ARGV, sets infile=stdin)
    let dir = TempDir::new("fs04");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{print $1}", b"FS=:"], b"a:b\n");
    assert_case("fs04_clvar_colon_stdin", 0, b"a\n", &want_err, &out);
}

#[test]
fn fs05_clvar_between_files_splits_next_file() {
    // C-verified command: awk '{print $1}' f4 FS=, f5   (f4="m:n\n", f5="x,y\n")   (C exit 0)
    // THE regression this commit fixes: the FS=, assignment sits between
    // the files; f4's record is split with the default FS (no ',' match ->
    // $1="m:n") and the FIRST record of f5 must split with the FS in effect
    // when it was read (",", -> $1="x").  Pre-fix reference prints
    // "m:n\nx,y\n" (entry-time savefs snapshot the default FS before the
    // ARGV walk reached the assignment; f5's first record was lazily split
    // with the OLD FS).
    let dir = TempDir::new("fs05");
    write_files(dir.path(), &[("f4", b"m:n\n"), ("f5", b"x,y\n")]);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{print $1}", b"f4", b"FS=,", b"f5"], b"");
    assert_case("fs05_clvar_between_files_splits_next_file", 0, b"m:n\nx\n", &want_err, &out);
}

#[test]
fn fs06_clvar_colon_between_files() {
    // C-verified command: awk '{print $1}' f7 FS=: f8   (f7="a:b\n", f8="c:d\n")   (C exit 0)
    // colon variant of fs05: f7 splits with the default FS ($1="a:b"); the
    // first record of f8 splits with ":" -> $1="c".  Pre-fix reference
    // prints "a:b\nc:d\n" for the f8 record.
    let dir = TempDir::new("fs06");
    write_files(dir.path(), &[("f7", b"a:b\n"), ("f8", b"c:d\n")]);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{print $1}", b"f7", b"FS=:", b"f8"], b"");
    assert_case("fs06_clvar_colon_between_files", 0, b"a:b\nc\n", &want_err, &out);
}

#[test]
fn fs07_eof_getrec_keeps_record_time_fs() {
    // C-verified command: awk '{ FS="," } END { print $1 }' g3   (g3="x,y\n")   (C exit 0)
    // EOF half of the moved block: the final main-loop getrec returns 0 at
    // EOF; it must NOT re-snapshot inputFS with the FS the last rule
    // assigned.  The record "x,y" was read while FS=" ", so END's $1 must
    // be the record-time split "x,y".  Pre-fix reference re-snapshots "," at
    // the EOF call's entry and prints "x".
    let dir = TempDir::new("fs07");
    write_files(dir.path(), &[("g3", b"x,y\n")]);
    let want_err = subst_bin(b"");
    let prog = b"{ FS=\x22,\x22 } END { print $1 }";
    let out = run_awk(dir.path(), &[prog, b"g3"], b"");
    assert_case("fs07_eof_getrec_keeps_record_time_fs", 0, b"x,y\n", &want_err, &out);
}

#[test]
fn fs08_eof_getline_keeps_split_state() {
    // C-verified command:
    //   awk '{ print $1; FS=","; if ((getline) <= 0) print "eof"; print $1 }' g3
    //   (g3="x,y\n")   (C exit 0)
    // A bare `getline` (isrecord=true) that exhausts the input returns 0
    // mid-rule; that EOF call must not clear donefld (forcing a re-split of
    // the current $0) nor re-snapshot inputFS.  $1 was already split with
    // the record-time FS (" ", -> "x,y"); the second print must still yield
    // "x,y".  Pre-fix reference clears donefld and snapshots "," at the EOF
    // getline entry, so the second print re-splits and yields "x".
    let dir = TempDir::new("fs08");
    write_files(dir.path(), &[("g3", b"x,y\n")]);
    let want_err = subst_bin(b"");
    let prog = b"{ print $1; FS=\x22,\x22; if ((getline) <= 0) print \x22eof\x22; print $1 }";
    let out = run_awk(dir.path(), &[prog, b"g3"], b"");
    assert_case(
        "fs08_eof_getline_keeps_split_state",
        0,
        b"x,y\neof\nx,y\n",
        &want_err,
        &out,
    );
}

#[test]
fn fs09_only_first_record_of_next_file_affected() {
    // C-verified command: awk '{ print $2 }' f4 FS=, f6   (f4="m:n\n", f6="x,y\nu,v\n")   (C exit 0)
    // Only the FIRST record of the file following the assignment is read by
    // the same getrec call that processed the clvar; later records of that
    // file are read by later calls whose entry already sees the new FS, so
    // they split correctly either way.  f4's $2 under the default FS is the
    // empty string (single field) -> empty line; f6's records split with
    // "," -> "y" then "v".  Pre-fix reference prints "\n\nv\n" (first f6
    // record split with the old FS -> $2 empty).
    let dir = TempDir::new("fs09");
    write_files(dir.path(), &[("f4", b"m:n\n"), ("f6", b"x,y\nu,v\n")]);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{ print $2 }", b"f4", b"FS=,", b"f6"], b"");
    assert_case("fs09_only_first_record_of_next_file_affected", 0, b"\ny\nv\n", &want_err, &out);
}
