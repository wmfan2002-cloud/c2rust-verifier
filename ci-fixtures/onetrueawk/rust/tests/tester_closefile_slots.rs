// Durable integration tests for the `awk` binary (crate `awk`).
// REGRESSION UNIT: C commit 240201426090 "Eliminate file management memory
// leak" (version 20220303) — run.c stdinit now heap-allocates the stdio
// slots' pathnames (tostring("/dev/stdin") ...) and closefile now
// unconditionally xfrees files[i].fname, so a malloc'd fname placed by
// openfile into a VACATED stdio slot (0..2) is freed on the next close.
// In the Rust port fname is an owned Vec that is dropped when closefile
// clears the slot, so the leak cannot exist; what must be pinned is the
// OBSERVABLE awk-level semantics of the fixed machinery: closing the
// stdio slots, reusing them for per-record files, and repeated
// open/close cycles staying correct and warning-free.
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the
// C reference binary built from THIS unit's C view (commit 240201426090,
// "version 20220303"; scratch build /tmp/chorus/awkref-2402014/a.out,
// `make` of the C view, verified `--version` -> "awk version 20220303") on
// the identical input, and each case was additionally differential-verified
// byte-for-byte against the Rust binary (stdout/stderr/exit code/output
// files all identical).  The commit's own demo (close("/dev/stderr"), then
// per-record `print > $0; close($0)`) is case sr01/sr05/sr11; the RSS-leak
// itself is not observable in either binary and is not asserted.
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
    // sr03-family programs call close("/dev/stdin") inside BEGIN, i.e. the
    // child closes its stdin pipe read end before the parent necessarily
    // finishes writing; the bytes are never read by those programs (getline
    // hits the /dev/null EOF the close installed), so EPIPE here is an
    // expected outcome of the close-under-test, not a harness error.  Other
    // write errors must still surface: ignoring them only starves the child,
    // which the assert_case on output/exit then catches.
    if let Some(child_stdin) = child.stdin.as_mut() {
        let _ = child_stdin.write_all(stdin);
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

/// stdin lines "<name>\n" building per-record files named "<name>.dat".
fn input_lines(n: usize) -> Vec<u8> {
    let mut v = Vec::new();
    for i in 0..n {
        v.extend_from_slice(format!("p{i:03}\n").as_bytes());
    }
    v
}

// ---------------------------------------------------------------------------
// sr01 — the commit demo's shape: close("/dev/stderr") vacates slot 2, then
// per-record { print > $0; close($0) } over 150 DISTINCT files, forcing
// openfile to reuse the vacated stdio slot (and later free slots) for a
// malloc'd fname on every cycle.  Every record must land in its own file,
// every close must return 0, and no warning/crash may occur.
// ---------------------------------------------------------------------------
#[test]
fn sr01_close_dev_stderr_then_per_record_files() {
    // C-verified command: (150 records) awk 'BEGIN { r = close("/dev/stderr"); print "r=" r } { f = sprintf("f%04d", NR); print "content-of-" f > f; c = close(f); if (c != 0) bad++ } END { print "records=" NR " bad=" bad+0 }'   (C exit 0)
    let dir = TempDir::new("sr01_close_dev_stderr_then_per_record_files");
    let want_err = b"";
    let stdin = b"x\n".repeat(150);
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { r = close(\"/dev/stderr\"); print \"r=\" r } { f = sprintf(\"f%04d\", NR); print \"content-of-\" f > f; c = close(f); if (c != 0) bad++ } END { print \"records=\" NR \" bad=\" bad+0 }"],
        &stdin,
        None,
        None,
    );
    assert_case(
        "sr01_close_dev_stderr_then_per_record_files",
        0,
        b"r=0\nrecords=150 bad=0\n",
        want_err,
        &out,
    );
    // every record landed in the right file (C: content-of-f0001..f0150)
    for i in 1..=150 {
        let name = format!("f{i:04}");
        let content = format!("content-of-{name}\n");
        assert_eq!(
            std::fs::read(dir.path().join(&name)).unwrap_or_default(),
            content.as_bytes(),
            "file {name} content mismatch"
        );
    }
}

// ---------------------------------------------------------------------------
// sr02 — vacate ALL THREE stdio slots (close /dev/stdin, /dev/stdout,
// /dev/stderr: slot 0/1/2 reuse), then process 100 records from a FILE via
// getline, opening/closing 100 per-record files that reuse the vacated
// slots.  stdout and stderr are /dev/null by then, so the only observable
// output is summary.txt (opened after the closes).
// ---------------------------------------------------------------------------
#[test]
fn sr02_vacate_all_stdio_slots_reuse() {
    // C-verified command: awk 'BEGIN { s0 = close("/dev/stdin"); s1 = close("/dev/stdout"); s2 = close("/dev/stderr"); while ((getline line < "in.txt") > 0) { f = line ".dat"; print "rec-data-" line > f; if (close(f) != 0) bad++; n++ } print "s0=" s0 " s1=" s1 " s2=" s2 " n=" n " bad=" bad+0 > "summary.txt" }'   (C exit 0)
    let dir = TempDir::new("sr02_vacate_all_stdio_slots_reuse");
    let in_txt: Vec<u8> = (0..100).flat_map(|i| format!("d{i:03}\n").into_bytes()).collect();
    write_files(dir.path(), &[("in.txt", &in_txt)]);
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s0 = close(\"/dev/stdin\"); s1 = close(\"/dev/stdout\"); s2 = close(\"/dev/stderr\"); while ((getline line < \"in.txt\") > 0) { f = line \".dat\"; print \"rec-data-\" line > f; if (close(f) != 0) bad++; n++ } print \"s0=\" s0 \" s1=\" s1 \" s2=\" s2 \" n=\" n \" bad=\" bad+0 > \"summary.txt\" }"],
        b"",
        None,
        None,
    );
    assert_eq!(out.status.code(), Some(0), "exit code\n--- stderr:\n{}", esc(&out.stderr));
    assert_eq!(out.stdout, b"", "stdout must be empty (closed to /dev/null)");
    assert_eq!(out.stderr, b"", "stderr must be empty (closed to /dev/null)");
    assert_eq!(
        std::fs::read(dir.path().join("summary.txt")).unwrap_or_default(),
        b"s0=0 s1=0 s2=0 n=100 bad=0\n",
        "summary.txt content mismatch"
    );
    for i in 0..100 {
        let name = format!("d{i:03}.dat");
        let content = format!("rec-data-d{i:03}\n");
        assert_eq!(
            std::fs::read(dir.path().join(&name)).unwrap_or_default(),
            content.as_bytes(),
            "file {name} content mismatch"
        );
    }
}

// ---------------------------------------------------------------------------
// sr03 — close("/dev/stdin") returns 0 (the freopen("/dev/null") succeeded),
// redirects the stdin stream to /dev/null so plain getline hits EOF (n=0),
// and a SECOND close of the same name returns -1 (the slot was cleared).
// ---------------------------------------------------------------------------
#[test]
fn sr03_close_dev_stdin_then_reads_eof() {
    // C-verified command: awk 'BEGIN { r = close("/dev/stdin"); while ((getline x) > 0) n++; r2 = close("/dev/stdin"); print "r=" r " n=" n+0 " r2=" r2 }'  (C exit 0, stdout 'r=0 n=0 r2=-1')
    let dir = TempDir::new("sr03_close_dev_stdin_then_reads_eof");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { r = close(\"/dev/stdin\"); while ((getline x) > 0) n++; r2 = close(\"/dev/stdin\"); print \"r=\" r \" n=\" n+0 \" r2=\" r2 }"],
        b"line1\nline2\nline3\n",
        None,
        None,
    );
    assert_case("sr03_close_dev_stdin_then_reads_eof", 0, b"r=0 n=0 r2=-1\n", b"", &out);
}

// ---------------------------------------------------------------------------
// sr04 — close("/dev/stdout") freopen()s the stdout stream and process fd 1
// onto /dev/null; the redirection machinery stays intact: 100 per-record
// files open/close (reusing the vacated slot 1), plain prints after the
// close vanish ("leak-if-seen", "end-marker"), and END-block file
// redirection still works (final.txt).
// ---------------------------------------------------------------------------
#[test]
fn sr04_close_dev_stdout_redirection_intact() {
    // C-verified command: (100 records p000..p099) awk 'BEGIN { close("/dev/stdout") } { f = $0 ".dat"; print "body-" NR > f; if (close(f) != 0) bad++; if (NR == 50) print "leak-if-seen" } END { print "final" > "final.txt"; print "end-marker"; print "bad=" bad+0 > "final.txt" }'   (C exit 0)
    let dir = TempDir::new("sr04_close_dev_stdout_redirection_intact");
    let stdin = input_lines(100);
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { close(\"/dev/stdout\") } { f = $0 \".dat\"; print \"body-\" NR > f; if (close(f) != 0) bad++ ; if (NR == 50) print \"leak-if-seen\" } END { print \"final\" > \"final.txt\"; print \"end-marker\"; print \"bad=\" bad+0 > \"final.txt\" }"],
        &stdin,
        None,
        None,
    );
    assert_case("sr04_close_dev_stdout_redirection_intact", 0, b"", b"", &out);
    assert_eq!(
        std::fs::read(dir.path().join("final.txt")).unwrap_or_default(),
        b"final\nbad=0\n",
        "final.txt content mismatch"
    );
    for i in 0..100 {
        let name = format!("p{i:03}.dat");
        let content = format!("body-{}\n", i + 1);
        assert_eq!(
            std::fs::read(dir.path().join(&name)).unwrap_or_default(),
            content.as_bytes(),
            "file {name} content mismatch"
        );
    }
}

// ---------------------------------------------------------------------------
// sr05 — the commit demo's exact open/close pattern on ONE name: 300
// cycles of { print > "y"; close("y") } after close("/dev/stderr").  Each
// cycle truncates and rewrites "y" through the same reused slot; the file
// must hold exactly the last record, every close returns 0, and a read-back
// of "y" in END sees exactly one line.
// ---------------------------------------------------------------------------
#[test]
fn sr05_same_name_reopen_cycles() {
    // C-verified command: (300 records) awk 'BEGIN { close("/dev/stderr") } { print NR > "y"; c = close("y"); if (c != 0) bad++ } END { print "n=" NR " bad=" bad+0; while ((getline z < "y") > 0) c2++ ; print "y-lines=" c2+0 }'   (C exit 0, stdout 'n=300 bad=0\ny-lines=1')
    let dir = TempDir::new("sr05_same_name_reopen_cycles");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { close(\"/dev/stderr\") } { print NR > \"y\"; c = close(\"y\"); if (c != 0) bad++ } END { print \"n=\" NR \" bad=\" bad+0; while ((getline z < \"y\") > 0) c2++ ; print \"y-lines=\" c2+0 }"],
        &b"z\n".repeat(300),
        None,
        None,
    );
    assert_case("sr05_same_name_reopen_cycles", 0, b"n=300 bad=0\ny-lines=1\n", b"", &out);
    assert_eq!(
        std::fs::read(dir.path().join("y")).unwrap_or_default(),
        b"300\n",
        "file y content mismatch (must hold exactly the last record)"
    );
}

// ---------------------------------------------------------------------------
// sr06 — after vacating slots 0..2, open TWENTY files concurrently (17th
// open grows the table past the initial FOPEN_MAX=16 entries), close them
// all, and verify every close returned 0 and every file holds its own data.
// ---------------------------------------------------------------------------
#[test]
fn sr06_vacated_slots_concurrent_table_growth() {
    // C-verified command: awk 'BEGIN { close("/dev/stdin"); close("/dev/stdout"); close("/dev/stderr"); for (i = 0; i < 20; i++) { f = sprintf("m%02d.txt", i); print "data-" i > f } for (i = 0; i < 20; i++) { f = sprintf("m%02d.txt", i); if (close(f) != 0) bad++ } print "closed=20 bad=" bad+0 > "mresult.txt" }'   (C exit 0)
    let dir = TempDir::new("sr06_vacated_slots_concurrent_table_growth");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { close(\"/dev/stdin\"); close(\"/dev/stdout\"); close(\"/dev/stderr\"); for (i = 0; i < 20; i++) { f = sprintf(\"m%02d.txt\", i); print \"data-\" i > f } for (i = 0; i < 20; i++) { f = sprintf(\"m%02d.txt\", i); if (close(f) != 0) bad++ } print \"closed=20 bad=\" bad+0 > \"mresult.txt\" }"],
        b"",
        None,
        None,
    );
    assert_eq!(out.status.code(), Some(0), "exit code\n--- stderr:\n{}", esc(&out.stderr));
    assert_eq!(out.stdout, b"", "stdout must be empty (closed to /dev/null)");
    assert_eq!(out.stderr, b"", "stderr must be empty (closed to /dev/null)");
    assert_eq!(
        std::fs::read(dir.path().join("mresult.txt")).unwrap_or_default(),
        b"closed=20 bad=0\n",
        "mresult.txt content mismatch"
    );
    for i in 0..20 {
        let name = format!("m{i:02}.txt");
        let content = format!("data-{i}\n");
        assert_eq!(
            std::fs::read(dir.path().join(&name)).unwrap_or_default(),
            content.as_bytes(),
            "file {name} content mismatch"
        );
    }
}

// ---------------------------------------------------------------------------
// sr07 — close("/dev/stderr") returns 0 and redirects the stderr stream to
// /dev/null: a later write to "/dev/stderr" via > redirection (which
// openfile re-serves through fopen("/dev/fd/2")) is invisible.  stdout is
// unaffected.
// ---------------------------------------------------------------------------
#[test]
fn sr07_close_dev_stderr_reopen_vanishes() {
    // C-verified command: awk 'BEGIN { r = close("/dev/stderr"); print "r=" r; print "to-stderr-after-close" > "/dev/stderr" } END { print "done" }'   (C exit 0, stdout 'r=0\ndone')
    let dir = TempDir::new("sr07_close_dev_stderr_reopen_vanishes");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { r = close(\"/dev/stderr\"); print \"r=\" r; print \"to-stderr-after-close\" > \"/dev/stderr\" } END { print \"done\" }"],
        b"",
        None,
        None,
    );
    assert_case("sr07_close_dev_stderr_reopen_vanishes", 0, b"r=0\ndone\n", b"", &out);
}

// ---------------------------------------------------------------------------
// sr08 — close("/dev/stdout") (return 0), then print via > "/dev/stdout":
// openfile creates a NEW table entry in the vacated slot 1 for the
// fopen("/dev/fd/1") stream (now /dev/null), and closing THAT entry again
// must return 0 — the exact close-of-malloc'd-fname-in-a-stdio-slot shape
// that leaked in C before this commit.  All stdout prints vanish.
// ---------------------------------------------------------------------------
#[test]
fn sr08_reopen_dev_stdout_slot_close_ok() {
    // C-verified command: awk 'BEGIN { r = close("/dev/stdout"); print "via-redir" > "/dev/stdout"; r2 = close("/dev/stdout"); print "plain" } END { print "end r=" r " r2=" r2 > "e.txt" }'   (C exit 0, e.txt 'end r=0 r2=0')
    let dir = TempDir::new("sr08_reopen_dev_stdout_slot_close_ok");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { r = close(\"/dev/stdout\"); print \"via-redir\" > \"/dev/stdout\"; r2 = close(\"/dev/stdout\"); print \"plain\" } END { print \"end r=\" r \" r2=\" r2 > \"e.txt\" }"],
        b"",
        None,
        None,
    );
    assert_case("sr08_reopen_dev_stdout_slot_close_ok", 0, b"", b"", &out);
    assert_eq!(
        std::fs::read(dir.path().join("e.txt")).unwrap_or_default(),
        b"end r=0 r2=0\n",
        "e.txt content mismatch"
    );
}

// ---------------------------------------------------------------------------
// sr09 — getline < "/dev/stdin" AFTER close("/dev/stdin") reaches EOF
// immediately (fopen of /dev/fd/0 -> /dev/null): 0 records read, close
// returned 0.
// ---------------------------------------------------------------------------
#[test]
fn sr09_getline_dev_stdin_after_close() {
    // C-verified command: awk 'BEGIN { r = close("/dev/stdin"); n = 0; while ((getline x < "/dev/stdin") > 0) n++; print "r=" r " n=" n }'   (C exit 0, stdout 'r=0 n=0')
    let dir = TempDir::new("sr09_getline_dev_stdin_after_close");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { r = close(\"/dev/stdin\"); n = 0; while ((getline x < \"/dev/stdin\") > 0) n++; print \"r=\" r \" n=\" n }"],
        b"",
        None,
        None,
    );
    assert_case("sr09_getline_dev_stdin_after_close", 0, b"r=0 n=0\n", b"", &out);
}

// ---------------------------------------------------------------------------
// sr10 — with the process's stderr on a REAL file (harness fd-2 redirect),
// close("/dev/stderr") returns 0 and freopen dup2()s /dev/null over fd 2: a
// later write to "/dev/stderr" must NOT grow the file — it holds exactly
// the pre-close bytes.  stdout keeps working.
// ---------------------------------------------------------------------------
#[test]
fn sr10_close_dev_stderr_file_redirected() {
    // C-verified command: (stderr -> err.log) awk 'BEGIN { print "before" > "/dev/stderr"; r = close("/dev/stderr"); print "r=" r; print "after-close" > "/dev/stderr"; print "done" }'   (C exit 0; err.log 'before' only)
    let dir = TempDir::new("sr10_close_dev_stderr_file_redirected");
    let errp = dir.path().join("err.log");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { print \"before\" > \"/dev/stderr\"; r = close(\"/dev/stderr\"); print \"r=\" r; print \"after-close\" > \"/dev/stderr\"; print \"done\" }"],
        b"",
        None,
        Some(&errp),
    );
    assert_eq!(out.status.code(), Some(0), "exit code");
    assert_eq!(out.stdout, b"r=0\ndone\n", "stdout mismatch");
    let got_err = std::fs::read(&errp).unwrap();
    assert_eq!(got_err, b"before\n", "err.log must hold only the pre-close write");
}

// ---------------------------------------------------------------------------
// sr11 — the commit demo at scale: 20000 records of { print NR > "y";
// close("y") } after close("/dev/stderr"), i.e. 20000 open/truncate/write/
// close cycles through the same vacated slot.  No crash, no warning, every
// close returns 0, and "y" holds exactly the last record.
// ---------------------------------------------------------------------------
#[test]
fn sr11_demo_scale_20000_cycles() {
    // C-verified command: (20000 records) awk 'BEGIN { close("/dev/stderr") } { print NR > "y"; c = close("y"); if (c != 0) bad++ } END { print "n=" NR " bad=" bad+0 }'   (C exit 0, stdout 'n=20000 bad=0')
    let dir = TempDir::new("sr11_demo_scale_20000_cycles");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { close(\"/dev/stderr\") } { print NR > \"y\"; c = close(\"y\"); if (c != 0) bad++ } END { print \"n=\" NR \" bad=\" bad+0 }"],
        &b"z\n".repeat(20000),
        None,
        None,
    );
    assert_case("sr11_demo_scale_20000_cycles", 0, b"n=20000 bad=0\n", b"", &out);
    assert_eq!(
        std::fs::read(dir.path().join("y")).unwrap_or_default(),
        b"20000\n",
        "file y content mismatch (must hold exactly the last record)"
    );
}
