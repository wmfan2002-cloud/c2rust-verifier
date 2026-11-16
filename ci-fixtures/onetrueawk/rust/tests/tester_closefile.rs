// Durable integration tests for the `awk` binary (crate `awk`).
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit 240201426090,
// "version 20220303", /tmp/chorus/awkbuild/a.out, built 2026-09-04) on the
// identical input.  The generator diffed the Rust binary against those C
// bytes: stdout, stderr, exit code and output files must match byte-for-byte.
// argv0 appears only in messages; C output was captured with the binary path
// normalized to %BIN% and the tests substitute the real path at runtime.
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
fn cf01_close_dev_full_explicit() {
    // C-verified command: awk BEGIN{ print "x" > "/dev/full"; close("/dev/full") }   (C exit 2)
    // awk 'BEGIN{ print "x" > "/dev/full"; close("/dev/full") }' (C: exit 2, FATAL 'write error on /dev/full' at the fflush inside closefile)
    let dir = TempDir::new("cf01_close_dev_full_explicit");
    let want_err = subst_bin(b"%BIN%: write error on /dev/full\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22x\x22 > \x22/dev/full\x22; close(\x22/dev/full\x22) }"], b"", None, None);
    assert_case("cf01_close_dev_full_explicit", 2, b"", &want_err, &out);
}

#[test]
fn cf02_close_dev_full_at_exit() {
    // C-verified command: awk BEGIN{ print "hi" > "/dev/full" }   (C exit 2)
    // buffered write to /dev/full hits ENOSPC at closeall's flush -> same FATAL 'write error on /dev/full', exit 2
    let dir = TempDir::new("cf02_close_dev_full_at_exit");
    let want_err = subst_bin(b"%BIN%: write error on /dev/full\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22hi\x22 > \x22/dev/full\x22 }"], b"", None, None);
    assert_case("cf02_close_dev_full_at_exit", 2, b"", &want_err, &out);
}

#[test]
fn cf03_close_dev_stdout() {
    // C-verified command: awk BEGIN{ print "to-stdout"; close("/dev/stdout"); print "after-close"; print "err" > "/dev/stderr" }   (C exit 0)
    // close("/dev/stdout") freopen()s stdout onto /dev/null: later prints vanish; /dev/stderr still works
    let dir = TempDir::new("cf03_close_dev_stdout");
    let want_err = subst_bin(b"err\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22to-stdout\x22; close(\x22/dev/stdout\x22); print \x22after-close\x22; print \x22err\x22 > \x22/dev/stderr\x22 }"], b"", None, None);
    assert_case("cf03_close_dev_stdout", 0, b"to-stdout\x0a", &want_err, &out);
}

#[test]
fn cf04_close_read_file_twice() {
    // C-verified command: awk BEGIN{ while ((getline line < "in.txt") > 0) print line; print "r1=" close("in.txt"); print "r2=" close("in.txt") }   (C exit 0)
    // read file closed twice: first close returns 0, second -1 (no files[] entry)
    let dir = TempDir::new("cf04_close_read_file_twice");
    write_files(dir.path(), &[("in.txt", b"hello world\x0a")]);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ while ((getline line < \x22in.txt\x22) > 0) print line; print \x22r1=\x22 close(\x22in.txt\x22); print \x22r2=\x22 close(\x22in.txt\x22) }"], b"", None, None);
    assert_case("cf04_close_read_file_twice", 0, b"hello world\x0ar1=0\x0ar2=-1\x0a", &want_err, &out);
    let gotf = std::fs::read(dir.path().join("in.txt")).unwrap_or_default();
    assert_eq!(gotf, b"hello world\x0a", "file in.txt content mismatch");
}

#[test]
fn cf05_close_write_file_twice() {
    // C-verified command: awk BEGIN{ print "a" > "out1.txt"; print "r1=" close("out1.txt"); print "r2=" close("out1.txt") }   (C exit 0)
    // write file closed twice: r1=0, r2=-1; close() flushes the buffered 'a\n' into the file
    let dir = TempDir::new("cf05_close_write_file_twice");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22a\x22 > \x22out1.txt\x22; print \x22r1=\x22 close(\x22out1.txt\x22); print \x22r2=\x22 close(\x22out1.txt\x22) }"], b"", None, None);
    assert_case("cf05_close_write_file_twice", 0, b"r1=0\x0ar2=-1\x0a", &want_err, &out);
    let gotf = std::fs::read(dir.path().join("out1.txt")).unwrap_or_default();
    assert_eq!(gotf, b"a\x0a", "file out1.txt content mismatch");
}

#[test]
fn cf06_close_never_opened() {
    // C-verified command: awk BEGIN{ print "r=" close("/dev/full"); print "r2=" close("/dev/full") }   (C exit 0)
    // closing a name never opened: stat defaults true -> -1 each time, no error, exit 0
    let dir = TempDir::new("cf06_close_never_opened");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22r=\x22 close(\x22/dev/full\x22); print \x22r2=\x22 close(\x22/dev/full\x22) }"], b"", None, None);
    assert_case("cf06_close_never_opened", 0, b"r=-1\x0ar2=-1\x0a", &want_err, &out);
}

#[test]
fn cf07_close_pipe_cat() {
    // C-verified command: awk BEGIN{ print "first" | "cat"; print "rc=" close("cat") }   (C exit 0)
    // print | "cat" then close: pclose status 0 -> close returns 0; output arrives
    let dir = TempDir::new("cf07_close_pipe_cat");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22first\x22 | \x22cat\x22; print \x22rc=\x22 close(\x22cat\x22) }"], b"", None, None);
    assert_case("cf07_close_pipe_cat", 0, b"first\x0arc=0\x0a", &want_err, &out);
}

#[test]
fn cf08_close_dev_stderr_ok() {
    // C-verified command: awk BEGIN{ print "err-msg" > "/dev/stderr"; print "close-rc=" close("/dev/stderr"); print "still alive" }   (C exit 0)
    // close("/dev/stderr") with stderr on a regular file: flush succeeds, close returns 0, program continues
    let dir = TempDir::new("cf08_close_dev_stderr_ok");
    let want_err = subst_bin(b"err-msg\x0a");
    let errp = dir.path().join("err.log");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22err-msg\x22 > \x22/dev/stderr\x22; print \x22close-rc=\x22 close(\x22/dev/stderr\x22); print \x22still alive\x22 }"], b"", None, Some(&errp));
    assert_eq!(out.status.code(), Some(0), "exit code");
    assert_eq!(out.stdout, b"close-rc=0\x0astill alive\x0a", "stdout mismatch");
    let got_err = std::fs::read(&errp).unwrap();
    assert_eq!(got_err, want_err, "stderr-file mismatch");
    let gotf = std::fs::read(dir.path().join("err.log")).unwrap_or_default();
    assert_eq!(gotf, b"err-msg\x0a", "file err.log content mismatch");
}

#[test]
fn cf09_close_dev_stderr_devfull() {
    // C-verified command: awk BEGIN{ print "err-msg" > "/dev/stderr"; print "close-rc=" close("/dev/stderr"); print "still alive" }   (C exit 2)
    // same program with stderr redirected to /dev/full: C exits 2 with empty stdout (the closefile flush fails; the diagnostic is invisible on the full device)
    let dir = TempDir::new("cf09_close_dev_stderr_devfull");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22err-msg\x22 > \x22/dev/stderr\x22; print \x22close-rc=\x22 close(\x22/dev/stderr\x22); print \x22still alive\x22 }"], b"", None, Some(Path::new("/dev/full")));
    assert_eq!(out.status.code(), Some(2), "exit code");
    assert_eq!(out.stdout, b"", "stdout mismatch");
    assert_eq!(out.stderr, want_err, "stderr mismatch (C: none - it went to /dev/full)");
}

#[test]
fn cf10_stdout_devfull_closeall() {
    // C-verified command: awk BEGIN{ print "to redirected stdout" }   (C exit 2)
    // stdout redirected to /dev/full: closeall's flush of stdout hits ENOSPC -> FATAL 'write error on /dev/stdout', exit 2
    let dir = TempDir::new("cf10_stdout_devfull_closeall");
    let want_err = subst_bin(b"%BIN%: write error on /dev/stdout\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22to redirected stdout\x22 }"], b"", Some(Path::new("/dev/full")), None);
    assert_eq!(out.status.code(), Some(2), "exit code");
    assert!(out.stdout.is_empty(), "stdout went to /dev/full");
    assert_eq!(out.stderr, want_err, "stderr mismatch");
}

#[test]
fn cf11_append_reopen() {
    // C-verified command: awk BEGIN{ print "l1" >> "app.txt"; close("app.txt"); print "l2" >> "app.txt"; close("app.txt") }   (C exit 0)
    // >> append mode survives close/reopen
    let dir = TempDir::new("cf11_append_reopen");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22l1\x22 >> \x22app.txt\x22; close(\x22app.txt\x22); print \x22l2\x22 >> \x22app.txt\x22; close(\x22app.txt\x22) }"], b"", None, None);
    assert_case("cf11_append_reopen", 0, b"", &want_err, &out);
    let gotf = std::fs::read(dir.path().join("app.txt")).unwrap_or_default();
    assert_eq!(gotf, b"l1\x0al2\x0a", "file app.txt content mismatch");
}

#[test]
fn cf12_truncate_on_reopen() {
    // C-verified command: awk BEGIN{ print "first" > "t.txt"; close("t.txt"); print "second" > "t.txt"; close("t.txt") }   (C exit 0)
    // > mode re-truncates when the same name is reopened after close()
    let dir = TempDir::new("cf12_truncate_on_reopen");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22first\x22 > \x22t.txt\x22; close(\x22t.txt\x22); print \x22second\x22 > \x22t.txt\x22; close(\x22t.txt\x22) }"], b"", None, None);
    assert_case("cf12_truncate_on_reopen", 0, b"", &want_err, &out);
    let gotf = std::fs::read(dir.path().join("t.txt")).unwrap_or_default();
    assert_eq!(gotf, b"second\x0a", "file t.txt content mismatch");
}