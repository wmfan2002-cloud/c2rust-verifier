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
fn gl01_records_stdin() {
    // C-verified command: awk { print "rec:" $0 } BEGIN{}  (stdin: 8 bytes)   (C exit 0)
    // main loop reads stdin records
    let dir = TempDir::new("gl01_records_stdin");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{ print \x22rec:\x22 $0 } BEGIN{}"], b"one\x0atwo\x0a", None, None);
    assert_case("gl01_records_stdin", 0, b"rec:one\x0arec:two\x0a", &want_err, &out);
}

#[test]
fn gl02_getline_file() {
    // C-verified command: awk BEGIN{\n  print "g1:", (getline line);\n  print "line=" line;\n  print "g2:", (getline x < "in.txt"), "x=" x;\n  close("in.txt");\n  while ((getline y < "in.txt") > 0) n++;\n  close("in.txt");\n  print "n=" n;\n}   (C exit 0)
    // getline (stdin), getline var < file, close + re-read the same file
    let dir = TempDir::new("gl02_getline_file");
    write_files(dir.path(), &[("in.txt", b"hello\x0a")]);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  print \x22g1:\x22, (getline line);\x0a  print \x22line=\x22 line;\x0a  print \x22g2:\x22, (getline x < \x22in.txt\x22), \x22x=\x22 x;\x0a  close(\x22in.txt\x22);\x0a  while ((getline y < \x22in.txt\x22) > 0) n++;\x0a  close(\x22in.txt\x22);\x0a  print \x22n=\x22 n;\x0a}"], b"", None, None);
    assert_case("gl02_getline_file", 0, b"g1: 0\x0aline=\x0ag2: 1 x=hello\x0an=1\x0a", &want_err, &out);
}

#[test]
fn gl03_cmd_getline() {
    // C-verified command: awk BEGIN{\n  cmd = "printf hello";\n  print "pipe getline:", (cmd | getline z), "z=" z;\n  close(cmd);\n  "echo world" | getline w; print "w=" w; close("echo world");\n}   (C exit 0)
    // cmd | getline and the 'cmd' | getline short form; close() of the command
    let dir = TempDir::new("gl03_cmd_getline");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  cmd = \x22printf hello\x22;\x0a  print \x22pipe getline:\x22, (cmd | getline z), \x22z=\x22 z;\x0a  close(cmd);\x0a  \x22echo world\x22 | getline w; print \x22w=\x22 w; close(\x22echo world\x22);\x0a}"], b"", None, None);
    assert_case("gl03_cmd_getline", 0, b"pipe getline: 1 z=hello\x0aw=world\x0a", &want_err, &out);
}

#[test]
fn gl04_print_pipe() {
    // C-verified command: awk BEGIN{\n  print "to pipe"; print "one" | "cat"; print "two" | "cat"; close("cat");\n  print "again"; print "three" | "cat"; close("cat");\n  print "rc bad close:", close("never-opened");\n}   (C exit 0)
    // print | cmd buffering: close() flushes; reusing the cmd string opens a fresh pipe; close of never-opened -> -1
    let dir = TempDir::new("gl04_print_pipe");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  print \x22to pipe\x22; print \x22one\x22 | \x22cat\x22; print \x22two\x22 | \x22cat\x22; close(\x22cat\x22);\x0a  print \x22again\x22; print \x22three\x22 | \x22cat\x22; close(\x22cat\x22);\x0a  print \x22rc bad close:\x22, close(\x22never-opened\x22);\x0a}"], b"", None, None);
    assert_case("gl04_print_pipe", 0, b"to pipe\x0aone\x0atwo\x0aagain\x0athree\x0arc bad close: -1\x0a", &want_err, &out);
}

#[test]
fn gl05_getline_missing() {
    // C-verified command: awk BEGIN{ r = (getline v < "no-such.txt"); print "r=" r, "v=" v }   (C exit 0)
    // getline < missing file returns -1 (no warning), var untouched
    let dir = TempDir::new("gl05_getline_missing");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r = (getline v < \x22no-such.txt\x22); print \x22r=\x22 r, \x22v=\x22 v }"], b"", None, None);
    assert_case("gl05_getline_missing", 0, b"r=-1 v=\x0a", &want_err, &out);
}