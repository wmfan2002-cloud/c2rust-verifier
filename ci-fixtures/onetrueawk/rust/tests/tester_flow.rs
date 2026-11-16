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
fn fl01_exit_code_begin() {
    // C-verified command: awk BEGIN{ exit 7 }   (C exit 7)
    // exit 7 in BEGIN: exit status 7, no END, empty output
    let dir = TempDir::new("fl01_exit_code_begin");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ exit 7 }"], b"", None, None);
    assert_case("fl01_exit_code_begin", 7, b"", &want_err, &out);
}

#[test]
fn fl02_exit_then_end() {
    // C-verified command: awk BEGIN{ print "b"; exit 3 } END{ print "end" }   (C exit 3)
    // exit 3 in BEGIN still runs END; final status 3
    let dir = TempDir::new("fl02_exit_then_end");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22b\x22; exit 3 } END{ print \x22end\x22 }"], b"", None, None);
    assert_case("fl02_exit_then_end", 3, b"b\x0aend\x0a", &want_err, &out);
}

#[test]
fn fl03_exit0_then_end() {
    // C-verified command: awk BEGIN{ exit 0 } END{ print "end after exit0" }   (C exit 0)
    // exit 0 in BEGIN runs END and exits 0
    let dir = TempDir::new("fl03_exit0_then_end");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ exit 0 } END{ print \x22end after exit0\x22 }"], b"", None, None);
    assert_case("fl03_exit0_then_end", 0, b"end after exit0\x0a", &want_err, &out);
}

#[test]
fn fl04_div_zero_fatal() {
    // C-verified command: awk BEGIN{ print 1/0; print "never" }   (C exit 2)
    // division by zero -> FATAL 'division by zero' + ' source line number 1', exit 2, no further output
    let dir = TempDir::new("fl04_div_zero_fatal");
    let want_err = subst_bin(b"%BIN%: division by zero\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print 1/0; print \x22never\x22 }"], b"", None, None);
    assert_case("fl04_div_zero_fatal", 2, b"", &want_err, &out);
}

#[test]
fn fl05_next_nextfile() {
    // C-verified command: awk { if ($0 == "skipme") next; if (NR == 4) nextfile; print NR, $0; } END{ print "END NR=" NR }  (stdin: 25 bytes)   (C exit 0)
    // next skips a record; nextfile aborts input; END still runs with NR=4
    let dir = TempDir::new("fl05_next_nextfile");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{ if ($0 == \x22skipme\x22) next; if (NR == 4) nextfile; print NR, $0; } END{ print \x22END NR=\x22 NR }"], b"line1\x0askipme\x0aline3\x0aline4\x0a", None, None);
    assert_case("fl05_next_nextfile", 0, b"1 line1\x0a3 line3\x0aEND NR=4\x0a", &want_err, &out);
}

#[test]
fn fl06_arrays_loops() {
    // C-verified command: awk BEGIN{\n  for (i = 1; i <= 3; i++) a[i] = i * 10;\n  a["x"] = 5;\n  for (k in a) { if (k == "x") continue; if (a[k] == 20) break; print "k=" k " v=" a[k] }\n  n = 0; do { n++ } while (n < 3); print "dowhile", n;\n  print "in:", (1 in a), ("x" in a), (5 in a), ("y" in a);\n  delete a["x"]; print "after del x:", ("x" in a);\n  delete a; print "after del all:", (1 in a), length(a);\n  b[1]=1; b[2]=2; b[3]=3;\n  for (k in b) { delete b[k]; if (k == 2) break }\n  for (k in b) print "left:" k "=" b[k];\n  print "len(b)=" length(b);\n}   (C exit 0)
    // for-in + break/continue, (k in a), delete single/all, delete-during-iteration
    let dir = TempDir::new("fl06_arrays_loops");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  for (i = 1; i <= 3; i++) a[i] = i * 10;\x0a  a[\x22x\x22] = 5;\x0a  for (k in a) { if (k == \x22x\x22) continue; if (a[k] == 20) break; print \x22k=\x22 k \x22 v=\x22 a[k] }\x0a  n = 0; do { n++ } while (n < 3); print \x22dowhile\x22, n;\x0a  print \x22in:\x22, (1 in a), (\x22x\x22 in a), (5 in a), (\x22y\x22 in a);\x0a  delete a[\x22x\x22]; print \x22after del x:\x22, (\x22x\x22 in a);\x0a  delete a; print \x22after del all:\x22, (1 in a), length(a);\x0a  b[1]=1; b[2]=2; b[3]=3;\x0a  for (k in b) { delete b[k]; if (k == 2) break }\x0a  for (k in b) print \x22left:\x22 k \x22=\x22 b[k];\x0a  print \x22len(b)=\x22 length(b);\x0a}"], b"", None, None);
    assert_case("fl06_arrays_loops", 0, b"dowhile 3\x0ain: 1 1 0 0\x0aafter del x: 0\x0aafter del all: 0 0\x0aleft:3=3\x0aleft:1=1\x0alen(b)=2\x0a", &want_err, &out);
}

#[test]
fn fl07_funcs_recursion() {
    // C-verified command: awk function fact(n,    acc) {\n  acc = 1;\n  while (n > 1) { acc *= n; n-- }\n  return acc;\n}\nfunction fib(n) { if (n < 2) return n; return fib(n-1) + fib(n-2); }\nfunction mod(x) { x = x + 100; return x }\nBEGIN{\n  print "fact5:", fact(5);\n  print "fib10:", fib(10);\n  y = 7; print "mod:", mod(y), "y still:", y;\n  print "func in expr:", fact(3) + fact(4);\n}   (C exit 0)
    // function calls, recursion (fib), extra declared params are locals (mod() must not clobber y)
    let dir = TempDir::new("fl07_funcs_recursion");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"function fact(n,    acc) {\x0a  acc = 1;\x0a  while (n > 1) { acc *= n; n-- }\x0a  return acc;\x0a}\x0afunction fib(n) { if (n < 2) return n; return fib(n-1) + fib(n-2); }\x0afunction mod(x) { x = x + 100; return x }\x0aBEGIN{\x0a  print \x22fact5:\x22, fact(5);\x0a  print \x22fib10:\x22, fib(10);\x0a  y = 7; print \x22mod:\x22, mod(y), \x22y still:\x22, y;\x0a  print \x22func in expr:\x22, fact(3) + fact(4);\x0a}"], b"", None, None);
    assert_case("fl07_funcs_recursion", 0, b"fact5: 120\x0afib10: 55\x0amod: 107 y still: 7\x0afunc in expr: 30\x0a", &want_err, &out);
}