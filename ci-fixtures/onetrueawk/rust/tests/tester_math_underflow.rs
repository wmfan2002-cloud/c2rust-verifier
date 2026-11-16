// REGRESSION: libm underflow parity of the errcheck wrapper (C lib.c:738-751
// vs Rust src/lib.rs errcheck).
//
// C-observed (reference binary /tmp/chorus/awkbuild/a.out, awk version
// 20220303, glibc x86-64):
//   $ awk 'BEGIN{ printf "exp-1000: [%g]\n", exp(-1000) }'
//   stdout: exp-1000: [1]
//   stderr: /tmp/chorus/awkbuild/a.out: exp result out of range
//            source line number 1
//   exit 0
// glibc exp(-1000) underflows, sets errno ERANGE, and C errcheck() responds
// by warning "exp result out of range" and RETURNING 1.0 in place of the
// tiny result.  The Rust errcheck is value-based (Rust math never sets
// errno, lib.rs module CONTRACT-NOTE lines ~103-110): it only sees the IEEE
// result 0.0, prints nothing and returns 0.0.  Same class for pow(): the
// 2^-1100 integer-exponent-<0 path goes through libm pow:
//   $ awk 'BEGIN{ printf "p: [%g]\n", 2^-1100 }'
//   C  stdout: p: [1]      stderr: ...: pow result out of range
//   Rust stdout: p: [0]    stderr: (empty)
//
// These tests encode the C-observed bytes.  The underflow class is fixed in
// Rust via cenv libm wrappers + errno-based errcheck (src/lib.rs errcheck),
// so tests 1 and 2 now PASS; tests 3 and 4 (exp(-745) = exact minimum
// subnormal -> no ERANGE in glibc, 2^-1074 likewise) guard the boundary.
#![cfg(unix)]
use std::path::PathBuf;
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
            "chorus-awk-und-{}-{}-{}",
            tag,
            std::process::id(),
            n
        ));
        std::fs::create_dir_all(&p).unwrap();
        TempDir(p)
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run_prog(prog: &[u8]) -> Output {
    let mut cmd = Command::new(bin());
    cmd.env("LC_ALL", "C")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    use std::os::unix::ffi::OsStringExt;
    cmd.arg(std::ffi::OsString::from_vec(prog.to_vec()));
    cmd.output().unwrap()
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

fn want_err(tail: &[u8]) -> Vec<u8> {
    // C-observed stderr is "<argv0>: <msg>\n source line number 1\n".
    let mut v = bin().as_bytes().to_vec();
    v.extend_from_slice(b": ");
    v.extend_from_slice(tail);
    v
}

// Known divergence 1/2: glibc exp underflow -> C warns + returns 1 (observed
// bytes below); Rust returns the silently-rounded 0.0.
#[test]
fn exp_underflow_matches_c() {
    let _ = TempDir::new("exp");
    let out = run_prog(b"BEGIN{ printf \"exp-1000: [%g]\\n\", exp(-1000); printf \"exp-746: [%g]\\n\", exp(-746) }");
    // C-observed stdout/stderr/exit (see file header comment).
    assert_eq!(out.status.code(), Some(0), "exit code");
    assert_eq!(
        out.stdout,
        b"exp-1000: [1]\nexp-746: [1]\n".to_vec(),
        "stdout mismatch (C prints 1 after errcheck's ERANGE replacement; Rust currently prints 0 silently)"
    );
    // C prefixes every warning with argv0 (verified against a.out: both
    // exp(-1000) and exp(-746) underflow, so two prefixed warnings).
    let mut want = want_err(b"exp result out of range\n source line number 1\n");
    want.extend_from_slice(&want_err(b"exp result out of range\n source line number 1\n"));
    assert_eq!(out.stderr, want, "stderr mismatch: C warns once per underflowing exp()");
}

// Known divergence 2/2: libm pow underflow (negative non-integral exponent
// path) - same errcheck mechanism.
#[test]
fn pow_underflow_matches_c() {
    let _ = TempDir::new("pow");
    let out = run_prog(b"BEGIN{ printf \"p2-1075: [%g]\\n\", 2^-1075.0; printf \"p10-400: [%g]\\n\", 10^-400.0 }");
    assert_eq!(out.status.code(), Some(0), "exit code");
    assert_eq!(
        out.stdout,
        b"p2-1075: [1]\np10-400: [1]\n".to_vec(),
        "stdout mismatch (C returns 1 after errcheck's ERANGE replacement; Rust currently prints 0 silently)"
    );
    let mut want = want_err(b"pow result out of range\n source line number 1\n");
    want.extend_from_slice(&want_err(b"pow result out of range\n source line number 1\n"));
    assert_eq!(out.stderr, want, "stderr mismatch: C warns once per underflowing pow()");
}

// Matching boundary (both binaries agree today - regression guard): exp(-745)
// is exactly the minimum subnormal; glibc does not raise ERANGE for the exact
// result, so C returns the denormal silently, exactly like Rust.
#[test]
fn exp_exact_denormal_boundary_matches_c() {
    let out = run_prog(b"BEGIN{ printf \"exp-745: [%g]\\n\", exp(-745) }");
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(out.stdout, b"exp-745: [4.94066e-324]\n".to_vec());
    assert_eq!(out.stderr, Vec::<u8>::new());
}

// Matching boundary: 2^-1074 is exactly the minimum subnormal (no ERANGE).
#[test]
fn pow_exact_denormal_boundary_matches_c() {
    let out = run_prog(b"BEGIN{ printf \"p2-1074: [%g]\\n\", 2^-1074.0 }");
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(out.stdout, b"p2-1074: [4.94066e-324]\n".to_vec());
    assert_eq!(out.stderr, Vec::<u8>::new());
}

// Sanity helper referenced by failure messages above.
#[allow(dead_code)]
fn _show(o: &Output) -> String {
    format!(
        "exit={:?}\nstdout: {}\nstderr: {}",
        o.status.code(),
        esc(&o.stdout),
        esc(&o.stderr)
    )
}
