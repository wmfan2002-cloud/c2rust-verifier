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
fn pf01_printf_matrix() {
    // C-verified command: awk BEGIN{\n  printf "%%d: [%d] [%5d] [%-5d] [%05d] [%+d] [% d]\n", 42, 42, 42, 42, 42, 42;\n  printf "%%d neg: [%d] [%5d] [%-5d] [%05d]\n", -42, -42, -42, -42;\n  printf "%%u: [%u] [%10u] [%-10u] [%010u]\n", 42, 42, 42, 42;\n  printf "%%x: [%x] [%X] [%#x] [%#X] [%08x]\n", 3735928559, 3735928559, 3735928559, 3735928559, 48879;\n  printf "%%o: [%o] [%#o] [%010o]\n", 8, 8, 64;\n  printf "%%f: [%f] [%.2f] [%10.3f] [%-10.3f] [%010.3f] [%+f] [% f]\n", 3.14159, 3.14159, 3.14159, 3.14159, 3.14159, 3.14159, 3.14159;\n  printf "%%e: [%e] [%.2e] [%15.3e] [%-15.3e] [%E]\n", 12345.678, 12345.678, 12345.678, 12345.678, 12345.678;\n  printf "%%g: [%g] [%.3g] [%15.4g] [%-15.4g] [%g] [%g]\n", 0.000012345, 12345.678, 12345.678, 12345.678, 1e6, 0.0001;\n  printf "%%g big: [%g] [%g] [%g]\n", 1e10, 123456789, 0.1;\n  printf "%%c: [%c] [%c] [%3c]\n", 65, 66, 67;\n  printf "%%s: [%s] [%10s] [%-10s] [%.3s] [%10.3s]\n", "abc", "abc", "abc", "abcdef", "abcdef";\n  printf "num as s: [%s]\n", 42;\n  printf "star: [%*d] [%.*f]\n", 8, 42, 3, 3.14159;\n  printf "mixed: %d %s %f %c %x\n", 1, "two", 3.5, 90, 255;\n}   (C exit 0)
    // width/precision/flags matrix for %d %u %x %o %f %e %g %c %s
    let dir = TempDir::new("pf01_printf_matrix");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  printf \x22%%d: [%d] [%5d] [%-5d] [%05d] [%+d] [% d]\x5cn\x22, 42, 42, 42, 42, 42, 42;\x0a  printf \x22%%d neg: [%d] [%5d] [%-5d] [%05d]\x5cn\x22, -42, -42, -42, -42;\x0a  printf \x22%%u: [%u] [%10u] [%-10u] [%010u]\x5cn\x22, 42, 42, 42, 42;\x0a  printf \x22%%x: [%x] [%X] [%#x] [%#X] [%08x]\x5cn\x22, 3735928559, 3735928559, 3735928559, 3735928559, 48879;\x0a  printf \x22%%o: [%o] [%#o] [%010o]\x5cn\x22, 8, 8, 64;\x0a  printf \x22%%f: [%f] [%.2f] [%10.3f] [%-10.3f] [%010.3f] [%+f] [% f]\x5cn\x22, 3.14159, 3.14159, 3.14159, 3.14159, 3.14159, 3.14159, 3.14159;\x0a  printf \x22%%e: [%e] [%.2e] [%15.3e] [%-15.3e] [%E]\x5cn\x22, 12345.678, 12345.678, 12345.678, 12345.678, 12345.678;\x0a  printf \x22%%g: [%g] [%.3g] [%15.4g] [%-15.4g] [%g] [%g]\x5cn\x22, 0.000012345, 12345.678, 12345.678, 12345.678, 1e6, 0.0001;\x0a  printf \x22%%g big: [%g] [%g] [%g]\x5cn\x22, 1e10, 123456789, 0.1;\x0a  printf \x22%%c: [%c] [%c] [%3c]\x5cn\x22, 65, 66, 67;\x0a  printf \x22%%s: [%s] [%10s] [%-10s] [%.3s] [%10.3s]\x5cn\x22, \x22abc\x22, \x22abc\x22, \x22abc\x22, \x22abcdef\x22, \x22abcdef\x22;\x0a  printf \x22num as s: [%s]\x5cn\x22, 42;\x0a  printf \x22star: [%*d] [%.*f]\x5cn\x22, 8, 42, 3, 3.14159;\x0a  printf \x22mixed: %d %s %f %c %x\x5cn\x22, 1, \x22two\x22, 3.5, 90, 255;\x0a}"], b"", None, None);
    assert_case("pf01_printf_matrix", 0, b"%d: [42] [   42] [42   ] [00042] [+42] [ 42]\x0a%d neg: [-42] [  -42] [-42  ] [-0042]\x0a%u: [42] [        42] [42        ] [0000000042]\x0a%x: [deadbeef] [DEADBEEF] [0xdeadbeef] [0XDEADBEEF] [0000beef]\x0a%o: [10] [010] [0000000100]\x0a%f: [3.141590] [3.14] [     3.142] [3.142     ] [000003.142] [+3.141590] [ 3.141590]\x0a%e: [1.234568e+04] [1.23e+04] [      1.235e+04] [1.235e+04      ] [1.234568E+04]\x0a%g: [1.2345e-05] [1.23e+04] [      1.235e+04] [1.235e+04      ] [1e+06] [0.0001]\x0a%g big: [1e+10] [1.23457e+08] [0.1]\x0a%c: [A] [B] [  C]\x0a%s: [abc] [       abc] [abc       ] [abc] [       abc]\x0anum as s: [42]\x0astar: [      42] [3.142]\x0amixed: 1 two 3.500000 Z ff\x0a", &want_err, &out);
}

#[test]
fn pf02_nul_byte() {
    // C-verified command: awk BEGIN{ printf "pct0: "; printf "%c", 0; printf "|end\n" }   (C exit 0)
    // printf '%c', 0 emits a raw NUL byte - compare raw bytes, not strings
    let dir = TempDir::new("pf02_nul_byte");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ printf \x22pct0: \x22; printf \x22%c\x22, 0; printf \x22|end\x5cn\x22 }"], b"", None, None);
    assert_case("pf02_nul_byte", 0, b"pct0: \x00|end\x0a", &want_err, &out);
}

#[test]
fn pf03_num_to_string() {
    // C-verified command: awk BEGIN{\n  print "0.1 =", 0.1;\n  print "1e6 =", 1e6;\n  print "1/3 =", 1/3;\n  print "neg0 =", -0.0;\n  print "0 =", 0, "-0 =", -0;\n  print "1e20 =", 1e20, " 1e-20 =", 1e-20;\n  print "big =", 123456789012345678901234567890;\n  print "mix =", 1 " " 2, "x" 3;\n  print "sum0.1 =", 0.1+0.2;\n  print "2^31 =", 2^31, " 2^53 =", 2^53, " 2^63 =", 2^63;\n  CONVFMT="%.2f"; print "convfmt:", 1/3, 100.0, 42;\n  CONVFMT="%d"; print "convfmt d:", 3.7;\n  OFMT="%.3e"; print "ofmt:", 1/3, "then", 2.5;\n  OFMT="%.2f"; print "ofmt2:", 1234.5678;\n  CONVFMT="%.6g"; print "convfmt g:", 0.1;\n}   (C exit 0)
    // number->string conversions under default %.6g CONVFMT and overridden CONVFMT/OFMT
    let dir = TempDir::new("pf03_num_to_string");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  print \x220.1 =\x22, 0.1;\x0a  print \x221e6 =\x22, 1e6;\x0a  print \x221/3 =\x22, 1/3;\x0a  print \x22neg0 =\x22, -0.0;\x0a  print \x220 =\x22, 0, \x22-0 =\x22, -0;\x0a  print \x221e20 =\x22, 1e20, \x22 1e-20 =\x22, 1e-20;\x0a  print \x22big =\x22, 123456789012345678901234567890;\x0a  print \x22mix =\x22, 1 \x22 \x22 2, \x22x\x22 3;\x0a  print \x22sum0.1 =\x22, 0.1+0.2;\x0a  print \x222^31 =\x22, 2^31, \x22 2^53 =\x22, 2^53, \x22 2^63 =\x22, 2^63;\x0a  CONVFMT=\x22%.2f\x22; print \x22convfmt:\x22, 1/3, 100.0, 42;\x0a  CONVFMT=\x22%d\x22; print \x22convfmt d:\x22, 3.7;\x0a  OFMT=\x22%.3e\x22; print \x22ofmt:\x22, 1/3, \x22then\x22, 2.5;\x0a  OFMT=\x22%.2f\x22; print \x22ofmt2:\x22, 1234.5678;\x0a  CONVFMT=\x22%.6g\x22; print \x22convfmt g:\x22, 0.1;\x0a}"], b"", None, None);
    assert_case("pf03_num_to_string", 0, b"0.1 = 0.1\x0a1e6 = 1000000\x0a1/3 = 0.333333\x0aneg0 = 0\x0a0 = 0 -0 = 0\x0a1e20 = 100000000000000000000  1e-20 = 1e-20\x0abig = 123456789012345677877719597056\x0amix = 1 2 x3\x0asum0.1 = 0.3\x0a2^31 = 2147483648  2^53 = 9007199254740992  2^63 = 9223372036854775808\x0aconvfmt: 0.333333 100 42\x0aconvfmt d: 3.7\x0aofmt: 3.333e-01 then 2.500e+00\x0aofmt2: 1234.57\x0aconvfmt g: 0.10\x0a", &want_err, &out);
}

#[test]
fn pf04_strtod_numbers() {
    // C-verified command: awk BEGIN{\n  print "1e-9999+0 =", "1e-9999"+0; print "abc+0 =", "abc"+0;\n  print "0x1p4+0 =", "0x1p4"+0; print "1.5e+0 =", "1.5e+0"+0;\n  print ".5 =", ".5"+0; print "5. =", "5."+0;\n  print "1e309 =", "1e309"+0; print "-inf?", "-1e9999"+0;\n  print " 1e-1 =", "1e-1"+0; print "empty+0 =", ""+0;\n  print "0x10+0 =", "0x10"+0; print "007+0=", "007"+0;\n  print "0x+0=", "0x"+0; print "  +0=", "  "+0;\n  print "1 2+0=", "1 2"+0; print "1e+0=", "1e+"+0;\n  print "0x1.8p1+0=", "0x1.8p1"+0;\n}   (C exit 0)
    // is_valid_number/strtod semantics: ERANGE under/overflow -> 0, unsigned hex rejected, leading/trailing junk rules
    let dir = TempDir::new("pf04_strtod_numbers");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  print \x221e-9999+0 =\x22, \x221e-9999\x22+0; print \x22abc+0 =\x22, \x22abc\x22+0;\x0a  print \x220x1p4+0 =\x22, \x220x1p4\x22+0; print \x221.5e+0 =\x22, \x221.5e+0\x22+0;\x0a  print \x22.5 =\x22, \x22.5\x22+0; print \x225. =\x22, \x225.\x22+0;\x0a  print \x221e309 =\x22, \x221e309\x22+0; print \x22-inf?\x22, \x22-1e9999\x22+0;\x0a  print \x22 1e-1 =\x22, \x221e-1\x22+0; print \x22empty+0 =\x22, \x22\x22+0;\x0a  print \x220x10+0 =\x22, \x220x10\x22+0; print \x22007+0=\x22, \x22007\x22+0;\x0a  print \x220x+0=\x22, \x220x\x22+0; print \x22  +0=\x22, \x22  \x22+0;\x0a  print \x221 2+0=\x22, \x221 2\x22+0; print \x221e+0=\x22, \x221e+\x22+0;\x0a  print \x220x1.8p1+0=\x22, \x220x1.8p1\x22+0;\x0a}"], b"", None, None);
    assert_case("pf04_strtod_numbers", 0, b"1e-9999+0 = 0\x0aabc+0 = 0\x0a0x1p4+0 = 0\x0a1.5e+0 = 1.5\x0a.5 = 0.5\x0a5. = 5\x0a1e309 = 0\x0a-inf? 0\x0a 1e-1 = 0.1\x0aempty+0 = 0\x0a0x10+0 = 0\x0a007+0= 7\x0a0x+0= 0\x0a  +0= 0\x0a1 2+0= 1\x0a1e+0= 1\x0a0x1.8p1+0= 0\x0a", &want_err, &out);
}

#[test]
fn pf05_signed_hex_nanlit() {
    // C-verified command: awk BEGIN{\n  print "signed hex:", "-0x1p3"+0, "+0x10"+0;\n  print "sci:", "1e2"+0, "1.5e-3"+0, "0.5e+2"+0;\n  print "spaces:", "  42  "+0, "   "+0;\n  print "nanlit:", "nan"+0, "NaN"+0, "+inf"+0, "-inf"+0, "infinity"+0, "inf"+0;\n}   (C exit 0)
    // spelled +/-nan +/-inf signed literals parse; bare nan/inf do not
    let dir = TempDir::new("pf05_signed_hex_nanlit");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  print \x22signed hex:\x22, \x22-0x1p3\x22+0, \x22+0x10\x22+0;\x0a  print \x22sci:\x22, \x221e2\x22+0, \x221.5e-3\x22+0, \x220.5e+2\x22+0;\x0a  print \x22spaces:\x22, \x22  42  \x22+0, \x22   \x22+0;\x0a  print \x22nanlit:\x22, \x22nan\x22+0, \x22NaN\x22+0, \x22+inf\x22+0, \x22-inf\x22+0, \x22infinity\x22+0, \x22inf\x22+0;\x0a}"], b"", None, None);
    assert_case("pf05_signed_hex_nanlit", 0, b"signed hex: -8 16\x0asci: 100 0.0015 50\x0aspaces: 42 0\x0ananlit: 0 0 +inf -inf 0 0\x0a", &want_err, &out);
}

#[test]
fn pf06_int_casts() {
    // C-verified command: awk BEGIN{\n  printf "u1e300=[%u]\n", 1e300;\n  printf "u2e63=[%u]\n", 2^63;\n  printf "u-1=[%u]\n", -1;\n  printf "d-big=[%d]\n", 2^63;\n  printf "d-neg-big=[%d]\n", -(2^63);\n  printf "d-1e300=[%d]\n", 1e300;\n  printf "x-beef=[%x]\n", 48879;\n}   (C exit 0)
    // x86-64 cvttsd2si/cvttsd2usi cast semantics of %u/%d for out-of-range doubles
    let dir = TempDir::new("pf06_int_casts");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  printf \x22u1e300=[%u]\x5cn\x22, 1e300;\x0a  printf \x22u2e63=[%u]\x5cn\x22, 2^63;\x0a  printf \x22u-1=[%u]\x5cn\x22, -1;\x0a  printf \x22d-big=[%d]\x5cn\x22, 2^63;\x0a  printf \x22d-neg-big=[%d]\x5cn\x22, -(2^63);\x0a  printf \x22d-1e300=[%d]\x5cn\x22, 1e300;\x0a  printf \x22x-beef=[%x]\x5cn\x22, 48879;\x0a}"], b"", None, None);
    assert_case("pf06_int_casts", 0, b"u1e300=[0]\x0au2e63=[9223372036854775808]\x0au-1=[18446744073709551615]\x0ad-big=[-9223372036854775808]\x0ad-neg-big=[-9223372036854775808]\x0ad-1e300=[-9223372036854775808]\x0ax-beef=[beef]\x0a", &want_err, &out);
}

#[test]
fn pf07_printf_coerce() {
    // C-verified command: awk BEGIN{\n  printf "%s|%s\n", 42, 3.5;\n  printf "%d|%g\n", "12ab", "3.5x";\n  printf "extra:%d\n", 1, 2, 3;\n  printf "round: %.0f %.0f %.0f %.0f %.0f\n", 2.5, 3.5, -2.5, 0.5, 1.5;\n}   (C exit 0)
    // printf arg coercion (string<->number) and round-half-even %.0f
    let dir = TempDir::new("pf07_printf_coerce");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  printf \x22%s|%s\x5cn\x22, 42, 3.5;\x0a  printf \x22%d|%g\x5cn\x22, \x2212ab\x22, \x223.5x\x22;\x0a  printf \x22extra:%d\x5cn\x22, 1, 2, 3;\x0a  printf \x22round: %.0f %.0f %.0f %.0f %.0f\x5cn\x22, 2.5, 3.5, -2.5, 0.5, 1.5;\x0a}"], b"", None, None);
    assert_case("pf07_printf_coerce", 0, b"42|3.5\x0a12|3.5\x0aextra:1\x0around: 2 4 -2 0 2\x0a", &want_err, &out);
}