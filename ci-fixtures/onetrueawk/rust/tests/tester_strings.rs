// Durable integration tests for the `awk` binary (crate `awk`).
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit 240201426090,
// "version 20220303", /tmp/chorus/awkbuild/a.out, built 2026-09-04) on the
// identical input.  The generator diffed the Rust binary against those C
// bytes: stdout, stderr, exit code and output files must match byte-for-byte.
// argv0 appears only in messages; C output was captured with the binary path
// normalized to %BIN% and the tests substitute the real path at runtime.
// st02 was re-captured and st04/st05 were captured at THIS commit
// (5e49ea4d1f71, "Limit \x to two following characters", main.c:25 ->
// "version 20221215") from the reference binary /tmp/chorus/cbuild/a.out,
// invoked with argv[0]=awk under LC_ALL=C; the Rust binary reproduced every
// stdout/stderr byte and exit code identically.
// st04/st05/st06 were RE-captured at commit 583e89479f9b (Nov 23 2023,
// "Merge branch 'master' into improve-gototab", Issue #169's \x push-back
// fix; main.c:25 -> "version 20231123") from the reference binary
// /tmp/chorus/awkbuild-583e894/a.out under LC_ALL=C, and st07/st08 were
// added at the same commit; the Rust binary reproduces every stdout/stderr
// byte and exit code identically on all of them.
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
fn st01_string_fns() {
    // C-verified command: awk BEGIN{\n  print "index:", index("hello world", "world"), index("hello", "x"), index("hello", "");\n  print "length:", length("hello"), length(""), length("a b");\n  print "substr:", substr("hello world", 7), substr("hello world", 7, 5), substr("hello", 3, 2), substr("hello", 1, 0), substr("hello", 0, 3), substr("hello", -1, 2), substr("hello", 99);\n  print "tolower:", tolower("AbC XYZ"), "toupper:", toupper("aBc xyz");\n  print "sprintf:", sprintf("[%s]%d", "x", 5), sprintf("%c", 65);\n  print "esc:", "a\tb\nc", "\\";\n  print "sq:","dont", "quot";\n}   (C exit 0)
    // substr/sprintf/index/length/tolower/toupper incl. 0/negative/absent start & length edge cases
    let dir = TempDir::new("st01_string_fns");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  print \x22index:\x22, index(\x22hello world\x22, \x22world\x22), index(\x22hello\x22, \x22x\x22), index(\x22hello\x22, \x22\x22);\x0a  print \x22length:\x22, length(\x22hello\x22), length(\x22\x22), length(\x22a b\x22);\x0a  print \x22substr:\x22, substr(\x22hello world\x22, 7), substr(\x22hello world\x22, 7, 5), substr(\x22hello\x22, 3, 2), substr(\x22hello\x22, 1, 0), substr(\x22hello\x22, 0, 3), substr(\x22hello\x22, -1, 2), substr(\x22hello\x22, 99);\x0a  print \x22tolower:\x22, tolower(\x22AbC XYZ\x22), \x22toupper:\x22, toupper(\x22aBc xyz\x22);\x0a  print \x22sprintf:\x22, sprintf(\x22[%s]%d\x22, \x22x\x22, 5), sprintf(\x22%c\x22, 65);\x0a  print \x22esc:\x22, \x22a\x5ctb\x5cnc\x22, \x22\x5c\x5c\x22;\x0a  print \x22sq:\x22,\x22dont\x22, \x22quot\x22;\x0a}"], b"", None, None);
    assert_case("st01_string_fns", 0, b"index: 7 0 1\x0alength: 5 0 3\x0asubstr: world world ll  hel he \x0atolower: abc xyz toupper: ABC XYZ\x0asprintf: [x]5 A\x0aesc: a\x09b\x0ac \x5c\x0asq: dont quot\x0a", &want_err, &out);
}

#[test]
fn st02_escapes() {
    // C-verified command: awk BEGIN{\n  printf "hex41: [\x41]\n";\n  printf "hex412: [\x412]\n";\n  printf "nul: a\0b"; printf "end\n";\n  printf "oct: [\101\102]\n";\n  print "len a\0b =", length("a\0b");\n  print "uni: caf\xc3\xa9";\n}   (C exit 0)
    // string escapes: \x41 -> 'A'; \x takes at most TWO hex digits
    // (commit 5e49ea4d "Limit \x to two following characters") so \x412
    // is \x41 = 'A' followed by the literal '2' — the pre-20221215
    // greedy scan truncated 0x412 mod 256 to 0x12; \0 NUL byte (strlen
    // semantics -> length 1); raw 8-bit bytes pass through
    let dir = TempDir::new("st02_escapes");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  printf \x22hex41: [\x5cx41]\x5cn\x22;\x0a  printf \x22hex412: [\x5cx412]\x5cn\x22;\x0a  printf \x22nul: a\x5c0b\x22; printf \x22end\x5cn\x22;\x0a  printf \x22oct: [\x5c101\x5c102]\x5cn\x22;\x0a  print \x22len a\x5c0b =\x22, length(\x22a\x5c0b\x22);\x0a  print \x22uni: caf\x5cxc3\x5cxa9\x22;\x0a}"], b"", None, None);
    assert_case("st02_escapes", 0, b"hex41: [A]\x0ahex412: [A2]\x0anul: aend\x0aoct: [AB]\x0alen a 1\x0auni: caf\xc3\xa9\x0a", &want_err, &out);
}

#[test]
fn st04_hex_cap_quirks() {
    // C-verified command: awk BEGIN{\n  printf "xre: [%s]\n", "\x";\n  printf "xz: [%s]\n", "\xz";\n  printf "xG: [%s]\n", "\xG";\n  printf "push: [%s]\n", "\x1z";\n  printf "gpush: [%s]\n", "\xfg";\n  printf "zero: [%s]\n", "\x00";\n  printf "ff: [%s]\n", "\xff";\n  printf "abC: [%s]\n", "\xAbC";\n  printf "J1: [%s]\n", "\x4A1";\n  printf "cap: [%s]\n", "\x100000000";\n  printf "x0: [%s]\n", "\x0";\n}   (C exit 0)
    // \x hex escape semantics at 583e8947 (lex.c:420-448; commit 5e49ea4d
    // "Limit \x to two following characters", Dec 15 2022, plus the
    // Nov-23-2023 Issue-#169 push-back fix), verified byte-for-byte
    // against the C reference built from this unit's C view
    // (/tmp/chorus/awkbuild-583e894/a.out, invoked with argv[0]=awk
    // under LC_ALL=C): if the character after \x is not a hex digit the
    // 'x' itself is pushed back and re-read as a plain literal (xre:
    // "\x" -> "x", xz: "\xz" -> "xz", xG: "\xG" -> "xG"); otherwise at
    // most two hex digits are consumed and the byte is emitted whenever
    // at least ONE digit was read — a non-hex stopper found after a
    // digit is pushed back and re-read (push: "\x1z" -> 0x01 + 'z',
    // gpush: "\xfg" -> 0x0f + 'g'), a NUL byte truncates the literal
    // (zero: "\x00" -> "", x0: "\x0" -> ""), \xff is the full two-digit
    // range, mixed case works (\xAbC -> 0xab + literal 'C'), and extra
    // hex-looking text stays literal (\x4A1 -> "J1", \x100000000 ->
    // 0x10 + "0000000").
    let dir = TempDir::new("st04_hex_cap_quirks");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  printf \x22xre: [%s]\x5cn\x22, \x22\x5cx\x22;\x0a  printf \x22xz: [%s]\x5cn\x22, \x22\x5cxz\x22;\x0a  printf \x22xG: [%s]\x5cn\x22, \x22\x5cxG\x22;\x0a  printf \x22push: [%s]\x5cn\x22, \x22\x5cx1z\x22;\x0a  printf \x22gpush: [%s]\x5cn\x22, \x22\x5cxfg\x22;\x0a  printf \x22zero: [%s]\x5cn\x22, \x22\x5cx00\x22;\x0a  printf \x22ff: [%s]\x5cn\x22, \x22\x5cxff\x22;\x0a  printf \x22abC: [%s]\x5cn\x22, \x22\x5cxAbC\x22;\x0a  printf \x22J1: [%s]\x5cn\x22, \x22\x5cx4A1\x22;\x0a  printf \x22cap: [%s]\x5cn\x22, \x22\x5cx100000000\x22;\x0a  printf \x22x0: [%s]\x5cn\x22, \x22\x5cx0\x22;\x0a}\x0a"], b"", None, None);
    assert_case("st04_hex_cap_quirks", 0, b"xre: [x]\x0axz: [xz]\x0axG: [xG]\x0apush: [\x01z]\x0agpush: [\x0fg]\x0azero: []\x0aff: [\xff]\x0aabC: [\xabC]\x0aJ1: [J1]\x0acap: [\x100000000]\x0ax0: []\x0a", &want_err, &out);
}

#[test]
fn st05_hex_no_swallow_quote() {
    // C-verified command: awk 'BEGIN{ x = "\xF" }'   (C exit 0)
    // Nov-23-2023 Issue-#169 fix (lex.c:420-448): after ONE hex digit
    // ('F') is read, iteration 2's input() sees the closing quote, a
    // non-hex stopper, and PUSHES IT BACK (unput, lex.c:441) — the byte
    // 0x0f is emitted (if (i), lex.c:445) and the quote is re-read to
    // terminate the literal, so the program parses cleanly.  (Pre-fix C
    // read the quote as the stopping char with n = 0x0f != 0, did NOT
    // push it back, ran the string on to the newline and died with
    // "non-terminated string ... giving up", exit 2.)  stdout/stderr
    // empty, exit 0 — captured from the C reference built at 583e8947
    // (/tmp/chorus/awkbuild-583e894/a.out) under LC_ALL=C.
    let dir = TempDir::new("st05_hex_no_swallow_quote");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ x = \x22\x5cxF\x22 }\x0a"], b"", None, None);
    assert_case("st05_hex_no_swallow_quote", 0, b"", &want_err, &out);
}

#[test]
fn st06_hex_oct_tmisc_regression() {
    // C-verified command: the escape-sequence commands commit 583e8947
    // appended to testdir/T.misc ("Check handling of octal (\OOO) and
    // hex (\xHH) esc. seqs. in strings."), fused into one program
    // (C exit 0).  Covers the Issue-#169 fixes: "\x000A" stores a NUL
    // (print sees "hello"); "\x0A" is a newline byte; "\xGOO" re-reads
    // the 'x' as a literal; "\x0A0A" is newline + literal "0A"; and
    // "\888" is an unknown escape (default arm) so '8' stays literal.
    // stdout captured from the C reference at 583e8947
    // (/tmp/chorus/awkbuild-583e894/a.out, LC_ALL=C):
    //   print "hello\888"   -> "hello888" ('8' is not an octal escape)
    //   print "hello\x000A" -> "hello" (NUL truncates; was "hello0A"
    //   pre-fix, when the second '0' was pushed back)
    //   printf "hello\x0A"  -> "hello\n"
    //   print "hello\xGOO"  -> "helloxGOO" (the 'x' is re-read as a
    //   literal; pre-fix "helloGOO", 'x' silently dropped)
    //   print "hello\x0A0A" -> "hello" + \n + literal "0A" (both hex
    //   digits consumed, no stopper — unchanged by the fix)
    let dir = TempDir::new("st06_hex_oct_tmisc_regression");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN {\x0a  print \x22hello\x5c888\x22\x0a  print \x22hello\x5cx000A\x22\x0a  printf \x22hello\x5cx0A\x22\x0a  print \x22hello\x5cxGOO\x22\x0a  print \x22hello\x5cx0A0A\x22\x0a}\x0a"], b"", None, None);
    assert_case("st06_hex_oct_tmisc_regression", 0, b"hello888\x0ahello\x0ahello\x0ahelloxGOO\x0ahello\x0a0A\x0a", &want_err, &out);
}

#[test]
fn st07_x_escape_eof_and_literal_rescan() {
    // C-verified commands (C at 583e8947, LC_ALL=C, byte-for-byte incl.
    // stderr; %BIN% = the awk binary path):
    //   (a) program bytes 'BEGIN { print "\x' + EOF          -> exit 2
    //   (b) program bytes 'BEGIN { print "\x1z' + newline    -> exit 2
    // EOF/newline corners of the Issue-#169 hex arm (lex.c:420-448):
    //   (a) the char after \x is EOF — peek() (lex.c:424) sees a non-hex
    //   char, so the 'x' is pushed back and re-read as a plain literal;
    //   the string then runs into EOF unterminated, and the error preview
    //   (%.10s of the buffer) shows the re-read 'x'.
    //   (b) one digit ('1') is consumed, the 'z' stopper is pushed back
    //   and re-read as literal text (so the preview shows 0x01 'z'), then
    //   the newline terminates the literal — "non-terminated string" with
    //   the 0x01 byte visible in the preview.  Pre-fix C dropped the 'z'
    //   (no unput when n != 0), so the preview ended after the 0x01.
    // stderr was captured from /tmp/chorus/awkbuild-583e894/a.out; both
    // programs exit 2 with empty stdout.
    let dir = TempDir::new("st07_x_escape_eof");
    // (a) \x then EOF (no trailing newline in the program bytes)
    let want_err = subst_bin(b"%BIN%: non-terminated string x... at source line 1\x0a context is\x0a\x09BEGIN { print >>>  \x22x <<< \x0a%BIN%: giving up\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { print \x22\x5cx"], b"", None, None);
    assert_case("st07a_x_eof", 2, b"", &want_err, &out);
    // (b) digit then 'z' stopper then newline: 0x01 and re-read 'z' both
    // in the buffer preview.  When the unterminated string is stopped by a
    // NEWLINE inside the program text (this program's trailing \x0a), awk
    // reports the line-1 error with the multi-line context style, resumes,
    // hits EOF on line 2 and gives up there — the full stderr below was
    // captured from /tmp/chorus/awkbuild-583e894/a.out and matched by the
    // mirror byte-for-byte (both messages, both line numbers).  Pre-fix C
    // dropped the 'z' (no unput when n != 0), so the preview ended after
    // the 0x01.
    let want_err = subst_bin(b"%BIN%: non-terminated string \x01z... at source line 1\x0a context is\x0a\x09BEGIN { print \x22\x5cx1z >>> \x0a <<< \x0a%BIN%: non-terminated string \x01z... at source line 2\x0a%BIN%: giving up\x0a source line number 2\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN { print \x22\x5cx1z\x0a"], b"", None, None);
    assert_case("st07b_x1z_newline", 2, b"", &want_err, &out);
}

#[test]
fn st08_x_nul_truncates_printf_field() {
    // C-verified command: awk 'BEGIN { printf "<%s>\n", "a\x00b";
    // printf "<%s>\n", "\x000A0A" }'  (C at 583e8947 exit 0, stdout
    // "<a>\n<>\n", stderr empty — byte-for-byte).  printf-context pin of
    // the Issue-#169 NUL-storage semantics: "\x00" emits a NUL byte into
    // the literal (new if(i) test, lex.c:445 — the pre-fix code stored
    // nothing for n == 0), and %s output stops at the embedded NUL, so
    // text after the NUL ("b"; "0A0A" re-read as literal text after the
    // two consumed '0's) never reaches stdout.  Mirrors the st06 print-
    // context truncation with a different formatting path.
    let dir = TempDir::new("st08_x_nul_printf");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN { printf \x22<%s>\x5cn\x22, \x22a\x5cx00b\x22;\x0a  printf \x22<%s>\x5cn\x22, \x22\x5cx000A0A\x22;\x0a}\x0a"], b"", None, None);
    assert_case("st08_x_nul_printf", 0, b"<a>\x0a<>\x0a", &want_err, &out);
}

#[test]
fn st03_records_fields() {
    // C-verified command: awk BEGIN{\n  $0 = "the quick brown fox";\n  print NF, $1, $NF, $(NF-1);\n  print "sub in $0:", sub(/quick/, "slow", $0), $0;\n  n = split($0, w, " "); for (i = 1; i <= n; i++) printf "[%s]", w[i]; print "";\n}   (C exit 0)
    // NF/$n field access and sub() applied to $0
    let dir = TempDir::new("st03_records_fields");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{\x0a  $0 = \x22the quick brown fox\x22;\x0a  print NF, $1, $NF, $(NF-1);\x0a  print \x22sub in $0:\x22, sub(/quick/, \x22slow\x22, $0), $0;\x0a  n = split($0, w, \x22 \x22); for (i = 1; i <= n; i++) printf \x22[%s]\x22, w[i]; print \x22\x22;\x0a}"], b"", None, None);
    assert_case("st03_records_fields", 0, b"4 the fox brown\x0asub in $0: 1 the slow brown fox\x0a[the][slow][brown][fox]\x0a", &want_err, &out);
}