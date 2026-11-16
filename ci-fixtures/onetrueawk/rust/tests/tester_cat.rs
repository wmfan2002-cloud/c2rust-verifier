// Durable integration tests for the `awk` binary (crate `awk`) covering the
// semantics of unit 994f5f0c289bac7791be212a1e5aae9ff4c6cc06 ("adjbuf minlen
// error in cat, resulting in NULL pbuf. use-after-free issue with tempfree(x)",
// run.c only).  The unit's only changed C function is the string-concatenation
// primitive `cat(Node **a, int q)` (C run.c:1191-1218):
//
//     x = execute(a[0]);
//     n1 = strlen(getsval(x));
//     adjbuf(&s, &ssz, n1 + 1, recsize, 0, "cat1");   // was minlen n1
//     memcpy(s, x->sval, n1);
//     tempfree(x);                                     // moved up: was after
//     y = execute(a[1]);                               //   execute(a[1])
//     n2 = strlen(getsval(y));
//     adjbuf(&s, &ssz, n1 + n2 + 1, recsize, 0, "cat2");
//     memcpy(s + n1, y->sval, n2);
//     s[n1 + n2] = '\0';
//     tempfree(y);
//     z = gettemp();
//
// Two deltas vs the parent 30791e0f: (1) the first adjbuf minlen is now
// n1 + 1 — with an empty left operand the old minlen n1 (=0) made adjbuf a
// no-op, leaving s == NULL for the terminator/append writes (NULL pbuf); (2)
// tempfree(x) now runs right after x's bytes are copied, BEFORE execute(a[1])
// runs — a[1]'s evaluation can recycle x's temp cell (use-after-free).  The
// Rust mirror makes the same two edits at src/run.rs `cat` (run.rs:1899-1925):
// `Vec::with_capacity(n1 + 1)` for the first buffer and `tempfree(&x)` before
// `execute_node(&args[1])`.
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view — commit 994f5f0, awk version
// 20220830 (verified with --version), /tmp/chorus/awk-cat-ref/a.out, built
// 2026-09-04 from the C worktree
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view whose HEAD is
// exactly this commit — on the identical program text (program passed as the
// single argv argument, exactly as these tests invoke the mirror): stdout,
// stderr and exit code match byte-for-byte for every case below (LC_ALL=C,
// empty scratch dir, exit 0 everywhere, empty stderr everywhere).  argv0 never
// appears in these outputs, so no %BIN% substitution is needed.
//
// Cases target this unit's semantics — concatenation edge cases around the
// NULL-buffer and early-tempfree paths:
//   cc01  both operands empty (n1 == 0 AND n2 == 0 — the NULL-pbuf shape)
//   cc02  number -> string coercion on both sides inside a concat chain
//   cc03  temp-result left operand + function-call/nested-concat right
//         operand (early-tempfree release order through interpreter
//         temporaries; user-fn side effect proving the left side was
//         captured before the right side executed)
//   cc04  long concatenations crossing the recsize quantum (8192): lengths
//         8192, 16384 and 24573 force the second adjbuf reallocation path
//   cc05  concat chain in a hot loop (50000 iters) — temp-pool health probe
//         (no "tempcell list is curdled" FATAL, exit 0)
//   cc06  field/record concat incl. $0 rebuild and a record read from stdin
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
            "chorus-awk-cc-{}-{}-{}",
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

#[test]
fn cc01_empty_operands() {
    // C-verified command: awk 'BEGIN { print "" "" ; print "[" "" "]" }'   (C exit 0)
    // both concat operands empty: n1 == 0 AND n2 == 0.  With the old first-adjbuf
    // minlen n1 the first adjbuf was a no-op for an empty left operand and s could
    // stay NULL; the fixed minlen n1 + 1 allocates up front.  print of the empty
    // concat result is a blank line; "[" "" "]" proves the result is exactly "".
    let dir = TempDir::new("cc01_empty_operands");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { print \x22\x22 \x22\x22 ; print \x22[\x22 \x22\x22 \x22]\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("cc01_empty_operands", 0, b"\x0a[]\x0a", b"", &out);
}

#[test]
fn cc02_number_coercion_in_concat() {
    // C-verified command: awk 'BEGIN { print 1.5 "x" 2 "y" ; print 3 "a" }'   (C exit 0)
    // numeric operands inside a concat chain are stringified with CONVFMT
    // (%.6g): 1.5 -> "1.5", 2 -> "2", 3 -> "3"; left/right coercion both sides.
    let dir = TempDir::new("cc02_number_coercion");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { print 1.5 \x22x\x22 2 \x22y\x22 ; print 3 \x22a\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("cc02_number_coercion", 0, b"1.5x2y\x0a3a\x0a", b"", &out);
}

#[test]
fn cc03_temp_left_operand_function_right_operand() {
    // C-verified commands:
    //   awk 'BEGIN { print substr("abcdef",2,3) substr("xy",1) (1 2) }'        (C exit 0)
    //   awk 'function f(){v="zz"; return "Q"} BEGIN { v="aa"; print v f() }'   (C exit 0)
    // (a) left operand is a recycled TEMP (substr result) and the right operand
    // is a nested function-call/nested-concat chain — drives the
    // tempfree(x)-before-execute(a[1]) release order through interpreter
    // temporaries.  (b) the right operand is a user function with a side effect
    // on the variable the left operand reads: output must be aaQ, proving the
    // left side's bytes were captured before the right side executed (with the
    // pre-fix C order, a[1]'s evaluation could recycle/clobber x's cell).
    let dir = TempDir::new("cc03_temp_left");
    let out_a = run_awk(
        dir.path(),
        &[b"BEGIN { print substr(\x22abcdef\x22,2,3) substr(\x22xy\x22,1) (1 2) }"],
        b"",
        None,
        None,
    );
    assert_case("cc03a", 0, b"bcdxy12\x0a", b"", &out_a);
    let out_b = run_awk(
        dir.path(),
        &[b"function f(){v=\x22zz\x22; return \x22Q\x22} BEGIN { v=\x22aa\x22; print v f() }"],
        b"",
        None,
        None,
    );
    assert_case("cc03b", 0, b"aaQ\x0a", b"", &out_b);
}

#[test]
fn cc04_long_concat_crossing_recsize() {
    // C-verified command: awk 'BEGIN { a = sprintf("%8190s", ""); s = a "xx";
    // print "len1=" length(s); ... }'   (C exit 0)
    // concatenations whose total length crosses the recsize quantum (8192):
    // len1 = 8192 (8190 spaces + "xx": second adjbuf needs n1+n2+1 = 8193 >
    // 8192, forcing the reallocation path), len2 = 16384 (s s), len3 = 16381
    // (sprintf %16380s + "y"), len4 = 24573 (s u: n1+n2+1 = 24574).  substr
    // probes pin the exact content around each boundary.
    let dir = TempDir::new("cc04_long_concat");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a = sprintf(\x22%8190s\x22, \x22\x22); s = a \x22xx\x22; print \x22len1=\x22 length(s); print \x22h1=[\x22 substr(s,1,3) \x22]\x22; print \x22t1=[\x22 substr(s,8189,4) \x22]\x22; t = s s; print \x22len2=\x22 length(t); print \x22m1=[\x22 substr(t,8189,6) \x22]\x22; u = sprintf(\x22%16380s\x22, \x22\x22) \x22y\x22; print \x22len3=\x22 length(u); print \x22t2=[\x22 substr(u,16379,3) \x22]\x22; w = s u; print \x22len4=\x22 length(w) }"],
        b"",
        None,
        None,
    );
    assert_case(
        "cc04_long_concat",
        0,
        b"len1=8192\x0ah1=[   ]\x0at1=[  xx]\x0alen2=16384\x0am1=[  xx  ]\x0alen3=16381\x0at2=[  y]\x0alen4=24573\x0a",
        b"",
        &out,
    );
}

#[test]
fn cc05_concat_hot_loop_pool_health() {
    // C-verified command: awk 'BEGIN { for (i=0;i<50000;i++) { x = "a" "b" i }
    // print "final=" x }'   (C exit 0)
    // 50000 iterations of a concat chain feeding an assignment: temps are
    // recycled through gettemp/tempfree at a high rate; a corrupted free list
    // would FATAL "tempcell list is curdled" on stderr.  Empty stderr + exit 0
    // pin pool health; "final=ab49999" pins the accumulated value.
    let dir = TempDir::new("cc05_hot_loop");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { for (i=0;i<50000;i++) { x = \x22a\x22 \x22b\x22 i } print \x22final=\x22 x }"],
        b"",
        None,
        None,
    );
    assert_case("cc05_hot_loop", 0, b"final=ab49999\x0a", b"", &out);
}

#[test]
fn cc06_field_record_concat() {
    // C-verified commands:
    //   awk 'BEGIN { $0="a b c"; print $1 $2 $3 }'   (C exit 0)
    //   awk '{ print $1 $2 }' with stdin "x y\n"     (C exit 0)
    // (a) concat over field cells after a $0 rebuild; (b) fields from a record
    // read from stdin, concatenated in a per-record action.
    let dir = TempDir::new("cc06_fields");
    let out_a = run_awk(
        dir.path(),
        &[b"BEGIN { $0=\x22a b c\x22; print $1 $2 $3 }"],
        b"",
        None,
        None,
    );
    assert_case("cc06a", 0, b"abc\x0a", b"", &out_a);
    let out_b = run_awk(dir.path(), &[b"{ print $1 $2 }"], b"x y\x0a", None, None);
    assert_case("cc06b", 0, b"xy\x0a", b"", &out_b);
}
