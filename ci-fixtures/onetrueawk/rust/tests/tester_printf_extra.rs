// Durable integration tests for the `awk` binary (crate `awk`) covering the
// semantics of unit 821c50235985 ("Stop leaking tempcells from extra arguments
// in format", run.c only): run.c's `format` surplus-argument tail (C
// run.c:974-977) now evaluates each leftover argument AND tempfrees the
// execute() result instead of dropping it:
//
//     for ( ; a; a = a->nnext) {		/* evaluate any remaining args */
//         x = execute(a);
//         tempfree(x);
//     }
//
// Pre-fix C leaked one tempcell per surplus arg per printf/sprintf/format()
// call (unbounded RSS growth; upstream repro `BEGIN { while (++i <= 100000)
// printf("%d", 1+2, 3+4, 5+6, 7+8, 9+0) > "/dev/null" }` grew ~20MB).  This
// is the exact analogue of the previous unit 4da7f69 (bltin surplus args); the
// Rust mirror in src/run.rs `format` (run.rs:1614-1625) mirrors the fix: the
// surplus loop now runs `let x = execute(Some(nd.clone())); tempfree(&x);`.
//
// The tempfree itself is a memory-accounting change: the mirror's cells are
// Rc-owned and `gettemp`/`tempfree` (run.rs:286-326) recycle a pool of CTEMP
// cells (missing tempfree would silently deallocate the cell instead of
// recycling it — not directly observable on stdout/stderr, and there is no
// RSS growth in Rust either way), so these tests pin every *observable*
// semantic this code owns: every surplus argument is still evaluated for side
// effects (left to right), the conversion results and format output are
// unaffected, sprintf (awksprintf path) shares the same tail, the '*' width
// arg consumption still leaves later extras to the surplus loop, non-temp
// surplus cells (CVAR/CCON) pass through tempfree's istemp gate untouched,
// and the pool stays healthy under heavy surplus-tempfree load
// (split/length/printf afterwards behave correctly; no "tempcell list is
// curdled" FATAL; exit 0).
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit 821c50235985, "Stop
// leaking tempcells from extra arguments in format", /tmp/chorus/awk-fmt-ref/
// a.out, built 2026-09-04 from the C worktree
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view whose HEAD is
// exactly this commit) on the identical program text (program passed as the
// single argv argument, exactly as these tests invoke the mirror): stdout,
// stderr and exit code match byte-for-byte for every case below (LC_ALL=C,
// empty scratch dir, exit 0 everywhere, empty stderr everywhere — printf does
// not warn about surplus args, unlike bltin).  argv0 never appears in these
// outputs; subst_bin is kept for harness symmetry with tester_bltin.rs.
// pe13's file output "out.txt" bytes were also captured from the C run.
// Memory fix sanity-checked on the C side with /usr/bin/time -v at 200000
// calls of the pe13 loop shape: post-fix a.out peaks at ~1.5MB RSS flat, the
// pre-fix parent build (4da7f69, /tmp/chorus/awk-fmt-prefix/a.out) at ~44MB —
// the heavy loop in pe13 drives the same fixed path.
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
            "chorus-awk-pe-{}-{}-{}",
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

// ---------------------------------------------------------------------------
// Surplus arguments that produce temps (the upstream leak shape): conversion
// output intact, extras evaluated, no stderr, exit 0 (all C-verified).
// ---------------------------------------------------------------------------

#[test]
fn pe01_surplus_pure_temps() {
    // C-verified: awk 'BEGIN { printf "%d\n", 1, 1+2, 3+4, 5+6, 7+8 }'
    // (C exit 0, empty stderr).  One conversion consumes 1; four surplus
    // arithmetic args (each a gettemp() result on the C side) are evaluated
    // and recycled by the fixed tail loop.  Output is just "1".
    let dir = TempDir::new("pe01");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { printf \x22%d\x5cn\x22, 1, 1+2, 3+4, 5+6, 7+8 }"],
        b"",
        None,
        None,
    );
    assert_case("pe01", 0, b"1\x0a", b"", &out);
}

#[test]
fn pe02_multiple_conversions_plus_extras() {
    // C-verified: awk 'BEGIN { printf "%d %d %d\n", 10, 20, 30, 1+1, 2+2,
    // 3+3, "tail" }' (C exit 0).  Three conversions exhaust three args; the
    // leftovers are two arithmetic temps (4, 6) and one string-literal CCON
    // ("tail" — execute() returns the shared constant cell, so tempfree's
    // istemp gate is a no-op).  Output "10 20 30".
    let dir = TempDir::new("pe02");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { printf \x22%d %d %d\x5cn\x22, 10, 20, 30, 1+1, 2+2, 3+3, \x22tail\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("pe02", 0, b"10 20 30\x0a", b"", &out);
}

#[test]
fn pe03_sprintf_with_surplus() {
    // C-verified: awk 'BEGIN { s = sprintf("[%d|%s]", 7, "x", 8+9, 1+1);
    // print s }' (C exit 0).  sprintf goes through awksprintf, which calls
    // format() on the SAME surplus tail this commit fixed: extras 8+9 and
    // 1+1 (temps) are evaluated and freed; the result string is untouched.
    let dir = TempDir::new("pe03");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = sprintf(\x22[%d|%s]\x22, 7, \x22x\x22, 8+9, 1+1); print s }"],
        b"",
        None,
        None,
    );
    assert_case("pe03", 0, b"[7|x]\x0a", b"", &out);
}

#[test]
fn pe04_empty_format_with_extras() {
    // C-verified: awk 'BEGIN { printf "", 1+2, 3+4; print "done" }'
    // (C exit 0).  A format with NO conversions: the whole arg chain (both
    // temps) is surplus and must still be evaluated/freed by the tail loop;
    // stdout carries only "done".
    let dir = TempDir::new("pe04");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { printf \x22\x22, 1+2, 3+4; print \x22done\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("pe04", 0, b"done\x0a", b"", &out);
}

#[test]
fn pe05_pct_pct_escaped_with_extras() {
    // C-verified: awk 'BEGIN { printf "pct: %% done\n", 1+2, 3+4 }'
    // (C exit 0).  "%%" consumes no argument (handled before conversion
    // dispatch), so BOTH args are surplus temps evaluated by the tail loop;
    // output is the literal "pct: % done".
    let dir = TempDir::new("pe05");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { printf \x22pct: %% done\x5cn\x22, 1+2, 3+4 }"],
        b"",
        None,
        None,
    );
    assert_case("pe05", 0, b"pct: % done\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// Surplus side effects: every leftover arg is executed left to right, and the
// already-rendered conversion output is unaffected (all C-verified).
// ---------------------------------------------------------------------------

#[test]
fn pe06_surplus_side_effects_left_to_right() {
    // C-verified: awk 'BEGIN { x = 1; printf "%d\n", x, x = x + 1,
    // x = x * 10, x += 100; print "x=" x }' (C exit 0).  The conversion %d
    // consumes CVAR x (value 1) BEFORE any surplus runs; then the three
    // surplus assignment args execute in chain order (x: 1 -> 2 -> 20 ->
    // 120).  Assignment results are the variable cell itself (CVAR — the
    // istemp gate makes tempfree a no-op), except x = x + 1's RHS temp which
    // the assign machinery frees internally.
    let dir = TempDir::new("pe06");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { x = 1; printf \x22%d\x5cn\x22, x, x = x + 1, x = x * 10, x += 100; print \x22x=\x22 x }"],
        b"",
        None,
        None,
    );
    assert_case("pe06", 0, b"1\x0ax=120\x0a", b"", &out);
}

#[test]
fn pe07_surplus_sub_funcall_array_write() {
    // C-verified: awk 'function g() { return 3+4 }
    // BEGIN { s = "aba"; printf "[%d]\n", 5, sub(/a/, "Z", s), (t[1] = 42),
    // g(); print "s=" s, "t1=" t[1] }' (C exit 0).  Surplus args of three
    // temp-producing kinds: sub() (modifies s through its 3rd arg and
    // returns a temp), the parenthesized array write (t[1] = 42), and a
    // user-function call returning the temp 3+4.  All execute; the printed
    // conversion result 5 is unaffected.
    let dir = TempDir::new("pe07");
    let out = run_awk(
        dir.path(),
        &[b"function g() { return 3+4 }\x0aBEGIN { s = \x22aba\x22; printf \x22[%d]\x5cn\x22, 5, sub(/a/, \x22Z\x22, s), (t[1] = 42), g(); print \x22s=\x22 s, \x22t1=\x22 t[1] }"],
        b"",
        None,
        None,
    );
    assert_case("pe07", 0, b"[5]\x0as=Zba t1=42\x0a", b"", &out);
}

#[test]
fn pe08_surplus_plain_vars_non_temp() {
    // C-verified: awk 'BEGIN { a = 5; b = 6; printf "%d\n", 1, a, b;
    // print "ab=" a, b }' (C exit 0).  Surplus args that are plain variables:
    // execute() returns the CVAR cell itself, never a temp, so the tail's
    // tempfree is a pure no-op (istemp gate) — the variable cells must stay
    // owned by the symtab and readable afterwards.
    let dir = TempDir::new("pe08");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a = 5; b = 6; printf \x22%d\x5cn\x22, 1, a, b; print \x22ab=\x22 a, b }"],
        b"",
        None,
        None,
    );
    assert_case("pe08", 0, b"1\x0aab=5 6\x0a", b"", &out);
}

#[test]
fn pe09_star_width_then_leftover_args() {
    // C-verified: awk 'BEGIN { printf "[%*d]\n", 8, 42, 99, 100+100, a = 7;
    // print "a=" a }' (C exit 0).  The '*' width consumes arg 8 and the %d
    // consumes 42 (both inside the main loop, the '*' branch tempfrees its
    // own execute() result at C run.c:888); the args AFTER the final
    // conversion (99, 200, a = 7) still reach the surplus tail: 99 is a CCON
    // (no-op free), 100+100 is a temp (recycled), a = 7 is an assignment
    // side effect (a becomes 7).
    let dir = TempDir::new("pe09");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { printf \x22[%*d]\x5cn\x22, 8, 42, 99, 100+100, a = 7; print \x22a=\x22 a }"],
        b"",
        None,
        None,
    );
    assert_case("pe09", 0, b"[      42]\x0aa=7\x0a", b"", &out);
}

#[test]
fn pe10_concat_string_temps_as_surplus() {
    // C-verified: awk 'BEGIN { printf "%s\n", "main", "p=" 42, "q=" (1+1);
    // print "again" }' (C exit 0).  Surplus args that are concatenations:
    // each concat builds a fresh STR temp on the C side and the tail loop
    // frees it; output is just the %s conversion of the CCON "main" plus the
    // follow-on print (pool healthy after two concat-temp frees).
    let dir = TempDir::new("pe10");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { printf \x22%s\x5cn\x22, \x22main\x22, \x22p=\x22 42, \x22q=\x22 (1+1); print \x22again\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("pe10", 0, b"main\x0aagain\x0a", b"", &out);
}

#[test]
fn pe11_var_format_and_mixed_extras() {
    // C-verified: awk 'BEGIN { f = "%d\n"; printf f, 42, 1+2; printf "two:
    // %d %s\n", 5, "s", "lit", 6+6 }' (C exit 0).  The format STRING itself
    // is a variable (executed at awkprintf's a[0]); the first call's extra
    // 1+2 is a temp; the second call's extras are the CCON "lit" and the temp
    // 6+6 — one no-op free and one recycle on the same tail.
    let dir = TempDir::new("pe11");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { f = \x22%d\x5cn\x22; printf f, 42, 1+2; printf \x22two: %d %s\x5cn\x22, 5, \x22s\x22, \x22lit\x22, 6+6 }"],
        b"",
        None,
        None,
    );
    assert_case("pe11", 0, b"42\x0atwo: 5 s\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// File-output printf (awkprintf's redirected branch) with surplus temps, then
// state integrity via getline back from the file (all C-verified).
// ---------------------------------------------------------------------------

#[test]
fn pe12_file_output_surplus_then_getline_back() {
    // C-verified: awk 'BEGIN { printf "%d|%d", 1+2, 3+4, 5+6 > "out.txt";
    // close("out.txt"); getline v < "out.txt"; print "v=" v }' (C exit 0).
    // The two conversions write "3|7" into out.txt while surplus temp 5+6 is
    // evaluated and freed; close() flushes, and getline reads the file back
    // ("v=3|7") — proving the format tail did not disturb the redirect or the
    // temp pool.  The file's bytes on disk are exactly "3|7" (no newline).
    let dir = TempDir::new("pe12");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { printf \x22%d|%d\x22, 1+2, 3+4, 5+6 > \x22out.txt\x22; close(\x22out.txt\x22); getline v < \x22out.txt\x22; print \x22v=\x22 v }"],
        b"",
        None,
        None,
    );
    assert_case("pe12", 0, b"v=3|7\x0a", b"", &out);
    // File bytes captured from the C reference run (identical program text).
    assert_eq!(
        std::fs::read(dir.path().join("out.txt")).unwrap(),
        b"3|7",
        "pe12: out.txt on-disk bytes mismatch"
    );
}

// ---------------------------------------------------------------------------
// Heavy tempfree exercise — the upstream leak repro shape (commit message's
// own reproducer: repeated printf() with four surplus temp-producing
// arithmetic args redirected to /dev/null).  20000 calls x 4 surplus temps =
// 80000 execute+tempfree pairs on the C side; the pre-fix C leaks one
// tempcell per surplus arg per call (~44MB RSS at 200000 calls, vs ~1.5MB
// post-fix — measured with /usr/bin/time -v against the parent 4da7f69
// build).  Bounded memory is not directly assertable from the mirror
// (Rc-owned cells: a missing tempfree would deallocate instead of recycle,
// with no RSS growth), so the assertions pin: exact stdout, exit 0, empty
// stderr (printf never warns about surplus args), and — the pool-health
// probe — split/length/printf executed right after the loop still return
// correct results instead of a "tempcell list is curdled" FATAL.
// ---------------------------------------------------------------------------

#[test]
fn pe13_heavy_surplus_loop_pool_stays_healthy() {
    // C-verified: awk 'BEGIN { while (++i <= 20000)
    //   printf("%d", 1+2, 3+4, 5+6, 7+8, 9+0) > "/dev/null"
    //   s = "alpha beta gamma"; n = split(s, arr)
    //   printf "[%d]\n", 1, 2+2, 3+3
    //   print "i=" i, "n=" n, "len=" length(arr[2]), "b=" arr[2] }'
    // (C exit 0, empty stderr).  stdout "[1]\ni=20001 n=3 len=4 b=beta";
    // the trailing printf itself carries surplus temps (2+2, 3+3) and must
    // still work right after the 20000-call storm.
    let dir = TempDir::new("pe13");
    let prog = b"BEGIN {\x0a\twhile (++i <= 20000)\x0a\t\tprintf(\x22%d\x22, 1+2, 3+4, 5+6, 7+8, 9+0) > \x22/dev/null\x22\x0a\ts = \x22alpha beta gamma\x22\x0a\tn = split(s, arr)\x0a\tprintf \x22[%d]\x5cn\x22, 1, 2+2, 3+3\x0a\tprint \x22i=\x22 i, \x22n=\x22 n, \x22len=\x22 length(arr[2]), \x22b=\x22 arr[2]\x0a}";
    let out = run_awk(dir.path(), &[prog], b"", None, None);
    assert_case("pe13", 0, b"[1]\x0ai=20001 n=3 len=4 b=beta\x0a", b"", &out);
}
