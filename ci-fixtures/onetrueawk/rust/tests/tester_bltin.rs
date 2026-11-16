// Durable integration tests for the `awk` binary (crate `awk`) covering the
// semantics of unit 4da7f6957e19 ("Stop leaking tempcells from extra args in
// bltin", run.c only): run.c's `bltin` (builtin dispatch, C run.c:1603-1721)
// surplus-argument loop now tempfrees each evaluated extra argument instead
// of dropping the execute() result:
//
//     if (nextarg != NULL) {
//         WARNING("warning: function has too many arguments");
//         for ( ; nextarg; nextarg = nextarg->nnext) {
//             y = execute(nextarg);
//             tempfree(y);
//         }
//     }
//
// Pre-fix C leaked one tempcell per surplus arg per call (unbounded RSS
// growth; upstream repro `BEGIN { while (++i <= 100000) int(1+2, 3+4, 5+6,
// 7+8, 9+0) }` grew ~20MB).  The Rust mirror in src/run.rs `bltin`
// (run.rs:2498-2504) mirrors the fix: the surplus loop now runs
// `let y = execute(Some(nd.clone())); tempfree(&y);`.
//
// The tempfree itself is a memory-accounting change: the mirror's cells are
// Rc-owned and `gettemp`/`tempfree` (run.rs:286-326) recycle a pool of
// CTEMP cells (missing tempfree would silently deallocate the cell instead
// of recycling it — not directly observable on stdout/stderr, and there is
// no RSS growth in Rust either way), so these tests pin every *observable*
// semantic this code owns: every surplus arg is still evaluated for side
// effects (left to right), the warning is emitted exactly once per call with
// surplus args, the builtin's own return value is unaffected, and the pool
// stays healthy under heavy surplus-tempfree load (split/length afterwards
// behave correctly; no "tempcell list is curdled" FATAL; exit 0).
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit 4da7f6957e19, "Stop
// leaking tempcells from extra args in bltin", /tmp/chorus/awk-bltin-ref/
// a.out, built 2026-09-04 from the C worktree
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view whose HEAD is
// exactly this commit) on the identical program text (program passed as the
// single argv argument, exactly as these tests invoke the mirror): stdout,
// stderr and exit code match byte-for-byte for every case below (LC_ALL=C,
// empty scratch dir, exit 0 everywhere).  argv0 appears only in warning
// prefixes; the C stderr was captured with the binary path normalized to
// %BIN% and the tests substitute the real mirror path at runtime.  Memory
// fix sanity-checked on the C side with /usr/bin/time -v at 200000 calls:
// post-fix a.out peaks at ~1.5MB RSS, the pre-fix parent build (13cb1f4,
// /tmp/chorus/awkbuild/a.out) at ~44MB — the heavy loop in bl15 drives the
// same path.
//
// ==== SECOND + THIRD UNITS: 04b13ebe "Fix incorrect divisor in rand()."
// ==== then 2648395d "previously changed/broken rand() implementation
// ==== restored in run.c" (the revert) ====
// The rd* tests below additionally cover FRAND/FSRAND (bltin's rand/srand
// arms, C run.c:2126-2135 FRAND / 2136-2145 FSRAND): commit 04b13ebe changed
// rand()'s divisor from 2^31 == 2147483648 (draw / 2147483648.0) to glibc
// RAND_MAX == 2^31-1 == 2147483647 (draw / 2147483647.0); commit 2648395d
// then REVERTED that one-liner as broken and restored the 2^31 divisor as a
// do-while (u = (Awkfloat) random(); u /= 0x80000000; while u >= 1.0).  The
// goldens below capture the RESTORED (2648395d) state.  Their provenance is
// documented in the section comment below the bl15 test.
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
            "chorus-awk-bl-{}-{}-{}",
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

// C-verified warning block emitted by bltin's surplus-arg path at runtime
// for a single-line program (call site on line 1).  C stderr bytes
// (argv0 normalized): "%BIN%: warning: function has too many arguments\n
//  source line number 1\n".
fn warn_block_line1() -> Vec<u8> {
    subst_bin(b"%BIN%: warning: function has too many arguments\x0a source line number 1\x0a")
}

// ---------------------------------------------------------------------------
// Surplus-arg semantics: evaluation for side effects, warning emission,
// return-value integrity (all C-verified).
// ---------------------------------------------------------------------------

#[test]
fn bl01_surplus_side_effect_and_result_unaffected() {
    // C-verified: awk 'BEGIN { r = int(5.9, a = 7); print "r=" r, "a=" a }'
    // (C exit 0).  int(5.9) must still return 5 (modf integer part) while the
    // surplus argument a = 7 IS evaluated (a becomes 7) and the surplus temp
    // is freed; one warning on stderr.
    let dir = TempDir::new("bl01");
    let want_err = warn_block_line1();
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { r = int(5.9, a = 7); print \x22r=\x22 r, \x22a=\x22 a }"],
        b"",
        None,
        None,
    );
    assert_case("bl01", 0, b"r=5 a=7\x0a", &want_err, &out);
}

#[test]
fn bl02_surplus_args_evaluated_left_to_right() {
    // C-verified: awk 'BEGIN { x = 1; int(1, x = x + 1, x = x * 10);
    // print "x=" x }' (C exit 0).  Each surplus argument must be executed in
    // chain order (x: 1 -> 2 -> 20); the return cell of int(1) is a discarded
    // statement value.
    let dir = TempDir::new("bl02");
    let want_err = warn_block_line1();
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { x = 1; int(1, x = x + 1, x = x * 10); print \x22x=\x22 x }"],
        b"",
        None,
        None,
    );
    assert_case("bl02", 0, b"x=20\x0a", &want_err, &out);
}

#[test]
fn bl03_warning_once_per_call_not_per_arg() {
    // C-verified: awk 'BEGIN { int(1, 2, 3, 4); int(5); print "ok" }'
    // (C exit 0).  The call with THREE surplus args warns exactly ONCE; the
    // following exact-arity call int(5) warns nothing.  stderr is a single
    // warning block.
    let dir = TempDir::new("bl03");
    let want_err = warn_block_line1();
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { int(1, 2, 3, 4); int(5); print \x22ok\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("bl03", 0, b"ok\x0a", &want_err, &out);
}

#[test]
fn bl04_warning_emitted_for_each_surplus_call() {
    // C-verified: awk 'BEGIN { int(1, 2); int(1, 2, 3); print "done" }'
    // (C exit 0).  Two calls each carrying surplus args -> two warning
    // blocks, one per call.
    let dir = TempDir::new("bl04");
    let mut want_err = warn_block_line1();
    want_err.extend_from_slice(&warn_block_line1());
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { int(1, 2); int(1, 2, 3); print \x22done\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("bl04", 0, b"done\x0a", &want_err, &out);
}

#[test]
fn bl05_exact_arity_call_is_silent() {
    // C-verified: awk 'BEGIN { x = 5; int(x); print "no-surplus-ok=" x }'
    // (C exit 0).  A variable cell as the single argument is not "surplus":
    // no warning at all, empty stderr — the surplus machinery must not fire
    // for the first (required) argument.
    let dir = TempDir::new("bl05");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { x = 5; int(x); print \x22no-surplus-ok=\x22 x }"],
        b"",
        None,
        None,
    );
    assert_case("bl05", 0, b"no-surplus-ok=5\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// FATAN (atan2) adjacency: two-arg atan2 is dispatched inside bltin's switch
// (C run.c:1642-1652) with its own second-arg execute/tempfree and advances
// nextarg; surplus args BEYOND the second then flow into the same surplus
// machinery this commit fixed.  Not covered by any sibling test file.
// ---------------------------------------------------------------------------

#[test]
fn bl06_atan2_two_arg_clean() {
    // C-verified: awk 'BEGIN { print "atan2=" atan2(1, 2) }' (C exit 0).
    // Exact two-arg FATAN shape: atan2(1,2) = 0.463648, no warning, empty
    // stderr.
    let dir = TempDir::new("bl06");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { print \x22atan2=\x22 atan2(1, 2) }"],
        b"",
        None,
        None,
    );
    assert_case("bl06", 0, b"atan2=0.463648\x0a", &want_err, &out);
}

#[test]
fn bl07_atan2_one_arg_warns_returns_one() {
    // C-verified: awk 'BEGIN { print "atan2one=" atan2(1) }' (C exit 0).
    // FATAN with a missing second arg: the dedicated warning "atan2 requires
    // two arguments; returning 1.0" and result 1.0 (NOT the generic surplus
    // warning — the missing arg is not "surplus").
    let dir = TempDir::new("bl07");
    let want_err = subst_bin(
        b"%BIN%: atan2 requires two arguments; returning 1.0\x0a source line number 1\x0a",
    );
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { print \x22atan2one=\x22 atan2(1) }"],
        b"",
        None,
        None,
    );
    assert_case("bl07", 0, b"atan2one=1\x0a", &want_err, &out);
}

#[test]
fn bl08_atan2_surplus_third_arg_side_effect() {
    // C-verified: awk 'BEGIN { print "atan2x=" atan2(1, 2, a = 99), "a=" a }'
    // (C exit 0).  Three-arg atan2: the FATAN branch consumes the second arg
    // (tempfree inside the switch), the third argument flows into the fixed
    // surplus loop -> generic warning once + a = 99 side effect; the return
    // value stays atan2(1,2) = 0.463648.
    let dir = TempDir::new("bl08");
    let want_err = warn_block_line1();
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { print \x22atan2x=\x22 atan2(1, 2, a = 99), \x22a=\x22 a }"],
        b"",
        None,
        None,
    );
    assert_case("bl08", 0, b"atan2x=0.463648 a=99\x0a", &want_err, &out);
}

#[test]
fn bl09_atan2_surplus_temp_arg() {
    // C-verified: awk 'BEGIN { print atan2(1, 2, 1+1); print "done" }'
    // (C exit 0).  The surplus argument is a temp-producing expression
    // (1+1): FATAN's internal second-arg tempfree and the surplus loop's
    // tempfree both fire on distinct temps — no pool fault, one generic
    // warning, correct value.
    let dir = TempDir::new("bl09");
    let want_err = warn_block_line1();
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { print atan2(1, 2, 1+1); print \x22done\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("bl09", 0, b"0.463648\x0adone\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// Surplus args across other builtin shapes and nesting (all C-verified).
// ---------------------------------------------------------------------------

#[test]
fn bl10_length_array_first_arg_with_surplus_temp() {
    // C-verified: awk 'BEGIN { a[1]=1; a[2]=2;
    // print "len=" length(a, 3+4); print "len2=" length(a) }' (C exit 0).
    // FLENGTH on an ARRAY first argument with a temp-producing surplus arg
    // (nelem path, C run.c:1619-1621), then a clean exact-arity call.
    let dir = TempDir::new("bl10");
    let want_err = warn_block_line1();
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=1; a[2]=2; print \x22len=\x22 length(a, 3+4); print \x22len2=\x22 length(a) }"],
        b"",
        None,
        None,
    );
    assert_case("bl10", 0, b"len=2\x0alen2=2\x0a", &want_err, &out);
}

#[test]
fn bl11_user_function_calls_as_surplus_args() {
    // C-verified: awk 'function inc() { v = v + 1; return v }
    // BEGIN { int(1, inc(), inc()); print "v=" v }' (C exit 0, int call on
    // source line 2).  Surplus args that are USER-FUNCTION calls: each call
    // goes through call()/return-cell machinery and must be freed by the
    // surplus loop; both inc() side effects happen -> v=2.
    let dir = TempDir::new("bl11");
    let want_err = subst_bin(
        b"%BIN%: warning: function has too many arguments\x0a source line number 2\x0a",
    );
    let out = run_awk(
        dir.path(),
        &[b"function inc() { v = v + 1; return v }\x0aBEGIN { int(1, inc(), inc()); print \x22v=\x22 v }"],
        b"",
        None,
        None,
    );
    assert_case("bl11", 0, b"v=2\x0a", &want_err, &out);
}

#[test]
fn bl12_nested_surplus_bltin_warns_twice() {
    // C-verified: awk 'BEGIN { int(1, int(2, 3, 4), 5); print "nested ok" }'
    // (C exit 0).  A builtin call whose surplus argument is itself a surplus-
    // args builtin call: inner int(2,3,4) warns (surplus 3,4) and outer
    // int(...) warns (surplus inner result + 5) -> two warning blocks, both
    // evaluated (side-effect-free here), program completes.
    let dir = TempDir::new("bl12");
    let mut want_err = warn_block_line1();
    want_err.extend_from_slice(&warn_block_line1());
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { int(1, int(2, 3, 4), 5); print \x22nested ok\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("bl12", 0, b"nested ok\x0a", &want_err, &out);
}

#[test]
fn bl13_warning_precedes_surplus_evaluation() {
    // C-verified: awk 'BEGIN { int(1, atan2(3), 2); print "order ok" }'
    // (C exit 0).  stderr ORDER: the generic "too many arguments" block comes
    // FIRST, then the "atan2 requires two arguments" warning raised while the
    // first surplus arg (atan2(3)) is being EVALUATED — WARNING fires before
    // the execute loop, exactly as C run.c:1714-1715.
    let dir = TempDir::new("bl13");
    let mut want_err = warn_block_line1();
    want_err.extend_from_slice(&subst_bin(
        b"%BIN%: atan2 requires two arguments; returning 1.0\x0a source line number 1\x0a",
    ));
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { int(1, atan2(3), 2); print \x22order ok\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("bl13", 0, b"order ok\x0a", &want_err, &out);
}

#[test]
fn bl14_split_as_surplus_arg() {
    // C-verified: awk 'BEGIN { x = "a b c"; print split(x, q, " ");
    // int(1, 2, split("d e", w, " ")); print "q3=" q[3], "w2=" w[2], "n="
    // split(x, q) }' (C exit 0).  split() as a surplus argument: it fills w
    // (side effect), returns its numeric count as a temp which the surplus
    // loop frees, and the following clean split still works (pool healthy).
    let dir = TempDir::new("bl14");
    let want_err = warn_block_line1();
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { x = \x22a b c\x22; print split(x, q, \x22 \x22); int(1, 2, split(\x22d e\x22, w, \x22 \x22)); print \x22q3=\x22 q[3], \x22w2=\x22 w[2], \x22n=\x22 split(x, q) }"],
        b"",
        None,
        None,
    );
    assert_case("bl14", 0, b"3\x0aq3=c w2=e n=3\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// Heavy tempfree exercise — the upstream leak repro shape (commit message's
// own reproducer: repeated int() calls with four surplus temp-producing
// arithmetic args).  20000 calls x 4 surplus temps = 80000 execute+tempfree
// pairs on the C side; the pre-fix C leaks one tempcell per surplus arg per
// call (~44MB RSS at 200000 calls, vs ~1.5MB post-fix — measured with
// /usr/bin/time -v).  Bounded memory is not directly assertable from the
// mirror (Rc-owned cells: a missing tempfree would deallocate instead of
// recycle, with no RSS growth), so the assertions pin: exact stdout, exit 0,
// EXACTLY 20000 warning blocks on stderr (one per call), and — the pool-
// health probe — split/length executed right after the loop still return
// correct results instead of a "tempcell list is curdled" FATAL.
// ---------------------------------------------------------------------------

#[test]
fn bl15_heavy_surplus_loop_pool_stays_healthy() {
    // C-verified: awk 'BEGIN { while (++i <= 20000)
    //   int(1+2, 3+4, 5+6, 7+8, 9+0)
    //   s = "alpha beta gamma"; n = split(s, arr)
    //   print "i=" i, "n=" n, "len=" length(arr[2]), "b=" arr[2] }'
    // (C exit 0; int() call on source line 3).  stdout "i=20001 n=3 len=4
    // b=beta"; stderr is 20000 identical warning blocks each ending
    // "source line number 3".
    let dir = TempDir::new("bl15");
    let prog = b"BEGIN {\x0a\twhile (++i <= 20000)\x0a\t\tint(1+2, 3+4, 5+6, 7+8, 9+0)\x0a\ts = \x22alpha beta gamma\x22\x0a\tn = split(s, arr)\x0a\tprint \x22i=\x22 i, \x22n=\x22 n, \x22len=\x22 length(arr[2]), \x22b=\x22 arr[2]\x0a}";
    let block = subst_bin(
        b"%BIN%: warning: function has too many arguments\x0a source line number 3\x0a",
    );
    let mut want_err: Vec<u8> = Vec::with_capacity(block.len() * 20000);
    for _ in 0..20000 {
        want_err.extend_from_slice(&block);
    }
    let out = run_awk(dir.path(), &[prog], b"", None, None);
    assert_case("bl15", 0, b"i=20001 n=3 len=4 b=beta\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// FRAND / FSRAND: rand()'s divisor (units 04b13ebe + 2648395d, C run.c:2126-
// 2135 FRAND, 2136-2145 FSRAND).
//
// Commit 04b13ebe changed bltin's FRAND arm from the 2^31 form
//     do { u = (Awkfloat) random(); u /= 0x80000000; } while (u >= 1.0);
// to the one-liner
//     u = (Awkfloat) random() / RAND_MAX;                // / 2^31-1
// (glibc RAND_MAX == 2147483647).  Commit 2648395d ("previously
// changed/broken rand() implementation restored in run.c") REVERTED that
// one-liner as broken and restored the do-while / 0x80000000 == 2147483648.0
// form ("exact if Awkfloat wide enough ... in case Awkfloat is narrow").
// random() is glibc's 31-bit generator and the mirror calls the SAME glibc
// random()/srandom() via src/types.rs `cenv` FFI, so for a fixed seed the raw
// draws are identical on both sides and only the float divisor differs.  Both
// C awk and the mirror seed srandom(1) at startup (C main.c:162-164; mirror
// src/main.rs), so a bare `rand()` (rd06) and `srand(1); rand()` (rd01/rd02)
// must draw the identical stream.
//
// GOLDEN PROVENANCE (this section): every expected byte below was captured
// by running the C reference binary built from THIS unit's C view — commit
// 2648395d "previously changed/broken rand() implementation restored in
// run.c", /tmp/chorus/awk-ref-2648395d/a.out (tree rsynced from
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view whose HEAD is
// exactly this commit; built 2026-09-05 with `make`, bison resolved via
// PATH=/home/fcs/.local/bin:$PATH) — on the identical program text, LC_ALL=C,
// empty scratch dir: stdout/stderr byte-identical and exit 0 for every case,
// verified stable over 3 runs (glibc random() with a fixed srandom seed is
// deterministic).  stderr is empty for every case.
//
// DISCRIMINATOR EVIDENCE (2648395d vs the reverted 04b13ebe divisor): at
// %.17g the two divisors print DIFFERENT bytes for the same draws.  For the
// srand(1) stream the first three glibc draws are r1=1804289383,
// r2=846930886, r3=1681692777 (verified with a scratch C program driving
// glibc random() directly); the values print as:
//   restored (/2147483648, THIS commit): 0.8401877167634666  0.39438292663544416  0.78309922339394689
//   04b13ebe  (/2147483647):             0.84018771715470952 0.39438292681909304 0.78309922375860586
// i.e. rd02/rd03/rd06/rd07/rd08 (full precision) FAIL under the stale
// 04b13ebe divisor (a mirror still dividing by 2147483647.0 prints
// 0.84018771715470952... and fails every %.17g case) while rd01's default
// "%.6g" rounding ("0.840188 ...") does not distinguish the two divisors.
// rd07 exercises the same division through CONVFMT ("%.17g") string
// conversion (`rand() ""` concatenation), which the C formats via
// getsval/CONVFMT rather than print's OFMT.
// ---------------------------------------------------------------------------

#[test]
fn rd01_rand_default_convfmt_srand1() {
    // C-verified: awk 'BEGIN { srand(1); print rand(), rand(), rand() }'
    // (C exit 0, empty stderr).  Default OFMT/CONVFMT "%.6g".  rd01 alone
    // does NOT distinguish the restored 2^31 divisor from 04b13ebe's RAND_MAX
    // one (6 significant digits round identically); it pins the default-format
    // rounding parity.  Distinguishing power lives in rd02/rd03/rd06-rd08.
    let dir = TempDir::new("rd01");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { srand(1); print rand(), rand(), rand() }"],
        b"",
        None,
        None,
    );
    assert_case("rd01", 0, b"0.840188 0.394383 0.783099\x0a", b"", &out);
}

#[test]
fn rd02_rand_full_precision_srand1_discriminates_divisor() {
    // C-verified: awk 'BEGIN { srand(1); OFMT="%.17g";
    // print rand(), rand(), rand() }' (C exit 0, empty stderr).
    // Full-precision print (print uses OFMT).  These bytes are the RESTORED
    // 2^31 divisor's values (commit 2648395d); the reverted 04b13ebe RAND_MAX
    // divisor would print "0.84018771715470952 0.39438292681909304
    // 0.78309922375860586" for the same draws (first divergence after
    // "0.84018771"), so a stale mirror still dividing by 2147483647.0 fails
    // this case.
    let dir = TempDir::new("rd02");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { srand(1); OFMT=\x22%.17g\x22; print rand(), rand(), rand() }"],
        b"",
        None,
        None,
    );
    assert_case(
        "rd02",
        0,
        b"0.8401877167634666 0.39438292663544416 0.78309922339394689\x0a",
        b"",
        &out,
    );
}

#[test]
fn rd03_rand_full_precision_srand2() {
    // C-verified: awk 'BEGIN { srand(2); OFMT="%.17g";
    // print rand(), rand(), rand() }' (C exit 0, empty stderr).  Second
    // seed: a different draw stream, same divisor — guards against a
    // hardcoded-single-stream constant.
    let dir = TempDir::new("rd03");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { srand(2); OFMT=\x22%.17g\x22; print rand(), rand(), rand() }"],
        b"",
        None,
        None,
    );
    assert_case(
        "rd03",
        0,
        b"0.70097636897116899 0.80967634869739413 0.088795455172657967\x0a",
        b"",
        &out,
    );
}

#[test]
fn rd04_srand_round_trip_determinism() {
    // C-verified: awk 'BEGIN { srand(7); a=rand(); srand(7); b=rand();
    // print (a==b) }' (C exit 0, empty stderr).  Reseeding with the same
    // value must replay the identical draw (the whole point of srand's
    // fixed-seed determinism); prints "1" only if the re-seed restored the
    // glibc generator state exactly (mirror FSRAND calls cenv::srandom with
    // cvttsd2usi of the argument, matching C's srandom((unsigned long) u)).
    let dir = TempDir::new("rd04");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { srand(7); a=rand(); srand(7); b=rand(); print (a==b) }"],
        b"",
        None,
        None,
    );
    assert_case("rd04", 0, b"1\x0a", b"", &out);
}

#[test]
fn rd05_srand_returns_previous_seed() {
    // C-verified: awk 'BEGIN { x = srand(9); y = srand(4); print x, y }'
    // (C exit 0, empty stderr).  srand returns the PREVIOUS seed value:
    // startup seed is 1 (C main.c:162-164 srand_seed = 1; mirror main.rs
    // same), so x == 1 and y == 9.
    let dir = TempDir::new("rd05");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { x = srand(9); y = srand(4); print x, y }"],
        b"",
        None,
        None,
    );
    assert_case("rd05", 0, b"1 9\x0a", b"", &out);
}

#[test]
fn rd06_rand_default_startup_seed_full_precision() {
    // C-verified: awk 'BEGIN { OFMT="%.17g"; print rand(), rand(), rand() }'
    // (C exit 0, empty stderr).  NO explicit srand: both C awk and the
    // mirror srandom(1) at startup, so the draws equal rd02's srand(1)
    // stream — pins the startup-seed parity (C main.c:162-164 vs mirror
    // src/main.rs:236-238).  Same discriminating power as rd02.
    let dir = TempDir::new("rd06");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { OFMT=\x22%.17g\x22; print rand(), rand(), rand() }"],
        b"",
        None,
        None,
    );
    assert_case(
        "rd06",
        0,
        b"0.8401877167634666 0.39438292663544416 0.78309922339394689\x0a",
        b"",
        &out,
    );
}

#[test]
fn rd07_rand_full_precision_via_convfmt_concat() {
    // C-verified: awk 'BEGIN { srand(1); CONVFMT="%.17g"; print rand() "" }'
    // (C exit 0, empty stderr).  The concatenation `rand() ""` forces the
    // numeric draw through string conversion, which the C formats with
    // CONVFMT (getsval path, tran.c get_str_val(CONVFMT)), NOT print's OFMT
    // — so the same restored-divisor value must emerge byte-identically
    // through that second formatting path.  The stale 04b13ebe divisor would
    // print "0.84018771715470952".
    let dir = TempDir::new("rd07");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { srand(1); CONVFMT=\x22%.17g\x22; print rand() \x22\x22 }"],
        b"",
        None,
        None,
    );
    assert_case("rd07", 0, b"0.8401877167634666\x0a", b"", &out);
}

#[test]
fn rd08_rand_long_stream_srand3() {
    // C-verified: awk 'BEGIN { OFMT="%.17g"; srand(3); for (i=0; i<5; i++)
    // print rand() }' (C exit 0, empty stderr).  Five consecutive draws at
    // full precision pin the glibc state ADVANCE across calls (each rand()
    // must consume exactly one random() draw, in order), plus the seed-3
    // stream.  Stale 04b13ebe-divisor bytes would differ on every line.
    let dir = TempDir::new("rd08");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { OFMT=\x22%.17g\x22; srand(3); for (i=0; i<5; i++) print rand() }"],
        b"",
        None,
        None,
    );
    assert_case(
        "rd08",
        0,
        b"0.56138017494231462\x0a0.2249833126552403\x0a0.39309177920222282\x0a0.44393839314579964\x0a0.28504125075414777\x0a",
        b"",
        &out,
    );
}
