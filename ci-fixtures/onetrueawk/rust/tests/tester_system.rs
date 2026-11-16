// Durable integration tests for the `awk` binary (crate `awk`) covering the
// semantics of the run.c `bltin` FSYSTEM arm (C run.c:2109-2126) at unit
// 0096fa60008346f24de36064930c911ced766961 ("Fix after review comment.",
// run.c only).  Two commits shaped this arm: parent 230a480b ("Fix exit
// status of system on MacOS.") removed the raw `u = status` assignment and
// introduced the decoded `estatus`; THIS unit (0096fa6) then changed
// `status = system(getsval(x));` to `estatus = status = system(getsval(x));`
// so a failed spawn/wait is reported as -1 instead of the initialized 0:
//
//     estatus = status = system(getsval(x));   // 0096fa6 (was `status = ...` at 230a480)
//     if (status != -1) {
//         if (WIFEXITED(status)) {
//             estatus = WEXITSTATUS(status);
//         } else if (WIFSIGNALED(status)) {
//             estatus = WTERMSIG(status) + 256;
//     #ifdef WCOREDUMP
//             if (WCOREDUMP(status))
//                 estatus += 256;
//     #endif
//         } else  /* something else?!? */
//             estatus = 0;
//     }
//     /* else estatus was set to -1 */         // 0096fa6 comment
//     u = estatus;
//
// so when libc system() returns -1 (spawn/wait failure) the decode is skipped
// and awk's system() reports -1 (at 230a480 estatus stayed 0 and awk
// reported 0).  Decode arms unchanged across both commits: exit code ->
// WEXITSTATUS; signal death -> signal + 256 (+256 more when the child dumped
// core, WCOREDUMP); anything else -> 0.  The mirror in src/run.rs
// `awk_system_status` (run.rs:3174-3233) implements the same: spawn-Err and
// wait-Err arms return -1.0 (run.rs:3206, 3213), else the exit code /
// sig+256+core-256 decode.  Like libc system() the mirror spawns /bin/sh by
// ABSOLUTE path with argv[0] = "sh" (Command::new("/bin/sh") + unix
// arg0("sh"), run.rs:3185-3191) rather than PATH-resolving "sh", so a
// stripped PATH (env -i PATH="") cannot change which sh runs or make the
// spawn fail where the C reference succeeds; argv[0] stays the literal "sh"
// so dash's not-found diagnostic (pinned by sy07) is byte-identical on both
// sides.  The spawn/wait-failure arms are not
// e2e-reachable in this environment (glibc system() execs /bin/sh by
// absolute path and /bin/sh is healthy; the provenance note below records
// the host-libc caveat that prevents any golden from ever pinning 0 vs -1);
// every DECODE arm is pinned byte-for-byte below.
//
// The upstream regression fixture for this behavior is bugs-fixed/
// system-status.awk (+ .ok expecting 42/257/518 on a core-enabled Linux,
// .ok2 expecting 42/257/262 on macOS/no-core).  sy01 mirrors its BEGIN block
// text exactly; in THIS environment (ambient ulimit -c 0, /bin/sh -> dash)
// the fixture's plain `kill -ABRT $$` dumps no core, so the third line is
// 262 — upstream's .ok2 regime (the reason .ok/.ok2 both exist upstream is
// precisely that the third value depends on the ambient core-dump policy).
// sy11 uses the self-normalizing command `ulimit -c unlimited; kill -ABRT
// $$` (the shell raises its own RLIMIT_CORE before dying), which this kernel
// answers with the WCOREDUMP bit -> 518 = 256 + SIGABRT(6) + 256, the .ok
// regime — so both upstream expectation files are pinned in this suite.
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (/tmp/chorus/
// awk-systemstatus-ref/a.out, built 2026-09-05 from the C worktree
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view at commit
// 230a480b, "Fix exit status of system on MacOS.", make a.out, CFLAGS
// "-g -O2", version 20231124) on the identical program text (program passed
// as the single argv argument, exactly as these tests invoke the mirror):
// stdout, stderr and exit code match byte-for-byte for every case below —
// 11/11 programs, 0 divergences (capture harness /tmp/chorus/syscap/
// system_capture.sh, run 2026-09-05, LC_ALL=C, fresh scratch cwd per side,
// kernel core_pattern=core, /bin/sh -> dash).  The C worktree HEAD has since
// advanced to 0096fa6 ("Fix after review comment.") and the suite was
// RE-VERIFIED at that commit on 2026-09-05: the C reference was rebuilt from
// the per-unit C view at HEAD 0096fa6 (/tmp/chorus/awkbuild-0096fa6/a.out,
// make CFLAGS "-g -O2", version 20231124) and all 11 programs were re-run
// against the mirror — again 11/11 byte-identical stdout/stderr/exit
// (capture driver /tmp/chorus/syscap2/capture_0096fa6.py).  This is exactly
// what `git -C <view> diff 230a480b 0096fa6 -- run.c` predicts: the diff is
// only the two-line estatus change above, and the e2e-reachable decode arms
// are identical between the commits.  The unit's ONLY behavioural delta —
// the system() == -1 failure arm — is NOT e2e-reachable in this environment
// (/bin/sh is healthy), and on this host (glibc 2.39) spawn-creation failure
// does not even produce system() == -1: posix_spawn EAGAIN is mapped by
// system() to W_EXITCODE(127,0) (verified with strace and a raw system()
// probe under RLIMIT_NPROC pressure: C awk prints s=127; system() == -1
// needs a waitpid failure or the EAGAIN/ENOMEM -> -1 handling added in
// glibc >= 2.40).  No golden here can therefore distinguish the 0 of 230a480
// from the -1 of 0096fa6; the mirror's -1.0 arms (run.rs:3206/3213) are the
// faithful translation of the 0096fa6 code and comments.  The only stderr
// bytes in this suite come from dash itself ("sh: 1: ... not found"), whose
// argv0 is the literal "sh" on both sides — identical for the C reference
// and the mirror, so no %BIN% substitution is needed here (the sh message is
// dash-specific; on a bash-as-/bin/sh host sy07's stderr pin would differ,
// so re-capture from the C reference before porting).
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
            "chorus-awk-sy-{}-{}-{}",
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

fn run_awk(dir: &Path, args: &[&[u8]], stdin: &[u8]) -> Output {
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

fn subst_bin(template: &[u8]) -> Vec<u8> {
    let marker = b"%BIN%";
    let mut out = Vec::new();
    let mut i = 0;
    while i < template.len() {
        if template[i..].starts_with(marker) {
            out.extend_from_slice(bin().as_bytes());
            i += marker.len();
        } else {
            out.push(template[i]);
            i += 1;
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Upstream fixture mirror: the exact BEGIN-block text of bugs-fixed/
// system-status.awk (three labeled system() status probes plus the core-file
// cleanup).  All three lines C-verified in THIS environment.
// ---------------------------------------------------------------------------

#[test]
fn sy01_upstream_fixture_three_status_lines() {
    // C-verified: 'BEGIN { status = system("exit 42"); print "normal status",
    // status; status = system("kill -HUP $$"); print "death by signal
    // status", status; status = system("kill -ABRT $$"); print "death by
    // signal with core dump status", status; system("rm -f core*") }'
    // (C exit 0).  Environment: ambient RLIMIT_CORE is 0 and the fixture's
    // ABRT probe does not raise it, so no core is dumped and the third line
    // is 262 = 256 + SIGABRT(6) — the fixture's .ok2 (macOS / no-core) regime
    // (upstream .ok pins 518 for a core-enabled Linux; sy11 covers that
    // regime with a self-normalizing ulimit raise).
    let dir = TempDir::new("sy01");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { status = system(\x22exit 42\x22); print \x22normal status\x22, status; status = system(\x22kill -HUP $$\x22); print \x22death by signal status\x22, status; status = system(\x22kill -ABRT $$\x22); print \x22death by signal with core dump status\x22, status; system(\x22rm -f core*\x22) }"],
        b"",
    );
    assert_case(
        "sy01",
        0,
        b"normal status 42\x0adeath by signal status 257\x0adeath by signal with core dump status 262\x0a",
        b"",
        &out,
    );
}

// ---------------------------------------------------------------------------
// WIFEXITED decode: the child's exit code, across the status range edges
// (0, 1, 7, 255) and through a nested sh -c.  All C-verified.
// ---------------------------------------------------------------------------

#[test]
fn sy02_exit_zero() {
    // C-verified: awk 'BEGIN { s = system("exit 0"); print "s0=" s }'
    // (C exit 0) -> "s0=0".
    let dir = TempDir::new("sy02");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = system(\x22exit 0\x22); print \x22s0=\x22 s }"],
        b"",
    );
    assert_case("sy02", 0, b"s0=0\x0a", b"", &out);
}

#[test]
fn sy03_exit_one() {
    // C-verified: awk 'BEGIN { s = system("exit 1"); print "s1=" s }'
    // (C exit 0) -> "s1=1".
    let dir = TempDir::new("sy03");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = system(\x22exit 1\x22); print \x22s1=\x22 s }"],
        b"",
    );
    assert_case("sy03", 0, b"s1=1\x0a", b"", &out);
}

#[test]
fn sy04_exit_seven() {
    // C-verified: awk 'BEGIN { s = system("exit 7"); print "s7=" s }'
    // (C exit 0) -> "s7=7".
    let dir = TempDir::new("sy04");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = system(\x22exit 7\x22); print \x22s7=\x22 s }"],
        b"",
    );
    assert_case("sy04", 0, b"s7=7\x0a", b"", &out);
}

#[test]
fn sy05_exit_255_wraps_to_exit_code() {
    // C-verified: awk 'BEGIN { s = system("exit 255"); print "s255=" s }'
    // (C exit 0) -> "s255=255".  WEXITSTATUS decode of the 16-bit raw status
    // (65280): the printed value is the low 8 bits, NOT the raw status — the
    // exact bug class the fixture's comment describes ("Unmodified nawk
    // prints the 16 bit exit status divided by 256 ... using floating point
    // arithmetic, yielding strange results").
    let dir = TempDir::new("sy05");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = system(\x22exit 255\x22); print \x22s255=\x22 s }"],
        b"",
    );
    assert_case("sy05", 0, b"s255=255\x0a", b"", &out);
}

#[test]
fn sy06_nested_sh_child_exit_code() {
    // C-verified: awk 'BEGIN { s = system("sh -c '\''exit 7'\''");
    // print "child7=" s }' (C exit 0) -> "child7=7".  A compound command
    // whose status is a normal child exit: the OUTER sh exits with the inner
    // child's code 7, so WIFEXITED(7) -> 7.
    let dir = TempDir::new("sy06");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = system(\x22sh -c 'exit 7'\x22); print \x22child7=\x22 s }"],
        b"",
    );
    assert_case("sy06", 0, b"child7=7\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// Shell command-not-found: sh exits 127, dash's diagnostic goes to awk's
// stderr.  Byte pattern C-verified against the same /bin/sh both sides run.
// ---------------------------------------------------------------------------

#[test]
fn sy07_cmd_not_found_reports_127() {
    // C-verified: awk 'BEGIN { s = system("definitely_no_such_cmd_9f3k");
    // print "nf=" s }' (C exit 0).  dash (argv0 "sh", line 1 of the -c
    // script) reports the not-found diagnostic on stderr and exits 127;
    // system()'s WIFEXITED decode reports 127.  stdout "nf=127"; stderr
    // "sh: 1: definitely_no_such_cmd_9f3k: not found" (identical on both
    // sides: sh's argv0 is the literal "sh", never the awk binary path, so
    // the %BIN% normalization is a no-op pass-through here).
    let dir = TempDir::new("sy07");
    let want_err = subst_bin(b"sh: 1: definitely_no_such_cmd_9f3k: not found\x0a");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = system(\x22definitely_no_such_cmd_9f3k\x22); print \x22nf=\x22 s }"],
        b"",
    );
    assert_case("sy07", 0, b"nf=127\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// awk-level semantics: the program continues after system(), awk's own exit
// stays 0, and the returned status flows through awk's numeric printing
// (OFMT %g) as a number, not a string.
// ---------------------------------------------------------------------------

#[test]
fn sy08_awk_continues_after_system_and_exits_zero() {
    // C-verified: awk 'BEGIN { s = system("exit 42"); print "cont=" s;
    // print "after" }' (C exit 0).  system() does not terminate the awk
    // program and does not change awk's own exit status: stdout "cont=42"
    // then "after", awk exits 0 even though the child exited 42.
    let dir = TempDir::new("sy08");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = system(\x22exit 42\x22); print \x22cont=\x22 s; print \x22after\x22 }"],
        b"",
    );
    assert_case("sy08", 0, b"cont=42\x0aafter\x0a", b"", &out);
}

#[test]
fn sy09_status_is_numeric_through_ofmt() {
    // C-verified: awk 'BEGIN { s = system("exit 5"); print s / 2; printf
    // "%g\n", s }' (C exit 0) -> "2.5" then "5".  The returned status is a
    // NUMBER: arithmetic works on it (s / 2 = 2.5) and print/printf render it
    // through awk's numeric formatting (OFMT %g renders the integer 5 as
    // "5", not "5.00000").
    let dir = TempDir::new("sy09");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = system(\x22exit 5\x22); print s / 2; printf \x22%g\\n\x22, s }"],
        b"",
    );
    assert_case("sy09", 0, b"2.5\x0a5\x0a", b"", &out);
}

// ---------------------------------------------------------------------------
// WIFSIGNALED decode: signal death without core (HUP, 257) and with core
// (ABRT under a self-raised unlimited core limit, 518 — the WCOREDUMP bit).
// ---------------------------------------------------------------------------

#[test]
fn sy10_signal_hup_no_core_257() {
    // C-verified: awk 'BEGIN { s = system("kill -HUP $$"); print "hup=" s }'
    // (C exit 0) -> "hup=257".  `$$` is the PID of the sh run by system();
    // dash's kill builtin HUP-kills that sh.  SIGHUP's default action never
    // dumps core, so the decode is WTERMSIG(1) + 256 = 257 regardless of the
    // ambient core-dump policy.
    let dir = TempDir::new("sy10");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = system(\x22kill -HUP $$\x22); print \x22hup=\x22 s }"],
        b"",
    );
    assert_case("sy10", 0, b"hup=257\x0a", b"", &out);
}

#[test]
fn sy11_signal_abrt_core_dump_518() {
    // C-verified: awk 'BEGIN { s = system("ulimit -c unlimited; kill -ABRT
    // $$"); print "abrt=" s; system("rm -f core*") }' (C exit 0) ->
    // "abrt=518".  The command self-raises RLIMIT_CORE to unlimited before
    // SIGABRT-killing its own sh (self-normalizing: immune to the ambient
    // ulimit -c 0), the kernel writes the core and sets the WCOREDUMP bit,
    // so the decode is WTERMSIG(6) + 256 + 256 = 518 — the .ok regime of the
    // upstream fixture.  This is the branch the plain fixture text reaches
    // only on a core-enabled host (see sy01); the trailing rm keeps the
    // scratch dir clean (the TempDir drop would remove any leftover core
    // anyway).
    let dir = TempDir::new("sy11");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { s = system(\x22ulimit -c unlimited; kill -ABRT $$\x22); print \x22abrt=\x22 s; system(\x22rm -f core*\x22) }"],
        b"",
    );
    assert_case("sy11", 0, b"abrt=518\x0a", b"", &out);
}
