// Durable integration tests for the `awk` binary (crate `awk`).
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit ed43b8f6bf63a,
// "fix issue #249 don't try to read or write a directory",
// /tmp/chorus/awkbuild-ed43b8f/a.out, built 2026-09-05) on the identical
// input.  The C binary was run from a FRESH temp cwd whose fixtures are
// recreated by this file's own helper (a directory "d", a symlink "dlink" ->
// "d", and a regular file "f.txt"), so the only path-dependent bytes in any
// message are the binary's own argv0, which C emits as `cmdname` (lib.c
// FATAL/WARNING, main.c:142 cmdname = argv[0]); the templates below use the
// %BIN% marker exactly like the sibling test files and substitute the real
// binary path at runtime.  Pre-fix discrimination was verified against the
// PARENT-commit C binary /tmp/chorus/awkbuild-5c261eb/a.out: on
// `getline < "d"` (dir) the parent prints r=0 plus the stderr warning
// `...: i/o error occurred on d` + ` source line number 1` (latched EISDIR
// surfaced by closeall), while THIS unit's C prints r=-1 with EMPTY stderr,
// exit 0 — every od0x test below pins a post-fix byte sequence.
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

/// Standard fixture set for this unit, mirroring the C-capture cwd:
/// directory "d", symlink "dlink" -> "d", regular file "f.txt" (2 lines).
fn write_fixtures(dir: &Path, with_dash_dir: bool) {
    std::fs::create_dir_all(dir.join("d")).unwrap();
    #[cfg(unix)]
    {
        let _ = std::fs::remove_file(dir.join("dlink"));
        std::os::unix::fs::symlink("d", dir.join("dlink")).unwrap();
    }
    std::fs::write(dir.join("f.txt"), b"hello world\x0asecond line\x0a").unwrap();
    if with_dash_dir {
        // a DIRECTORY literally named "-" (od17: stat fires before the
        // "-"-means-stdin dispatch in openfile's LT arm)
        std::fs::create_dir_all(dir.join("-")).unwrap();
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

// ---------------------------------------------------------------------------
// post-fix semantics of openfile (C run.c:2293-2296, commit ed43b8f6):
//   fflush(stdout);
//   /* don't try to read or write a directory */
//   if (a == LT || a == GT || a == APPEND)
//       if (stat(s, &sbuf) == 0 && S_ISDIR(sbuf.st_mode))
//               return NULL;
// ... so a direct-file open whose name is an EXISTING directory fails before
// any fopen: getline < dir returns -1 (openfile NULL, awkgetline run.c:424
// n = -1) with NO files[] slot (no closeall "i/o error occurred" WARNING),
// and print > dir / >> dir hit redirect's FATAL "can't open file %s" (run.c
// 2226), exit 2.  stat(2) follows symlinks, so dlink -> d and the trailing-
// slash form "d/" are rejected too; "-" is rejected when a directory named
// "-" exists in the cwd because the stat precedes the strcmp(s,"-") stdin
// dispatch; missing paths and non-directories fall through to fopen as before.
// ---------------------------------------------------------------------------

#[test]
fn od01_getline_dir_returns_minus1_no_stderr() {
    // C-verified command: awk 'BEGIN{ r=(getline < "d"); print "r=" r; exit }'   (C exit 0)
    // the fix commit: getline < existing directory -> r=-1, EMPTY stderr (no
    // slot is created, so closeall can no longer emit the old "i/o error
    // occurred on d" warning that the parent commit printed), exit 0
    let dir = TempDir::new("od01_getline_dir_returns_minus1");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline < \x22d\x22); print \x22r=\x22 r; exit }"], b"", None, None);
    assert_case("od01_getline_dir_returns_minus1", 0, b"r=-1\x0a", &want_err, &out);
}

#[test]
fn od02_getline_dir_var_untouched() {
    // C-verified command: awk 'BEGIN{ r=(getline v < "d"); print "r=" r, "v=" v; exit }'   (C exit 0)
    // the target variable stays untouched when the getline < dir open fails
    let dir = TempDir::new("od02_getline_dir_var_untouched");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline v < \x22d\x22); print \x22r=\x22 r, \x22v=\x22 v; exit }"], b"", None, None);
    assert_case("od02_getline_dir_var_untouched", 0, b"r=-1 v=\x0a", &want_err, &out);
}

#[test]
fn od03_getline_absolute_dir_tmp() {
    // C-verified command: awk 'BEGIN{ r=(getline < "/tmp"); print "r=" r; exit }'   (C exit 0)
    // absolute path to an always-existing directory is rejected the same way
    // (the conductor's behavioural fact used "/some/existing/dir"; /tmp is the
    // portable always-directory stand-in)
    let dir = TempDir::new("od03_getline_absolute_dir_tmp");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline < \x22/tmp\x22); print \x22r=\x22 r; exit }"], b"", None, None);
    assert_case("od03_getline_absolute_dir_tmp", 0, b"r=-1\x0a", &want_err, &out);
}

#[test]
fn od04_getline_dot_dir() {
    // C-verified command: awk 'BEGIN{ r=(getline < "."); print "r=" r; exit }'   (C exit 0)
    // "." is an existing directory in every cwd -> -1
    let dir = TempDir::new("od04_getline_dot_dir");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline < \x22.\x22); print \x22r=\x22 r; exit }"], b"", None, None);
    assert_case("od04_getline_dot_dir", 0, b"r=-1\x0a", &want_err, &out);
}

#[test]
fn od05_print_gt_dir_fatal() {
    // C-verified command: awk 'BEGIN{ print "x" > "d"; exit }'   (C exit 2)
    // print > directory: openfile returns NULL -> redirect FATAL
    // "can't open file d" + " source line number 1", exit 2 (byte-identical
    // pre- and post-fix on Linux where fopen(dir,"w") already failed EISDIR)
    let dir = TempDir::new("od05_print_gt_dir_fatal");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"%BIN%: can't open file d\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22x\x22 > \x22d\x22; exit }"], b"", None, None);
    assert_case("od05_print_gt_dir_fatal", 2, b"", &want_err, &out);
}

#[test]
fn od06_print_app_dir_fatal() {
    // C-verified command: awk 'BEGIN{ print "x" >> "d"; exit }'   (C exit 2)
    // print >> directory: same FATAL (APPEND mode is stat-checked too)
    let dir = TempDir::new("od06_print_app_dir_fatal");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"%BIN%: can't open file d\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22x\x22 >> \x22d\x22; exit }"], b"", None, None);
    assert_case("od06_print_app_dir_fatal", 2, b"", &want_err, &out);
}

#[test]
fn od07_print_gt_absolute_dir_fatal() {
    // C-verified command: awk 'BEGIN{ print "x" > "/tmp"; exit }'   (C exit 2)
    let dir = TempDir::new("od07_print_gt_absolute_dir_fatal");
    let want_err = subst_bin(b"%BIN%: can't open file /tmp\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22x\x22 > \x22/tmp\x22; exit }"], b"", None, None);
    assert_case("od07_print_gt_absolute_dir_fatal", 2, b"", &want_err, &out);
}

#[test]
fn od08_print_gt_dot_fatal() {
    // C-verified command: awk 'BEGIN{ print "x" > "."; exit }'   (C exit 2)
    let dir = TempDir::new("od08_print_gt_dot_fatal");
    let want_err = subst_bin(b"%BIN%: can't open file .\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22x\x22 > \x22.\x22; exit }"], b"", None, None);
    assert_case("od08_print_gt_dot_fatal", 2, b"", &want_err, &out);
}

#[test]
fn od09_getline_missing_still_minus1() {
    // C-verified command: awk 'BEGIN{ r=(getline v < "no-such.txt"); print "r=" r, "v=" v; exit }'   (C exit 0)
    // missing path: stat fails (ENOENT) so the fopen(ENOENT)->NULL path still
    // reports -1 with no stderr — unchanged by this commit
    let dir = TempDir::new("od09_getline_missing_still_minus1");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline v < \x22no-such.txt\x22); print \x22r=\x22 r, \x22v=\x22 v; exit }"], b"", None, None);
    assert_case("od09_getline_missing_still_minus1", 0, b"r=-1 v=\x0a", &want_err, &out);
}

#[test]
fn od10_getline_regular_file_still_works() {
    // C-verified command: awk 'BEGIN{ r=(getline v < "f.txt"); print "r=" r, "v=" v; exit }'   (C exit 0)
    // existing regular file is NOT rejected — only directories are
    let dir = TempDir::new("od10_getline_regular_file_still_works");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline v < \x22f.txt\x22); print \x22r=\x22 r, \x22v=\x22 v; exit }"], b"", None, None);
    assert_case("od10_getline_regular_file_still_works", 0, b"r=1 v=hello world\x0a", &want_err, &out);
}

#[test]
fn od11_print_gt_regular_file_works() {
    // C-verified command: awk 'BEGIN{ print "x" > "out.txt"; print "done"; exit }'   (C exit 0)
    // print > regular file unaffected; closeall flush lands "x\n" in the file
    let dir = TempDir::new("od11_print_gt_regular_file_works");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22x\x22 > \x22out.txt\x22; print \x22done\x22; exit }"], b"", None, None);
    assert_case("od11_print_gt_regular_file_works", 0, b"done\x0a", &want_err, &out);
    let gotf = std::fs::read(dir.path().join("out.txt")).unwrap_or_default();
    assert_eq!(gotf, b"x\x0a", "file out.txt content mismatch");
}

#[test]
fn od12_print_app_regular_file_appends() {
    // C-verified command: awk 'BEGIN{ print "l1" >> "app.txt"; print "l2" >> "app.txt"; exit }'   (C exit 0)
    // >> append to a regular file unaffected
    let dir = TempDir::new("od12_print_app_regular_file_appends");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22l1\x22 >> \x22app.txt\x22; print \x22l2\x22 >> \x22app.txt\x22; exit }"], b"", None, None);
    assert_case("od12_print_app_regular_file_appends", 0, b"", &want_err, &out);
    let gotf = std::fs::read(dir.path().join("app.txt")).unwrap_or_default();
    assert_eq!(gotf, b"l1\x0al2\x0a", "file app.txt content mismatch");
}

#[test]
fn od13_symlink_to_dir_rejected_getline() {
    // C-verified command: awk 'BEGIN{ r=(getline < "dlink"); print "r=" r; exit }'   (C exit 0)
    // stat(2) follows symlinks: dlink -> d is a directory -> r=-1, no stderr
    let dir = TempDir::new("od13_symlink_to_dir_rejected_getline");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline < \x22dlink\x22); print \x22r=\x22 r; exit }"], b"", None, None);
    assert_case("od13_symlink_to_dir_rejected_getline", 0, b"r=-1\x0a", &want_err, &out);
}

#[test]
fn od14_symlink_to_dir_rejected_print() {
    // C-verified command: awk 'BEGIN{ print "x" > "dlink"; exit }'   (C exit 2)
    // symlink to a directory: FATAL "can't open file dlink", exit 2
    let dir = TempDir::new("od14_symlink_to_dir_rejected_print");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"%BIN%: can't open file dlink\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22x\x22 > \x22dlink\x22; exit }"], b"", None, None);
    assert_case("od14_symlink_to_dir_rejected_print", 2, b"", &want_err, &out);
}

#[test]
fn od15_trailing_slash_dir_rejected_getline() {
    // C-verified command: awk 'BEGIN{ r=(getline < "d/"); print "r=" r; exit }'   (C exit 0)
    // stat("d/") resolves through the trailing slash -> directory -> -1
    let dir = TempDir::new("od15_trailing_slash_dir_rejected_getline");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline < \x22d/\x22); print \x22r=\x22 r; exit }"], b"", None, None);
    assert_case("od15_trailing_slash_dir_rejected_getline", 0, b"r=-1\x0a", &want_err, &out);
}

#[test]
fn od16_trailing_slash_dir_rejected_print() {
    // C-verified command: awk 'BEGIN{ print "x" > "d/"; exit }'   (C exit 2)
    // FATAL names the name exactly as written: "can't open file d/"
    let dir = TempDir::new("od16_trailing_slash_dir_rejected_print");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"%BIN%: can't open file d/\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ print \x22x\x22 > \x22d/\x22; exit }"], b"", None, None);
    assert_case("od16_trailing_slash_dir_rejected_print", 2, b"", &want_err, &out);
}

#[test]
fn od17_dash_dir_in_cwd_rejected() {
    // C-verified command: awk 'BEGIN{ r=(getline v < "-"); print "r=" r, "v=" v; exit }'   (C exit 0)
    // when a DIRECTORY named "-" exists in the cwd, the stat fires BEFORE the
    // strcmp(s,"-")-means-stdin dispatch in openfile's LT arm, so getline < "-"
    // returns -1 even though stdin carries a record (proving stdin is NOT read)
    let dir = TempDir::new("od17_dash_dir_in_cwd_rejected");
    write_fixtures(dir.path(), true);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline v < \x22-\x22); print \x22r=\x22 r, \x22v=\x22 v; exit }"], b"stdin-line\x0a", None, None);
    assert_case("od17_dash_dir_in_cwd_rejected", 0, b"r=-1 v=\x0a", &want_err, &out);
}

#[test]
fn od18_dash_means_stdin_without_dir() {
    // C-verified command: awk 'BEGIN{ r=(getline v < "-"); print "r=" r, "v=" v; exit }'   (C exit 0)
    // control: with NO directory named "-" in the cwd, getline < "-" still
    // means stdin (r=1, v=stdin-line) — the pre-fix dispatch is preserved for
    // non-directory names; only the directory case is newly rejected
    let dir = TempDir::new("od18_dash_means_stdin_without_dir");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline v < \x22-\x22); print \x22r=\x22 r, \x22v=\x22 v; exit }"], b"stdin-line\x0a", None, None);
    assert_case("od18_dash_means_stdin_without_dir", 0, b"r=1 v=stdin-line\x0a", &want_err, &out);
}

#[test]
fn od19_getline_dir_twice_no_slot_no_warning() {
    // C-verified command: awk 'BEGIN{ r1=(getline < "d"); r2=(getline < "d"); print "r1=" r1, "r2=" r2; exit }'   (C exit 0)
    // a failed directory open creates NO files[] slot, so a second attempt
    // fails identically and closeall at exit has no latched-error stream to
    // warn about: r1=-1 r2=-1, EMPTY stderr, exit 0 (the pre-fix emulation
    // left an EISDIR-latched slot that surfaced "i/o error occurred on d")
    let dir = TempDir::new("od19_getline_dir_twice_no_slot_no_warning");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r1=(getline < \x22d\x22); r2=(getline < \x22d\x22); print \x22r1=\x22 r1, \x22r2=\x22 r2; exit }"], b"", None, None);
    assert_case("od19_getline_dir_twice_no_slot_no_warning", 0, b"r1=-1 r2=-1\x0a", &want_err, &out);
}

#[test]
fn od20_getline_dir_then_close_minus1() {
    // C-verified command: awk 'BEGIN{ r=(getline < "d"); print "r=" r, "c=" close("d"); exit }'   (C exit 0)
    // close() of the directory name after the failed getline finds no slot:
    // returns -1 (never-opened semantics), no error, exit 0
    let dir = TempDir::new("od20_getline_dir_then_close_minus1");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline < \x22d\x22); print \x22r=\x22 r, \x22c=\x22 close(\x22d\x22); exit }"], b"", None, None);
    assert_case("od20_getline_dir_then_close_minus1", 0, b"r=-1 c=-1\x0a", &want_err, &out);
}

#[test]
fn od21_close_twice_after_failed_getline() {
    // C-verified command: awk 'BEGIN{ r=(getline < "d"); print "c1=" close("d"), "c2=" close("d"); exit }'   (C exit 0)
    // both closes of the never-opened directory name return -1
    let dir = TempDir::new("od21_close_twice_after_failed_getline");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline < \x22d\x22); print \x22c1=\x22 close(\x22d\x22), \x22c2=\x22 close(\x22d\x22); exit }"], b"", None, None);
    assert_case("od21_close_twice_after_failed_getline", 0, b"c1=-1 c2=-1\x0a", &want_err, &out);
}

#[test]
fn od22_special_file_devnull_unaffected() {
    // C-verified command: awk 'BEGIN{ r=(getline v < "/dev/null"); print "r=" r, "v=" v; exit }'   (C exit 0)
    // non-directory special files still open: /dev/null reads to EOF -> r=0
    // (S_ISDIR is false for a char device, so the stat gate lets it through)
    let dir = TempDir::new("od22_special_file_devnull_unaffected");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline v < \x22/dev/null\x22); print \x22r=\x22 r, \x22v=\x22 v; exit }"], b"", None, None);
    assert_case("od22_special_file_devnull_unaffected", 0, b"r=0 v=\x0a", &want_err, &out);
}

#[test]
fn od23_dir_getline_inside_main_rule() {
    // C-verified command: awk '{ r=(getline < "d"); print NR ": r=" r; exit }'   (C exit 0)
    // stdin: "one\ntwo\n" — getline < dir fails the same way mid-main-loop,
    // after record 1 has been consumed (NR is 1), exit 0, no stderr
    let dir = TempDir::new("od23_dir_getline_inside_main_rule");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"{ r=(getline < \x22d\x22); print NR \x22: r=\x22 r; exit }"], b"one\x0atwo\x0a", None, None);
    assert_case("od23_dir_getline_inside_main_rule", 0, b"1: r=-1\x0a", &want_err, &out);
}

#[test]
fn od24_print_dir_after_successful_file_getline() {
    // C-verified command: awk 'BEGIN{ r=(getline v < "f.txt"); print "x" > "d"; exit }'   (C exit 2)
    // interleaving: after a successful getline registered the f.txt slot, the
    // directory open must still be rejected by the new stat gate -> FATAL
    // "can't open file d", exit 2 (a buggy placement after the slot logic
    // would either reuse f.txt's name or skip the gate and diverge here)
    let dir = TempDir::new("od24_print_dir_after_successful_file_getline");
    write_fixtures(dir.path(), false);
    let want_err = subst_bin(b"%BIN%: can't open file d\x0a source line number 1\x0a");
    let out = run_awk(dir.path(), &[b"BEGIN{ r=(getline v < \x22f.txt\x22); print \x22x\x22 > \x22d\x22; exit }"], b"", None, None);
    assert_case("od24_print_dir_after_successful_file_getline", 2, b"", &want_err, &out);
}
