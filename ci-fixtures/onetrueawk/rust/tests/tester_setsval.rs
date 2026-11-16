// Durable integration tests for the `awk` binary (crate `awk`) covering the
// semantics of unit 8fd1d697664f ("resolved conflicts in description, release
// date.", version 20220530): the May-23-2022 leak fix (FIXES) that deleted
// tran.c's `static void setfree` and made `setsval` clear
// `vp->tval &= ~(NUM|DONTFREE|CONVC|CONVO)` unconditionally, so repeated
// string assignment to the eight built-in string-view variables (FS, RS, OFS,
// ORS, OFMT, CONVFMT, FILENAME, SUBSEP) no longer marks the freshly allocated
// string DONTFREE.
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit 8fd1d697664f,
// "version 20220530") on the identical input, stdout/stderr/exit byte-for-
// byte.  The C reference sits at <c-view>/a.out (the C worktree
// /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view); the stale
// /tmp/chorus/awkbuild/a.out (20211208) must NOT be used.  argv0 appears only
// in messages; the tests substitute the real binary path at runtime.
//
// NOTE on observability of the leak fix: freeing vs. not freeing the replaced
// built-in strings is a memory-management change and is NOT observable through
// stdout/stderr/exit on the Rust mirror (owned values; DONTFREE is pure flag
// state — see the in-module flag tests in src/tran.rs).  These integration
// tests therefore pin the interpreter behaviour around the changed code paths
// (repeated special assignment interleaved with splitting / record building /
// number formatting / NF), and sp23 pins the mirror's fmt-cache reconversion
// semantic where the current C reference diverges (documented in that test).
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
    // The awk process may exit WITHOUT consuming stdin: a program with only a
    // BEGIN block (sp21's shape, C-verified as such) never enters the record
    // loop, so the child can close its stdin pipe before this write lands.
    // EPIPE on the stdin transport is then the child's own doing, not a test
    // failure — the exit-code/stdout/stderr assertions below still pin the
    // behavior.  Any other write error is a real harness failure.
    if let Err(e) = child.stdin.as_mut().unwrap().write_all(stdin) {
        assert_eq!(
            e.kind(),
            std::io::ErrorKind::BrokenPipe,
            "writing awk stdin: {e}"
        );
    }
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
// FS / RS: repeated string assignment interleaved with field splitting and
// record reads (the leak-fix scenario of FIXES "May 23, 2022").
// ---------------------------------------------------------------------------

#[test]
fn sp01_fs_double_assign_then_split() {
    // C-verified command: awk 'BEGIN { FS = ","; FS = ":" } { print $1 "|" $2 "|" $3 }'
    // (stdin "a,b:c:d\n", C exit 0).  FS is string-assigned TWICE before any
    // field access — the exact "allocated string erroneously marked DONTFREE"
    // scenario — then the record is split on the second separator.
    let dir = TempDir::new("sp01");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { FS = \",\"; FS = \":\" } { print $1 \"|\" $2 \"|\" $3 }"],
        b"a,b:c:d\x0a",
        None,
        None,
    );
    assert_case("sp01", 0, b"a,b|c|d\x0a", &want_err, &out);
}

#[test]
fn sp02_fs_reassign_between_records() {
    // C-verified: awk 'BEGIN { FS = "," } { print "rec" NR "=" $1 "|" $2;
    // if (NR == 1) FS = ":" }' (stdin "a,b\nx:y\nz:w\n", C exit 0).  FS is
    // string-assigned after record 1 is split; records 2-3 must split on the
    // new separator.
    let dir = TempDir::new("sp02");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { FS = \",\" } { print \"rec\" NR \"=\" $1 \"|\" $2; if (NR == 1) FS = \":\" }"],
        b"a,b\x0ax:y\x0az:w\x0a",
        None,
        None,
    );
    assert_case(
        "sp02",
        0,
        b"rec1=a|b\x0arec2=x|y\x0arec3=z|w\x0a",
        &want_err,
        &out,
    );
}

#[test]
fn sp03_fs_empty_string_char_split() {
    // C-verified: awk 'BEGIN { FS = "x"; FS = "" } { print NF, $1, $NF }'
    // (stdin "abcd\n", C exit 0).  FS="x" then FS="" (per-char split) — a
    // second string assignment on the special, then per-character splitting.
    let dir = TempDir::new("sp03");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { FS = \"x\"; FS = \"\" } { print NF, $1, $NF }"],
        b"abcd\x0a",
        None,
        None,
    );
    assert_case("sp03", 0, b"4 a d\x0a", &want_err, &out);
}

#[test]
fn sp04_fs_self_assign() {
    // C-verified: awk 'BEGIN { FS = "a"; FS = FS; FS = "b"; print FS }'
    // (C exit 0).  setsval must copy before freeing (self-assignment safety)
    // and repeated assignment must leave the final separator.
    let dir = TempDir::new("sp04");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { FS = \"a\"; FS = FS; FS = \"b\"; print FS }"],
        b"",
        None,
        None,
    );
    assert_case("sp04", 0, b"b\x0a", &want_err, &out);
}

#[test]
fn sp05_rs_double_assign_then_read() {
    // C-verified: awk 'BEGIN { RS = "x"; RS = ";" } { print NR ":" $0 }
    // END { print "done" }' (stdin "p;q;r", C exit 0).  RS string-assigned
    // twice before any record is read.
    let dir = TempDir::new("sp05");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { RS = \"x\"; RS = \";\" } { print NR \":\" $0 } END { print \"done\" }"],
        b"p;q;r",
        None,
        None,
    );
    assert_case("sp05", 0, b"1:p\x0a2:q\x0a3:r\x0adone\x0a", &want_err, &out);
}

#[test]
fn sp06_rs_reassign_mid_stream() {
    // C-verified: awk 'BEGIN { RS = ";" } { print NR ":" $0; if (NR == 1)
    // RS = "!" }' (stdin "a;b!c;d!e", C exit 0).  RS string-assigned between
    // records; the remaining input is re-segmented with the new separator.
    let dir = TempDir::new("sp06");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { RS = \";\" } { print NR \":\" $0; if (NR == 1) RS = \"!\" }"],
        b"a;b!c;d!e",
        None,
        None,
    );
    assert_case("sp06", 0, b"1:a\x0a2:b\x0a3:c;d\x0a4:e\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// OFS / ORS: $0 record rebuilding around OFS string assignment, ORS between
// records.
// ---------------------------------------------------------------------------

#[test]
fn sp07_rs_ors_reassign_mid_stream() {
    // C-verified: awk '{ print "r" NR "|" $0; if (NR == 1) { RS = "!"; ORS = "|" } }'
    // (stdin "l1\nl2\nl3", C exit 0).  ORS string-assigned between records;
    // the second record spans the remaining "l2\nl3" (RS has no "!" left).
    let dir = TempDir::new("sp07");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"{ print \"r\" NR \"|\" $0; if (NR == 1) { RS = \"!\"; ORS = \"|\" } }"],
        b"l1\x0al2\x0al3",
        None,
        None,
    );
    assert_case("sp07", 0, b"r1|l1\x0ar2|l2\x0al3|", &want_err, &out);
}

#[test]
fn sp08_ofs_recbld_clean_then_dirty() {
    // C-verified: awk '{ print $0; OFS = "-"; $2 = "X"; print $0 }'
    // (stdin "a b c\n", C exit 0).  OFS string-assigned while $0 is up to
    // date (no rebuild at assignment); the later $2 assignment dirties $0 and
    // the final print rebuilds it with the NEW OFS.
    let dir = TempDir::new("sp08");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"{ print $0; OFS = \"-\"; $2 = \"X\"; print $0 }"],
        b"a b c\x0a",
        None,
        None,
    );
    assert_case("sp08", 0, b"a b c\x0aa-X-c\x0a", &want_err, &out);
}

#[test]
fn sp09_ofs_assignment_recblds_dirty_record() {
    // C-verified: awk '{ $2 = "X"; OFS = "-"; print $0 }' (stdin "a b c\n",
    // C exit 0).  OFS string-assigned while $0 is DIRTY (after $2 = "X"):
    // setsval's `vp == ofsloc && !donerec` branch rebuilds $0 immediately,
    // with the still-old OFS (" "), so the record keeps spaces (the new "-"
    // only applies to later rebuilds).
    let dir = TempDir::new("sp09");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"{ $2 = \"X\"; OFS = \"-\"; print $0 }"],
        b"a b c\x0a",
        None,
        None,
    );
    assert_case("sp09", 0, b"a X c\x0a", &want_err, &out);
}

#[test]
fn sp10_ofs_multiple_rebuilds() {
    // C-verified: awk '{ $1 = $1; print $0 } { OFS = ","; $1 = $1; print $0 }
    // { OFS = ":"; $1 = $1; print $0 }' (stdin "a b c\n", C exit 0).  Three
    // OFS string assignments each followed by a forced $0 rebuild; the record
    // must re-join with the separator in force at rebuild time.
    let dir = TempDir::new("sp10");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"{ $1 = $1; print $0 } { OFS = \",\"; $1 = $1; print $0 } { OFS = \":\"; $1 = $1; print $0 }"],
        b"a b c\x0a",
        None,
        None,
    );
    assert_case("sp10", 0, b"a b c\x0aa,b,c\x0aa:b:c\x0a", &want_err, &out);
}

#[test]
fn sp11_ors_reassign_mid_stream() {
    // C-verified: awk '{ print NR; if (NR == 1) ORS = "!" }' (stdin "a\nb\n",
    // C exit 0).  ORS string-assigned after record 1's print; record 2's
    // print terminates with the new ORS.
    let dir = TempDir::new("sp11");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"{ print NR; if (NR == 1) ORS = \"!\" }"],
        b"a\x0ab\x0a",
        None,
        None,
    );
    assert_case("sp11", 0, b"1\x0a2!", &want_err, &out);
}

// ---------------------------------------------------------------------------
// OFMT / CONVFMT: output-format changes and the get_str_val re-conversion /
// fmt-cache path (C tran.c:431-520; DONTFREE consulted at tran.c:481).
// ---------------------------------------------------------------------------

#[test]
fn sp12_ofmt_convfmt_fmt_cache() {
    // C-verified: awk 'BEGIN { x = 1234.5678; OFMT = "%.1f"; print x;
    // CONVFMT = "%.2e"; s = x ""; print s; print x; OFMT = "%.3e"; print x;
    // print x; CONVFMT = "%.4f"; s2 = x ""; print s2; OFMT = "%.6g"; print x }'
    // (C exit 0).  Exercises the fmt-cache re-conversion rule end to end:
    // OFMT vs CONVFMT paths, cached-string re-conversion when the OTHER
    // format produced it, and no re-conversion when the same format text is
    // still current.  Each of the OFMT/CONVFMT strings here is assigned at
    // most once between conversions, so the C reference and the mirror agree
    // byte-for-byte (see sp23 for the multi-assignment allocator case).
    let dir = TempDir::new("sp12");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { x = 1234.5678; OFMT = \"%.1f\"; print x; CONVFMT = \"%.2e\"; s = x \"\"; print s; print x; OFMT = \"%.3e\"; print x; print x; CONVFMT = \"%.4f\"; s2 = x \"\"; print s2; OFMT = \"%.6g\"; print x }"],
        b"",
        None,
        None,
    );
    assert_case(
        "sp12",
        0,
        b"1234.6\x0a1.23e+03\x0a1234.6\x0a1.235e+03\x0a1.235e+03\x0a1234.5678\x0a1234.57\x0a",
        &want_err,
        &out,
    );
}

#[test]
fn sp13_convfmt_double_assign_before_first_use() {
    // C-verified: awk 'BEGIN { CONVFMT = "%.2f"; CONVFMT = "%.1f";
    // x = 2.0/3.0; print x "" }' (C exit 0).  Two CONVFMT string assignments
    // before the first conversion; the LAST assignment must win.
    let dir = TempDir::new("sp13");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { CONVFMT = \"%.2f\"; CONVFMT = \"%.1f\"; x = 2.0/3.0; print x \"\" }"],
        b"",
        None,
        None,
    );
    assert_case("sp13", 0, b"0.7\x0a", &want_err, &out);
}

#[test]
fn sp14_ofmt_numeric_assignment_stale_sval() {
    // C-verified: awk 'BEGIN { OFMT = 1; print 1/3 }' (C exit 0).  OFMT
    // assigned NUMERICALLY (setfval path — not touched by the leak fix): the
    // cell keeps its stale "%.6g" sval, which print still uses as the format.
    let dir = TempDir::new("sp14");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { OFMT = 1; print 1/3 }"],
        b"",
        None,
        None,
    );
    assert_case("sp14", 0, b"0.333333\x0a", &want_err, &out);
}

#[test]
fn sp15_ofmt_convfmt_literal_wrappers() {
    // C-verified: awk 'BEGIN { x = 1.25; OFMT = ">>%.2f<<"; print x;
    // CONVFMT = "[%.1f]"; print x "" }' (C exit 0).  Format strings carrying
    // literal bytes around the numeric directive; both conversion paths.
    let dir = TempDir::new("sp15");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { x = 1.25; OFMT = \">>%.2f<<\"; print x; CONVFMT = \"[%.1f]\"; print x \"\" }"],
        b"",
        None,
        None,
    );
    assert_case("sp15", 0, b">>1.25<<\x0a[1.2]\x0a", &want_err, &out);
}

#[test]
fn sp16_nf_assignment_truncate_extend() {
    // C-verified: awk '{ NF = 2; print "[" $0 "]"; NF = 4; print "[" $0 "]";
    // NF = "3"; print "[" $0 "]" }' (stdin "a b c d e\n", C exit 0).  NF
    // assignment truncates and extends $0; the last one is a STRING
    // assignment through setsval (the NF cell branch: getfval + setlastfld).
    let dir = TempDir::new("sp16");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"{ NF = 2; print \"[\" $0 \"]\"; NF = 4; print \"[\" $0 \"]\"; NF = \"3\"; print \"[\" $0 \"]\" }"],
        b"a b c d e\x0a",
        None,
        None,
    );
    assert_case("sp16", 0, b"[a b]\x0a[a b  ]\x0a[a b ]\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// FILENAME / SUBSEP: string assignment to the remaining specials.
// ---------------------------------------------------------------------------

#[test]
fn sp17_filename_assignment() {
    // C-verified: awk 'BEGIN { FILENAME = "q"; print "b:" FILENAME }
    // { print "r:" FILENAME; if (NR == 1) { FILENAME = "w"; print "m:" FILENAME } }
    // END { print "e:" FILENAME }' (stdin "s\n", C exit 0).  Reading stdin
    // does not overwrite the assigned FILENAME cell; the in-record assignment
    // sticks through END.
    let dir = TempDir::new("sp17");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { FILENAME = \"q\"; print \"b:\" FILENAME } { print \"r:\" FILENAME; if (NR == 1) { FILENAME = \"w\"; print \"m:\" FILENAME } } END { print \"e:\" FILENAME }"],
        b"s\x0a",
        None,
        None,
    );
    assert_case("sp17", 0, b"b:q\x0ar:q\x0am:w\x0ae:w\x0a", &want_err, &out);
}

#[test]
fn sp18_subsep_double_assign() {
    // C-verified: awk 'BEGIN { SUBSEP = ":"; SUBSEP = "@@";
    // a[1,2] = "v"; print a[1 SUBSEP 2]; print a["1@@2"]; a[3 SUBSEP 4] = "u";
    // print a[3,4] }' (C exit 0).  SUBSEP string-assigned twice; multi-
    // dimensional subscripts must use the final "@@" in both store and fetch.
    let dir = TempDir::new("sp18");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { SUBSEP = \":\"; SUBSEP = \"@@\"; a[1,2] = \"v\"; print a[1 SUBSEP 2]; print a[\"1@@2\"]; a[3 SUBSEP 4] = \"u\"; print a[3,4] }"],
        b"",
        None,
        None,
    );
    assert_case("sp18", 0, b"v\x0av\x0au\x0a", &want_err, &out);
}

#[test]
fn sp19_subsep_change_between_store_and_fetch() {
    // C-verified: awk 'BEGIN { SUBSEP = "#"; a[1,2] = "one"; SUBSEP = "@";
    // a[1,2] = "two"; print a[1 SUBSEP 2]; SUBSEP = "#"; print a[1 SUBSEP 2];
    // for (k in a) print "k=" k }' (C exit 0).  A SUBSEP change makes a fresh
    // subscript key; the old key stays reachable when SUBSEP is restored.
    let dir = TempDir::new("sp19");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { SUBSEP = \"#\"; a[1,2] = \"one\"; SUBSEP = \"@\"; a[1,2] = \"two\"; print a[1 SUBSEP 2]; SUBSEP = \"#\"; print a[1 SUBSEP 2]; for (k in a) print \"k=\" k }"],
        b"",
        None,
        None,
    );
    assert_case(
        "sp19",
        0,
        b"two\x0aone\x0ak=1@2\x0ak=1#2\x0a",
        &want_err,
        &out,
    );
}

// ---------------------------------------------------------------------------
// Mixed / command-line interplay.
// ---------------------------------------------------------------------------

#[test]
fn sp20_dash_f_then_program_fs_assignment() {
    // C-verified: awk -F, '{ FS = ";"; print $1 "|" $2 }' (stdin "a,b;c\n",
    // C exit 0).  -F, seeds FS; the in-program string assignment replaces it
    // before the first field access, so splitting uses ";".
    let dir = TempDir::new("sp20");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"-F,", b"{ FS = \";\"; print $1 \"|\" $2 }"],
        b"a,b;c\x0a",
        None,
        None,
    );
    assert_case("sp20", 0, b"a|b;c\x0a", &want_err, &out);
}

#[test]
fn sp21_all_specials_assigned() {
    // C-verified: awk 'BEGIN { FS=":"; RS="|"; OFS="^"; ORS="~\n";
    // OFMT="%.2f"; CONVFMT="%.1e"; SUBSEP="&"; print 1.0/3.0, 1000000;
    // a[1,2]=42; print a[1,2] }' (stdin "x:y|u:v", C exit 0).  One string
    // assignment to every one of the eight fix-touched specials in a single
    // program, then outputs that depend on OFS/ORS/OFMT/SUBSEP.
    let dir = TempDir::new("sp21");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { FS=\":\"; RS=\"|\"; OFS=\"^\"; ORS=\"~\\n\"; OFMT=\"%.2f\"; CONVFMT=\"%.1e\"; SUBSEP=\"&\"; print 1.0/3.0, 1000000; a[1,2]=42; print a[1,2] }"],
        b"x:y|u:v",
        None,
        None,
    );
    assert_case("sp21", 0, b"0.33^1000000~\x0a42~\x0a", &want_err, &out);
}

#[test]
fn sp22_numeric_special_then_print() {
    // C-verified: awk 'BEGIN { FS = "5"; FS = "5"; print FS; z = FS + 0;
    // print FS; FS = "7"; print FS }' (C exit 0).  A numeric-looking special
    // string: getfval sets NUM on the FS cell, print keeps the cached string,
    // and a later setsval replaces it.
    let dir = TempDir::new("sp22");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { FS = \"5\"; FS = \"5\"; print FS; z = FS + 0; print FS; FS = \"7\"; print FS }"],
        b"",
        None,
        None,
    );
    assert_case("sp22", 0, b"5\x0a5\x0a7\x0a", &want_err, &out);
}

#[test]
fn sp23_fmt_cache_reconverts_on_text_change_documented_divergence() {
    // RUST-SEMANTICS PIN — NOT C-verified at this unit.  Program:
    //   BEGIN { x = 1.0/3.0; CONVFMT = "%.3f"; print x "";
    //           CONVFMT = "%.2f"; CONVFMT = "%.4f"; print x "" }
    // The mirror's fmt cache value-compares the stored format text against
    // the current CONVFMT/OFMT text and re-converts when it changed → prints
    // "0.333" then "0.3333".
    //
    // The C reference at THIS unit prints "0.333" twice: after the May-2022
    // leak fix (tran.c:368) setsval FREES the replaced CONVFMT string, and
    // the second same-size assignment reuses the freed chunk, so the C's
    // pointer-identity fmt test (tran.c:497 `vp->fmt != *fmt`) sees the SAME
    // address as the cached one and wrongly concludes the format text is
    // unchanged (verified on <c-view>/a.out; stable over runs and under
    // GLIBC_TUNABLES/MALLOC_PERTURB_; the pre-fix parent C 20220314 prints
    // "0.3333", matching the mirror and the C's own ADR design comment at
    // tran.c:431-452 that pointer difference means format change).
    // Reproducing the reference byte-for-byte would require simulating
    // allocator address reuse, so the mirror keeps the value compare and this
    // test pins that choice (a divergence escalation was filed for unit
    // 8fd1d697664f).  Single-assignment shapes (sp12/sp13) DO match the
    // reference and are the C-verified goldens.
    let dir = TempDir::new("sp23");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { x = 1.0/3.0; CONVFMT = \"%.3f\"; print x \"\"; CONVFMT = \"%.2f\"; CONVFMT = \"%.4f\"; print x \"\" }"],
        b"",
        None,
        None,
    );
    assert_case("sp23", 0, b"0.333\x0a0.3333\x0a", &want_err, &out);
}

// ---------------------------------------------------------------------------
// Issue #147 (Nov 23 2023, run.c assign STR|NUM branch; commit 583e89479f9b):
// yf = getfval(y) must be read BEFORE setsval(x, getsval(y)), because setsval
// on x = $0 (isrec) marks the fields stale (donefld = false, tran.c) and the
// subsequent getfval(y) on a FIELD y rebuilds them from the NEW record — a
// one-piece record wipes $2.. (cleanfld → EMPTY) so the post-hoc getfval(y)
// returned 0.0 instead of the old field's value, corrupting x->fval (used by
// later numeric reads of x, which return the cached fval once NUM is set).
// ---------------------------------------------------------------------------

#[test]
fn sp24_assign_to_record_captures_field_fval_first() {
    // C-verified command: awk 'NF==2 && ($0=$2)' with stdin "1: 2\n"
    // (C at 583e8947 exit 0, stdout "2\n", stderr empty — byte-for-byte).
    // Issue #147 repro: $0 is assigned from field $2 of the SAME record; the
    // old code order (setsval then getfval(y)) wiped $2 when the one-piece
    // new record was lazily rebuilt, so x->fval became 0.0 and the pattern
    // test (numeric truthiness of the record cell) saw FALSE: the PRE-FIX C
    // at 345f907c404f prints NOTHING for this program (verified).  The new
    // order captures yf = 2 before setsval → the record is truthy → prints
    // "2".  This test pins the post-fix behavior; a reversion to the old
    // ordering yields an empty stdout and fails.
    let dir = TempDir::new("sp24");
    let want_err = subst_bin(b"");
    let out = run_awk(dir.path(), &[b"NF==2 && ($0=$2)"], b"1: 2\x0a", None, None);
    assert_case("sp24", 0, b"2\x0a", &want_err, &out);
}

#[test]
fn sp25_record_assign_from_field_numeric_value_survives_rebuild() {
    // C-verified command: awk '{ $0 = $2; print $0 + 0 }' with stdin
    // "a 2\nx 7 y\n" (C at 583e8947 exit 0, stdout "2\n7\n", stderr empty —
    // byte-for-byte).  Second record exercises the same capture when the
    // rebuild changes NF (7 is field 2 of a three-field record; the new $0
    // "7" splits to ONE field, wiping $2 before the old code's getfval(y)).
    // Pre-fix C at 345f907c404f prints "0\n0\n" (verified): $0's NUM flag is
    // set by the assignment, so later numeric reads return the corrupted
    // fval instead of re-parsing the (correct) string.
    let dir = TempDir::new("sp25");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"{ $0 = $2; print $0 + 0 }"],
        b"a 2\x0ax 7 y\x0a",
        None,
        None,
    );
    assert_case("sp25", 0, b"2\x0a7\x0a", &want_err, &out);
}
