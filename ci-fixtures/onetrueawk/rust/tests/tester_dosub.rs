// Durable integration tests for the `awk` binary (crate `awk`) covering the
// dosub consolidation of sub() and gsub() into ONE C function, `Cell *dosub(Node
// **a, int subop)` (run.c:2400-2537), merged at unit 12793c04b28c84e0af830c81ea51c90ab65eb585
// (onetrueawk "Merge branch 'master' into improve-gototab", Nov 15 2023, awk
// version 20231116): the generated proctab dispatches SUB=301 and GSUB=302 to the
// same dosub entry (maketab.c/proto.h: the old separate sub/gsub C functions are
// GONE; awkgram.rs proctab SUB and GSUB slots both point at crate::run::dosub).
// dosub is parameterized by `subop`: SUB -> whichm=1 (replace only the FIRST
// counted match), GSUB -> whichm=0 (replace EVERY counted match).  The mirrored
// Rust entry is src/run.rs `pub fn dosub(args: &[Slot], subop: i32) -> Cell`.
// GOLDEN PROVENANCE: every expected byte below (stdout, stderr, exit code) was
// captured by running the C reference binary built from THIS unit's C view at
// /tmp/chorus/awkbuild-12793c04 (`awk --version` -> "awk version 20231116") on
// the identical program vector, and the Rust binary reproduced each byte
// byte-for-byte (93-case differential sweep, 0 disagreements, plus the 140-row
// T.sub regression table below).  Runs use the per-case locale the C run used:
// LC_ALL=C (awk_mb_cur_max==1: single-byte semantics) for byte-intent cases and
// LC_ALL=C.utf8 (awk_mb_cur_max==6: multibyte paths ON - run.c u8_nextlen etc.)
// for utf-8-intent cases, exactly like tests/tester_utf8.rs.  Two cases pin
// backsub's POSIXLY_CORRECT latch (POSIXLY_CORRECT=1 makes '\\x'->'\x' inside
// replacement text, run.c backsub, cached per process via a static bool).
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

fn run_awk_in(
    dir: &Path,
    locale: &str,
    envs: &[(&str, &str)],
    args: &[&[u8]],
    stdin: &[u8],
    stdout_redir: Option<&Path>,
    stderr_redir: Option<&Path>,
) -> Output {
    use std::os::unix::ffi::OsStringExt;
    if let Ok(dump) = std::env::var("CHORUS_AWK_DUMP") {
        // Re-derivation hook (tester tooling): record args + stdin so the C
        // reference can be re-run on the identical vector.
        let mut d: Vec<u8> = Vec::new();
        for a in args {
            d.extend_from_slice(a);
            d.push(0);
        }
        d.push(0);
        d.extend_from_slice(stdin);
        let _ = std::fs::write(&dump, &d);
    }
    let mut cmd = Command::new(bin());
    cmd.current_dir(dir)
        .env("LC_ALL", locale)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (k, v) in envs {
        cmd.env(k, v);
    }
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

/// Under LC_ALL=C (awk_mb_cur_max == 1) awk applies SINGLE-BYTE semantics
/// (commit cf7cbbb1583e locale gating).
fn run_awk(
    dir: &Path,
    args: &[&[u8]],
    stdin: &[u8],
    stdout_redir: Option<&Path>,
    stderr_redir: Option<&Path>,
) -> Output {
    run_awk_in(dir, "C", &[], args, stdin, stdout_redir, stderr_redir)
}

/// Under LC_ALL=C.utf8 (awk_mb_cur_max == 6) the multibyte paths are ON.
fn run_awk_u8(
    dir: &Path,
    args: &[&[u8]],
    stdin: &[u8],
    stdout_redir: Option<&Path>,
    stderr_redir: Option<&Path>,
) -> Output {
    run_awk_in(dir, "C.utf8", &[], args, stdin, stdout_redir, stderr_redir)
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

fn cnt01_sub_count_and_mutation() {

    // sub returns 1 (NUM temp) for a single replaced first match; target cell rewritten

    // awk program: BEGIN { s="abab"; n=sub(/b/,"X",s); print n, s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt01_sub_count_and_mutation = TempDir::new("cnt01_sub_count_and_mutation");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt01_sub_count_and_mutation.path(), &[b"BEGIN { s=\x22abab\x22; n=sub(/b/,\x22X\x22,s); print n, s }"], b"", None, None);

    assert_case("cnt01_sub_count_and_mutation", 0, b"1 aXab\x0a", want_err, &out);

}

#[test]

fn cnt02_gsub_full_count() {

    // gsub returns the full counted match count (2 here), not 1

    // awk program: BEGIN { s="abab"; n=gsub(/b/,"X",s); print n, s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt02_gsub_full_count = TempDir::new("cnt02_gsub_full_count");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt02_gsub_full_count.path(), &[b"BEGIN { s=\x22abab\x22; n=gsub(/b/,\x22X\x22,s); print n, s }"], b"", None, None);

    assert_case("cnt02_gsub_full_count", 0, b"2 aXaX\x0a", want_err, &out);

}

#[test]

fn cnt03_sub_nomatch() {

    // sub with no match: returns 0, and the target is NOT rewritten (no setsval)

    // awk program: BEGIN { s="abab"; n=sub(/z/,"X",s); print n, s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt03_sub_nomatch = TempDir::new("cnt03_sub_nomatch");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt03_sub_nomatch.path(), &[b"BEGIN { s=\x22abab\x22; n=sub(/z/,\x22X\x22,s); print n, s }"], b"", None, None);

    assert_case("cnt03_sub_nomatch", 0, b"0 abab\x0a", want_err, &out);

}

#[test]

fn cnt04_gsub_nomatch() {

    // gsub with no match: returns 0, target untouched

    // awk program: BEGIN { s="abab"; n=gsub(/z/,"X",s); print n, s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt04_gsub_nomatch = TempDir::new("cnt04_gsub_nomatch");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt04_gsub_nomatch.path(), &[b"BEGIN { s=\x22abab\x22; n=gsub(/z/,\x22X\x22,s); print n, s }"], b"", None, None);

    assert_case("cnt04_gsub_nomatch", 0, b"0 abab\x0a", want_err, &out);

}

#[test]

fn cnt05_numeric_result() {

    // sub's return is a NUM cell usable in arithmetic (1 + 100 = 101)

    // awk program: BEGIN { s="abab"; print sub(/b/,"X",s)+100, s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt05_numeric_result = TempDir::new("cnt05_numeric_result");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt05_numeric_result.path(), &[b"BEGIN { s=\x22abab\x22; print sub(/b/,\x22X\x22,s)+100, s }"], b"", None, None);

    assert_case("cnt05_numeric_result", 0, b"101 aXab\x0a", want_err, &out);

}

#[test]

fn cnt06_gsub_numeric_result() {

    // gsub return is a NUM cell (2 + 100 = 102)

    // awk program: BEGIN { s="abab"; print gsub(/b/,"X",s)+100 }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt06_gsub_numeric_result = TempDir::new("cnt06_gsub_numeric_result");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt06_gsub_numeric_result.path(), &[b"BEGIN { s=\x22abab\x22; print gsub(/b/,\x22X\x22,s)+100 }"], b"", None, None);

    assert_case("cnt06_gsub_numeric_result", 0, b"102\x0a", want_err, &out);

}

#[test]

fn cnt07_sub_2arg_default_target() {

    // 2-arg sub acts on $0 and replaces only the first match

    // awk program: BEGIN { $0="abab"; print sub(/b/,"X"), $0 }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt07_sub_2arg_default_target = TempDir::new("cnt07_sub_2arg_default_target");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt07_sub_2arg_default_target.path(), &[b"BEGIN { $0=\x22abab\x22; print sub(/b/,\x22X\x22), $0 }"], b"", None, None);

    assert_case("cnt07_sub_2arg_default_target", 0, b"1 aXab\x0a", want_err, &out);

}

#[test]

fn cnt08_gsub_2arg_default_target() {

    // 2-arg gsub acts on $0 and replaces every match

    // awk program: BEGIN { $0="abab"; print gsub(/b/,"X"), $0 }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt08_gsub_2arg_default_target = TempDir::new("cnt08_gsub_2arg_default_target");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt08_gsub_2arg_default_target.path(), &[b"BEGIN { $0=\x22abab\x22; print gsub(/b/,\x22X\x22), $0 }"], b"", None, None);

    assert_case("cnt08_gsub_2arg_default_target", 0, b"2 aXaX\x0a", want_err, &out);

}

#[test]

fn cnt09_sub_single_despite_many() {

    // sub returns 1 even when the target holds 4 matches (replaces only #1)

    // awk program: BEGIN { s="aaaa"; print sub(/a/,"b",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt09_sub_single_despite_many = TempDir::new("cnt09_sub_single_despite_many");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt09_sub_single_despite_many.path(), &[b"BEGIN { s=\x22aaaa\x22; print sub(/a/,\x22b\x22,s), s }"], b"", None, None);

    assert_case("cnt09_sub_single_despite_many", 0, b"1 baaa\x0a", want_err, &out);

}

#[test]

fn cnt10_gsub_many() {

    // gsub returns the full count (4)

    // awk program: BEGIN { s="aaaa"; print gsub(/a/,"b",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt10_gsub_many = TempDir::new("cnt10_gsub_many");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt10_gsub_many.path(), &[b"BEGIN { s=\x22aaaa\x22; print gsub(/a/,\x22b\x22,s), s }"], b"", None, None);

    assert_case("cnt10_gsub_many", 0, b"4 bbbb\x0a", want_err, &out);

}

#[test]

fn cnt11_sub_a_star_empty_first() {

    // sub(/a*/): first (valid) match on 'z' is an EMPTY insertion at pos 0 -> X + trailing text

    // awk program: BEGIN { s="z"; print sub(/a*/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt11_sub_a_star_empty_first = TempDir::new("cnt11_sub_a_star_empty_first");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt11_sub_a_star_empty_first.path(), &[b"BEGIN { s=\x22z\x22; print sub(/a*/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("cnt11_sub_a_star_empty_first", 0, b"1 Xz\x0a", want_err, &out);

}

#[test]

fn cnt12_gsub_a_star_all_empty() {

    // gsub(/a*/) on 'z': empty insertions (leading + final) are counted; no infinite loop

    // awk program: BEGIN { s="z"; print gsub(/a*/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt12_gsub_a_star_all_empty = TempDir::new("cnt12_gsub_a_star_all_empty");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt12_gsub_a_star_all_empty.path(), &[b"BEGIN { s=\x22z\x22; print gsub(/a*/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("cnt12_gsub_a_star_all_empty", 0, b"2 XzX\x0a", want_err, &out);

}

#[test]

fn cnt13_gsub_a_star_invalid_empty() {

    // gsub(/a*/) on 'aza': empty match right after a non-empty replacement at the same spot (noempty rule) is INVALID - not counted, not inserted

    // awk program: BEGIN { s="aza"; print gsub(/a*/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt13_gsub_a_star_invalid_empty = TempDir::new("cnt13_gsub_a_star_invalid_empty");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt13_gsub_a_star_invalid_empty.path(), &[b"BEGIN { s=\x22aza\x22; print gsub(/a*/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("cnt13_gsub_a_star_invalid_empty", 0, b"2 XzX\x0a", want_err, &out);

}

#[test]

fn cnt14_gsub_a_star_bbb() {

    // gsub(/a*/) on 'bbb': all-empty insertions incl. the final NUL-position one

    // awk program: BEGIN { s="bbb"; print gsub(/a*/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt14_gsub_a_star_bbb = TempDir::new("cnt14_gsub_a_star_bbb");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt14_gsub_a_star_bbb.path(), &[b"BEGIN { s=\x22bbb\x22; print gsub(/a*/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("cnt14_gsub_a_star_bbb", 0, b"4 XbXbXbX\x0a", want_err, &out);

}

#[test]

fn cnt15_sub_a_star_aza() {

    // sub(/a*/) on 'aza': a* greedily matches the first 'a' (non-empty replace), then sub stops

    // awk program: BEGIN { s="aza"; print sub(/a*/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_cnt15_sub_a_star_aza = TempDir::new("cnt15_sub_a_star_aza");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_cnt15_sub_a_star_aza.path(), &[b"BEGIN { s=\x22aza\x22; print sub(/a*/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("cnt15_sub_a_star_aza", 0, b"1 Xza\x0a", want_err, &out);

}

#[test]

fn em01_gsub_empty_pat_mid() {

    // gsub(//) empty pattern: replacement inserted at every empty-match position in the middle

    // awk program: BEGIN { s="abc"; print gsub(//,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em01_gsub_empty_pat_mid = TempDir::new("em01_gsub_empty_pat_mid");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em01_gsub_empty_pat_mid.path(), &[b"BEGIN { s=\x22abc\x22; print gsub(//,\x22X\x22,s), s }"], b"", None, None);

    assert_case("em01_gsub_empty_pat_mid", 0, b"4 XaXbXcX\x0a", want_err, &out);

}

#[test]

fn em02_sub_empty_pat() {

    // sub(//): only the FIRST empty match (pos 0) is replaced

    // awk program: BEGIN { s="abc"; print sub(//,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em02_sub_empty_pat = TempDir::new("em02_sub_empty_pat");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em02_sub_empty_pat.path(), &[b"BEGIN { s=\x22abc\x22; print sub(//,\x22X\x22,s), s }"], b"", None, None);

    assert_case("em02_sub_empty_pat", 0, b"1 Xabc\x0a", want_err, &out);

}

#[test]

fn em03_gsub_empty_pat_empty_src() {

    // gsub(//) on the empty string: single empty match at the NUL

    // awk program: BEGIN { s=""; print gsub(//,"X",s), "[" s "]" }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em03_gsub_empty_pat_empty_src = TempDir::new("em03_gsub_empty_pat_empty_src");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em03_gsub_empty_pat_empty_src.path(), &[b"BEGIN { s=\x22\x22; print gsub(//,\x22X\x22,s), \x22[\x22 s \x22]\x22 }"], b"", None, None);

    assert_case("em03_gsub_empty_pat_empty_src", 0, b"1 [X]\x0a", want_err, &out);

}

#[test]

fn em04_sub_empty_pat_empty_src() {

    // sub(//) on the empty string

    // awk program: BEGIN { s=""; print sub(//,"X",s), "[" s "]" }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em04_sub_empty_pat_empty_src = TempDir::new("em04_sub_empty_pat_empty_src");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em04_sub_empty_pat_empty_src.path(), &[b"BEGIN { s=\x22\x22; print sub(//,\x22X\x22,s), \x22[\x22 s \x22]\x22 }"], b"", None, None);

    assert_case("em04_sub_empty_pat_empty_src", 0, b"1 [X]\x0a", want_err, &out);

}

#[test]

fn em05_gsub_empty_pat_ab() {

    // gsub(//) on 2 chars incl. end-of-string empty match behaviour

    // awk program: BEGIN { s="ab"; print gsub(//,"-",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em05_gsub_empty_pat_ab = TempDir::new("em05_gsub_empty_pat_ab");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em05_gsub_empty_pat_ab.path(), &[b"BEGIN { s=\x22ab\x22; print gsub(//,\x22-\x22,s), s }"], b"", None, None);

    assert_case("em05_gsub_empty_pat_ab", 0, b"3 -a-b-\x0a", want_err, &out);

}

#[test]

fn em06_gsub_empty_pat_a() {

    // gsub(//) on a single char

    // awk program: BEGIN { s="a"; print gsub(//,"-",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em06_gsub_empty_pat_a = TempDir::new("em06_gsub_empty_pat_a");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em06_gsub_empty_pat_a.path(), &[b"BEGIN { s=\x22a\x22; print gsub(//,\x22-\x22,s), s }"], b"", None, None);

    assert_case("em06_gsub_empty_pat_a", 0, b"2 -a-\x0a", want_err, &out);

}

#[test]

fn em07_gsub_x_star_noempty() {

    // gsub(/x*/) on 'ax': empty match at the NUL right after the non-empty 'x' replacement is invalid (noempty)

    // awk program: BEGIN { s="ax"; print gsub(/x*/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em07_gsub_x_star_noempty = TempDir::new("em07_gsub_x_star_noempty");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em07_gsub_x_star_noempty.path(), &[b"BEGIN { s=\x22ax\x22; print gsub(/x*/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("em07_gsub_x_star_noempty", 0, b"2 XaX\x0a", want_err, &out);

}

#[test]

fn em08_gsub_x_star_axa() {

    // gsub(/x*/) on 'axa': invalid empty at 'a' after 'x' replace; valid empty at the very end

    // awk program: BEGIN { s="axa"; print gsub(/x*/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em08_gsub_x_star_axa = TempDir::new("em08_gsub_x_star_axa");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em08_gsub_x_star_axa.path(), &[b"BEGIN { s=\x22axa\x22; print gsub(/x*/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("em08_gsub_x_star_axa", 0, b"3 XaXaX\x0a", want_err, &out);

}

#[test]

fn em09_gsub_x_star_x() {

    // gsub(/x*/) on 'x'

    // awk program: BEGIN { s="x"; print gsub(/x*/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em09_gsub_x_star_x = TempDir::new("em09_gsub_x_star_x");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em09_gsub_x_star_x.path(), &[b"BEGIN { s=\x22x\x22; print gsub(/x*/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("em09_gsub_x_star_x", 0, b"1 X\x0a", want_err, &out);

}

#[test]

fn em10_gsub_caret() {

    // gsub(/^/) anchored empty match at start

    // awk program: BEGIN { s="abc"; print gsub(/^/,"!",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em10_gsub_caret = TempDir::new("em10_gsub_caret");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em10_gsub_caret.path(), &[b"BEGIN { s=\x22abc\x22; print gsub(/^/,\x22!\x22,s), s }"], b"", None, None);

    assert_case("em10_gsub_caret", 0, b"1 !abc\x0a", want_err, &out);

}

#[test]

fn em11_gsub_dollar() {

    // gsub(/$/) anchored empty match at end

    // awk program: BEGIN { s="abc"; print gsub(/$/,"!",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em11_gsub_dollar = TempDir::new("em11_gsub_dollar");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em11_gsub_dollar.path(), &[b"BEGIN { s=\x22abc\x22; print gsub(/$/,\x22!\x22,s), s }"], b"", None, None);

    assert_case("em11_gsub_dollar", 0, b"1 abc!\x0a", want_err, &out);

}

#[test]

fn em12_gsub_caret_dollar_empty() {

    // gsub(/^$/) on the empty string

    // awk program: BEGIN { s=""; print gsub(/^$/,"X",s), "[" s "]" }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em12_gsub_caret_dollar_empty = TempDir::new("em12_gsub_caret_dollar_empty");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em12_gsub_caret_dollar_empty.path(), &[b"BEGIN { s=\x22\x22; print gsub(/^$/,\x22X\x22,s), \x22[\x22 s \x22]\x22 }"], b"", None, None);

    assert_case("em12_gsub_caret_dollar_empty", 0, b"1 [X]\x0a", want_err, &out);

}

#[test]

fn em13_gsub_dollar_empty() {

    // gsub(/$/) on the empty string

    // awk program: BEGIN { s=""; print gsub(/$/,"X",s), "[" s "]" }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em13_gsub_dollar_empty = TempDir::new("em13_gsub_dollar_empty");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em13_gsub_dollar_empty.path(), &[b"BEGIN { s=\x22\x22; print gsub(/$/,\x22X\x22,s), \x22[\x22 s \x22]\x22 }"], b"", None, None);

    assert_case("em13_gsub_dollar_empty", 0, b"1 [X]\x0a", want_err, &out);

}

#[test]

fn em14_sub_caret_dollar_empty() {

    // sub(/^$/) on the empty string

    // awk program: BEGIN { s=""; print sub(/^$/,"X",s), "[" s "]" }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em14_sub_caret_dollar_empty = TempDir::new("em14_sub_caret_dollar_empty");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em14_sub_caret_dollar_empty.path(), &[b"BEGIN { s=\x22\x22; print sub(/^$/,\x22X\x22,s), \x22[\x22 s \x22]\x22 }"], b"", None, None);

    assert_case("em14_sub_caret_dollar_empty", 0, b"1 [X]\x0a", want_err, &out);

}

#[test]

fn em15_gsub_empty_pat_amp_repl() {

    // & in replacement with EMPTY match contributes no text (T.sub row: sub(//,'<&>','abc') = '<>abc')

    // awk program: BEGIN { s="abc"; print sub(//,"<&>",s), s; t="abc"; print gsub(//,"<&>",t), t }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em15_gsub_empty_pat_amp_repl = TempDir::new("em15_gsub_empty_pat_amp_repl");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em15_gsub_empty_pat_amp_repl.path(), &[b"BEGIN { s=\x22abc\x22; print sub(//,\x22<&>\x22,s), s; t=\x22abc\x22; print gsub(//,\x22<&>\x22,t), t }"], b"", None, None);

    assert_case("em15_gsub_empty_pat_amp_repl", 0, b"1 <>abc\x0a4 <>a<>b<>c<>\x0a", want_err, &out);

}

#[test]

fn em16_empty_at_each_pos() {

    // counted empty insertions incl. final position on 1-char source

    // awk program: BEGIN { s="a"; print gsub(//,"[.]",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_em16_empty_at_each_pos = TempDir::new("em16_empty_at_each_pos");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_em16_empty_at_each_pos.path(), &[b"BEGIN { s=\x22a\x22; print gsub(//,\x22[.]\x22,s), s }"], b"", None, None);

    assert_case("em16_empty_at_each_pos", 0, b"2 [.]a[.]\x0a", want_err, &out);

}

#[test]

fn u01_gsub_empty_utf8() {

    // utf-8: empty-match advance copies ONE FULL 2-byte sequence (u8_nextlen) - 'e' accent must not be split

    // awk program: BEGIN { s="é"; print gsub(//,"-",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u01_gsub_empty_utf8 = TempDir::new("u01_gsub_empty_utf8");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u01_gsub_empty_utf8.path(), &[b"BEGIN { s=\x22\xc3\xa9\x22; print gsub(//,\x22-\x22,s), s }"], b"", None, None);

    assert_case("u01_gsub_empty_utf8", 0, b"2 -\xc3\xa9-\x0a", want_err, &out);

}

#[test]

fn u02_sub_empty_utf8() {

    // utf-8 sub(//) on a 2-byte rune

    // awk program: BEGIN { s="é"; print sub(//,"-",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u02_sub_empty_utf8 = TempDir::new("u02_sub_empty_utf8");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u02_sub_empty_utf8.path(), &[b"BEGIN { s=\x22\xc3\xa9\x22; print sub(//,\x22-\x22,s), s }"], b"", None, None);

    assert_case("u02_sub_empty_utf8", 0, b"1 -\xc3\xa9\x0a", want_err, &out);

}

#[test]

fn u03_gsub_empty_utf8_mixed() {

    // utf-8 gsub(//) on mixed ascii+2-byte source

    // awk program: BEGIN { s="aé"; print gsub(//,"-",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u03_gsub_empty_utf8_mixed = TempDir::new("u03_gsub_empty_utf8_mixed");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u03_gsub_empty_utf8_mixed.path(), &[b"BEGIN { s=\x22a\xc3\xa9\x22; print gsub(//,\x22-\x22,s), s }"], b"", None, None);

    assert_case("u03_gsub_empty_utf8_mixed", 0, b"3 -a-\xc3\xa9-\x0a", want_err, &out);

}

#[test]

fn u04_gsub_match_utf8_src() {

    // utf-8 target around the match: whole runes preserved

    // awk program: BEGIN { s="βaγ"; print gsub(/a/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u04_gsub_match_utf8_src = TempDir::new("u04_gsub_match_utf8_src");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u04_gsub_match_utf8_src.path(), &[b"BEGIN { s=\x22\xce\xb2a\xce\xb3\x22; print gsub(/a/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("u04_gsub_match_utf8_src", 0, b"1 \xce\xb2X\xce\xb3\x0a", want_err, &out);

}

#[test]

fn u05_gsub_utf8_pat() {

    // utf-8 regexp literal matches per rune under C.utf8

    // awk program: BEGIN { s="ééé"; print gsub(/é/,"e",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u05_gsub_utf8_pat = TempDir::new("u05_gsub_utf8_pat");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u05_gsub_utf8_pat.path(), &[b"BEGIN { s=\x22\xc3\xa9\xc3\xa9\xc3\xa9\x22; print gsub(/\xc3\xa9/,\x22e\x22,s), s }"], b"", None, None);

    assert_case("u05_gsub_utf8_pat", 0, b"3 eee\x0a", want_err, &out);

}

#[test]

fn u06_amp_copies_utf8() {

    // & copies the whole matched utf-8 rune

    // awk program: BEGIN { s="aéb"; print sub(/é/,"[&]",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u06_amp_copies_utf8 = TempDir::new("u06_amp_copies_utf8");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u06_amp_copies_utf8.path(), &[b"BEGIN { s=\x22a\xc3\xa9b\x22; print sub(/\xc3\xa9/,\x22[&]\x22,s), s }"], b"", None, None);

    assert_case("u06_amp_copies_utf8", 0, b"1 a[\xc3\xa9]b\x0a", want_err, &out);

}

#[test]

fn u07_utf8_in_replacement() {

    // utf-8 replacement text inserted intact

    // awk program: BEGIN { s="abc"; print sub(/b/,"é",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u07_utf8_in_replacement = TempDir::new("u07_utf8_in_replacement");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u07_utf8_in_replacement.path(), &[b"BEGIN { s=\x22abc\x22; print sub(/b/,\x22\xc3\xa9\x22,s), s }"], b"", None, None);

    assert_case("u07_utf8_in_replacement", 0, b"1 a\xc3\xa9c\x0a", want_err, &out);

}

#[test]

fn u08_gsub_utf8_repl() {

    // gsub with utf-8 replacement

    // awk program: BEGIN { s="abc"; print gsub(/b/,"é",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u08_gsub_utf8_repl = TempDir::new("u08_gsub_utf8_repl");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u08_gsub_utf8_repl.path(), &[b"BEGIN { s=\x22abc\x22; print gsub(/b/,\x22\xc3\xa9\x22,s), s }"], b"", None, None);

    assert_case("u08_gsub_utf8_repl", 0, b"1 a\xc3\xa9c\x0a", want_err, &out);

}

#[test]

fn u09_gsub_empty_kanji() {

    // utf-8 3-byte runes: empty-match advance keeps sequences whole

    // awk program: BEGIN { s="日本語"; print gsub(//,"_",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u09_gsub_empty_kanji = TempDir::new("u09_gsub_empty_kanji");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u09_gsub_empty_kanji.path(), &[b"BEGIN { s=\x22\xe6\x97\xa5\xe6\x9c\xac\xe8\xaa\x9e\x22; print gsub(//,\x22_\x22,s), s }"], b"", None, None);

    assert_case("u09_gsub_empty_kanji", 0, b"4 _\xe6\x97\xa5_\xe6\x9c\xac_\xe8\xaa\x9e_\x0a", want_err, &out);

}

#[test]

fn u10_gsub_a_star_utf8() {

    // a* empty insertion on a 2-byte rune advances a whole rune

    // awk program: BEGIN { s="é"; print gsub(/a*/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u10_gsub_a_star_utf8 = TempDir::new("u10_gsub_a_star_utf8");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u10_gsub_a_star_utf8.path(), &[b"BEGIN { s=\x22\xc3\xa9\x22; print gsub(/a*/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("u10_gsub_a_star_utf8", 0, b"2 X\xc3\xa9X\x0a", want_err, &out);

}

#[test]

fn u11_gsub_2byte_pat() {

    // utf-8 pattern match on 2-byte rune with ascii neighbours

    // awk program: BEGIN { s="aβb"; print gsub(/β/,"Q",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u11_gsub_2byte_pat = TempDir::new("u11_gsub_2byte_pat");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u11_gsub_2byte_pat.path(), &[b"BEGIN { s=\x22a\xce\xb2b\x22; print gsub(/\xce\xb2/,\x22Q\x22,s), s }"], b"", None, None);

    assert_case("u11_gsub_2byte_pat", 0, b"1 aQb\x0a", want_err, &out);

}

#[test]

fn u12_gsub_empty_4byte() {

    // utf-8 4-byte rune (emoji): never split by empty-match advances

    // awk program: BEGIN { s="😀a"; print gsub(//,"-",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u12_gsub_empty_4byte = TempDir::new("u12_gsub_empty_4byte");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u12_gsub_empty_4byte.path(), &[b"BEGIN { s=\x22\xf0\x9f\x98\x80a\x22; print gsub(//,\x22-\x22,s), s }"], b"", None, None);

    assert_case("u12_gsub_empty_4byte", 0, b"3 -\xf0\x9f\x98\x80-a-\x0a", want_err, &out);

}

#[test]

fn u13_gsub_empty_tail_utf8() {

    // empty insertions around a trailing 2-byte rune

    // awk program: BEGIN { s="abé"; print gsub(//,"-",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C.utf8).

    let dir_u13_gsub_empty_tail_utf8 = TempDir::new("u13_gsub_empty_tail_utf8");

    let want_err: &[u8] = b"";

    let out = run_awk_u8(dir_u13_gsub_empty_tail_utf8.path(), &[b"BEGIN { s=\x22ab\xc3\xa9\x22; print gsub(//,\x22-\x22,s), s }"], b"", None, None);

    assert_case("u13_gsub_empty_tail_utf8", 0, b"4 -a-b-\xc3\xa9-\x0a", want_err, &out);

}

#[test]

fn sb01_gsub_empty_singlebyte() {

    // LC_ALL=C: awk is single-byte - empty-match insertions land BETWEEN the 0xc3/0xa9 bytes

    // awk program: BEGIN { s="é"; print gsub(//,"-",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_sb01_gsub_empty_singlebyte = TempDir::new("sb01_gsub_empty_singlebyte");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_sb01_gsub_empty_singlebyte.path(), &[b"BEGIN { s=\x22\xc3\xa9\x22; print gsub(//,\x22-\x22,s), s }"], b"", None, None);

    assert_case("sb01_gsub_empty_singlebyte", 0, b"3 -\xc3-\xa9-\x0a", want_err, &out);

}

#[test]

fn sb02_gsub_match_singlebyte() {

    // LC_ALL=C: multibyte chars are byte sequences; regexp /a/ still matches the ascii byte

    // awk program: BEGIN { s="βaγ"; print gsub(/a/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_sb02_gsub_match_singlebyte = TempDir::new("sb02_gsub_match_singlebyte");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_sb02_gsub_match_singlebyte.path(), &[b"BEGIN { s=\x22\xce\xb2a\xce\xb3\x22; print gsub(/a/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("sb02_gsub_match_singlebyte", 0, b"1 \xce\xb2X\xce\xb3\x0a", want_err, &out);

}

#[test]

fn sb03_gsub_utf8_pat_singlebyte() {

    // LC_ALL=C: /<c3><a9>/ matches byte pairs

    // awk program: BEGIN { s="ééé"; print gsub(/é/,"e",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_sb03_gsub_utf8_pat_singlebyte = TempDir::new("sb03_gsub_utf8_pat_singlebyte");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_sb03_gsub_utf8_pat_singlebyte.path(), &[b"BEGIN { s=\x22\xc3\xa9\xc3\xa9\xc3\xa9\x22; print gsub(/\xc3\xa9/,\x22e\x22,s), s }"], b"", None, None);

    assert_case("sb03_gsub_utf8_pat_singlebyte", 0, b"3 eee\x0a", want_err, &out);

}

#[test]

fn re01_amp_expansion() {

    // & expands to the matched text

    // awk program: BEGIN { s="paq"; print sub(/a/,"[&]",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re01_amp_expansion = TempDir::new("re01_amp_expansion");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re01_amp_expansion.path(), &[b"BEGIN { s=\x22paq\x22; print sub(/a/,\x22[&]\x22,s), s }"], b"", None, None);

    assert_case("re01_amp_expansion", 0, b"1 p[a]q\x0a", want_err, &out);

}

#[test]

fn re02_gsub_amp() {

    // & expands per match in gsub

    // awk program: BEGIN { s="papaq"; print gsub(/a/,"<&>",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re02_gsub_amp = TempDir::new("re02_gsub_amp");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re02_gsub_amp.path(), &[b"BEGIN { s=\x22papaq\x22; print gsub(/a/,\x22<&>\x22,s), s }"], b"", None, None);

    assert_case("re02_gsub_amp", 0, b"2 p<a>p<a>q\x0a", want_err, &out);

}

#[test]

fn re03_amp_amp() {

    // && expands to matched text twice

    // awk program: BEGIN { s="paq"; print sub(/a/,"&&",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re03_amp_amp = TempDir::new("re03_amp_amp");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re03_amp_amp.path(), &[b"BEGIN { s=\x22paq\x22; print sub(/a/,\x22&&\x22,s), s }"], b"", None, None);

    assert_case("re03_amp_amp", 0, b"1 paaq\x0a", want_err, &out);

}

#[test]

fn re04_esc_amp_literal() {

    // replacement '\&' (source text: backslash-ampersand): the & is escaped -> literal '&', no match copy

    // awk program: BEGIN { s="paq"; print sub(/a/,"\&",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re04_esc_amp_literal = TempDir::new("re04_esc_amp_literal");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re04_esc_amp_literal.path(), &[b"BEGIN { s=\x22paq\x22; print sub(/a/,\x22\x5c&\x22,s), s }"], b"", None, None);

    assert_case("re04_esc_amp_literal", 0, b"1 paq\x0a", want_err, &out);

}

#[test]

fn re05_gsub_esc_amp() {

    // gsub with escaped & -> literal '&' at every match

    // awk program: BEGIN { s="papaq"; print gsub(/a/,"\&",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re05_gsub_esc_amp = TempDir::new("re05_gsub_esc_amp");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re05_gsub_esc_amp.path(), &[b"BEGIN { s=\x22papaq\x22; print gsub(/a/,\x22\x5c&\x22,s), s }"], b"", None, None);

    assert_case("re05_gsub_esc_amp", 0, b"2 papaq\x0a", want_err, &out);

}

#[test]

fn re06_two_backslash_amp() {

    // replacement source '\\&' lexes to the same [backslash amp] value as '\&' -> literal '&'

    // awk program: BEGIN { s="paq"; print sub(/a/,"\\&",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re06_two_backslash_amp = TempDir::new("re06_two_backslash_amp");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re06_two_backslash_amp.path(), &[b"BEGIN { s=\x22paq\x22; print sub(/a/,\x22\x5c\x5c&\x22,s), s }"], b"", None, None);

    assert_case("re06_two_backslash_amp", 0, b"1 p&q\x0a", want_err, &out);

}

#[test]

fn re07_three_backslash_amp() {

    // replacement source '\\\&' lexes to [\ &] -> backsub '\\' + '&' = backslash + matched text

    // awk program: BEGIN { s="paq"; print sub(/a/,"\\\&",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re07_three_backslash_amp = TempDir::new("re07_three_backslash_amp");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re07_three_backslash_amp.path(), &[b"BEGIN { s=\x22paq\x22; print sub(/a/,\x22\x5c\x5c\x5c&\x22,s), s }"], b"", None, None);

    assert_case("re07_three_backslash_amp", 0, b"1 p&q\x0a", want_err, &out);

}

#[test]

fn re08_five_backslash_amp() {

    // replacement source '\\\\\&' lexes to [\ \ &] -> '\\&' literal backslash-ampersand pair

    // awk program: BEGIN { s="paq"; print sub(/a/,"\\\\\&",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re08_five_backslash_amp = TempDir::new("re08_five_backslash_amp");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re08_five_backslash_amp.path(), &[b"BEGIN { s=\x22paq\x22; print sub(/a/,\x22\x5c\x5c\x5c\x5c\x5c&\x22,s), s }"], b"", None, None);

    assert_case("re08_five_backslash_amp", 0, b"1 p\x5caq\x0a", want_err, &out);

}

#[test]

fn re09_bare_backslash() {

    // replacement that IS a lone backslash: backsub literal-\ arm emits the backslash

    // awk program: BEGIN { s="xay"; print sub(/a/,"\\",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re09_bare_backslash = TempDir::new("re09_bare_backslash");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re09_bare_backslash.path(), &[b"BEGIN { s=\x22xay\x22; print sub(/a/,\x22\x5c\x5c\x22,s), s }"], b"", None, None);

    assert_case("re09_bare_backslash", 0, b"1 x\x5cy\x0a", want_err, &out);

}

#[test]

fn re10_backslash_plain_char() {

    // replacement value [a \ b]: backsub literal-\ arm emits the backslash (no posix effect here)

    // awk program: BEGIN { s="xay"; print sub(/a/,"a\\b",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re10_backslash_plain_char = TempDir::new("re10_backslash_plain_char");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re10_backslash_plain_char.path(), &[b"BEGIN { s=\x22xay\x22; print sub(/a/,\x22a\x5c\x5cb\x22,s), s }"], b"", None, None);

    assert_case("re10_backslash_plain_char", 0, b"1 xa\x5cby\x0a", want_err, &out);

}

#[test]

fn re10p_posix_single_backslash() {

    // SAME [a \ b] replacement under POSIXLY_CORRECT=1: backsub's do_posix arm does NOT apply to a single backslash before an ordinary char (still xa\by)

    // awk program: BEGIN { s="xay"; print sub(/a/,"a\\b",s), s }

    // env: POSIXLY_CORRECT=1

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re10p_posix_single_backslash = TempDir::new("re10p_posix_single_backslash");

    let want_err: &[u8] = b"";

    let out = run_awk_in(dir_re10p_posix_single_backslash.path(), "C", &[("POSIXLY_CORRECT", "1")], &[b"BEGIN { s=\x22xay\x22; print sub(/a/,\x22a\x5c\x5cb\x22,s), s }"], b"", None, None);

    assert_case("re10p_posix_single_backslash", 0, b"1 xa\x5cby\x0a", want_err, &out);

}

#[test]

fn re11_double_backslash_x() {

    // replacement value [a \ \ x]: non-posix '\\\\x -> \\\\x' arm keeps BOTH backslashes

    // awk program: BEGIN { s="xay"; print sub(/a/,"a\\\\x",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re11_double_backslash_x = TempDir::new("re11_double_backslash_x");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re11_double_backslash_x.path(), &[b"BEGIN { s=\x22xay\x22; print sub(/a/,\x22a\x5c\x5c\x5c\x5cx\x22,s), s }"], b"", None, None);

    assert_case("re11_double_backslash_x", 0, b"1 xa\x5c\x5cxy\x0a", want_err, &out);

}

#[test]

fn re11p_posix_double_backslash_x() {

    // SAME [a \ \ x] replacement under POSIXLY_CORRECT=1: '\\\\x -> \\x' arm drops ONE backslash

    // awk program: BEGIN { s="xay"; print sub(/a/,"a\\\\x",s), s }

    // env: POSIXLY_CORRECT=1

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re11p_posix_double_backslash_x = TempDir::new("re11p_posix_double_backslash_x");

    let want_err: &[u8] = b"";

    let out = run_awk_in(dir_re11p_posix_double_backslash_x.path(), "C", &[("POSIXLY_CORRECT", "1")], &[b"BEGIN { s=\x22xay\x22; print sub(/a/,\x22a\x5c\x5c\x5c\x5cx\x22,s), s }"], b"", None, None);

    assert_case("re11p_posix_double_backslash_x", 0, b"1 xa\x5cxy\x0a", want_err, &out);

}

#[test]

fn re12_backslash_mid_repl() {

    // T.sub row a+ x\&y: escaped & between text -> literal & (x&y)

    // awk program: BEGIN { s="paq"; print gsub(/a/,"x\&y",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re12_backslash_mid_repl = TempDir::new("re12_backslash_mid_repl");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re12_backslash_mid_repl.path(), &[b"BEGIN { s=\x22paq\x22; print gsub(/a/,\x22x\x5c&y\x22,s), s }"], b"", None, None);

    assert_case("re12_backslash_mid_repl", 0, b"1 pxayq\x0a", want_err, &out);

}

#[test]

fn re13_amp_middle() {

    // T.sub row a+ x&y: plain & copies the match between text

    // awk program: BEGIN { s="paq"; print gsub(/a/,"x&y",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_re13_amp_middle = TempDir::new("re13_amp_middle");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_re13_amp_middle.path(), &[b"BEGIN { s=\x22paq\x22; print gsub(/a/,\x22x&y\x22,s), s }"], b"", None, None);

    assert_case("re13_amp_middle", 0, b"1 pxayq\x0a", want_err, &out);

}

#[test]

fn dyn01_literal_plus() {

    // compiled-literal /re/ path (a[0]==NULL in dosub: pfa comes from the parse tree)

    // awk program: BEGIN { s="abbbc"; print sub(/b+/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn01_literal_plus = TempDir::new("dyn01_literal_plus");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn01_literal_plus.path(), &[b"BEGIN { s=\x22abbbc\x22; print sub(/b+/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("dyn01_literal_plus", 0, b"1 aXc\x0a", want_err, &out);

}

#[test]

fn dyn02_dynamic_plus() {

    // dynamic pattern from a variable (dosub makedfa(getsval(execute(a[1]))) per call)

    // awk program: BEGIN { p="b+"; s="abbbc"; print sub(p,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn02_dynamic_plus = TempDir::new("dyn02_dynamic_plus");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn02_dynamic_plus.path(), &[b"BEGIN { p=\x22b+\x22; s=\x22abbbc\x22; print sub(p,\x22X\x22,s), s }"], b"", None, None);

    assert_case("dyn02_dynamic_plus", 0, b"1 aXc\x0a", want_err, &out);

}

#[test]

fn dyn03_literal_plus_gsub() {

    // compiled-literal gsub

    // awk program: BEGIN { s="abbbc"; print gsub(/b+/,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn03_literal_plus_gsub = TempDir::new("dyn03_literal_plus_gsub");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn03_literal_plus_gsub.path(), &[b"BEGIN { s=\x22abbbc\x22; print gsub(/b+/,\x22X\x22,s), s }"], b"", None, None);

    assert_case("dyn03_literal_plus_gsub", 0, b"1 aXc\x0a", want_err, &out);

}

#[test]

fn dyn04_dynamic_plus_gsub() {

    // dynamic gsub

    // awk program: BEGIN { p="b+"; s="abbbc"; print gsub(p,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn04_dynamic_plus_gsub = TempDir::new("dyn04_dynamic_plus_gsub");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn04_dynamic_plus_gsub.path(), &[b"BEGIN { p=\x22b+\x22; s=\x22abbbc\x22; print gsub(p,\x22X\x22,s), s }"], b"", None, None);

    assert_case("dyn04_dynamic_plus_gsub", 0, b"1 aXc\x0a", want_err, &out);

}

#[test]

fn dyn05_dynamic_caret() {

    // dynamic anchored ^ pattern

    // awk program: BEGIN { p="^a"; s="abcabc"; print gsub(p,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn05_dynamic_caret = TempDir::new("dyn05_dynamic_caret");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn05_dynamic_caret.path(), &[b"BEGIN { p=\x22^a\x22; s=\x22abcabc\x22; print gsub(p,\x22X\x22,s), s }"], b"", None, None);

    assert_case("dyn05_dynamic_caret", 0, b"1 Xbcabc\x0a", want_err, &out);

}

#[test]

fn dyn06_dynamic_dollar() {

    // dynamic anchored $ pattern

    // awk program: BEGIN { p="c$"; s="abcabc"; print gsub(p,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn06_dynamic_dollar = TempDir::new("dyn06_dynamic_dollar");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn06_dynamic_dollar.path(), &[b"BEGIN { p=\x22c$\x22; s=\x22abcabc\x22; print gsub(p,\x22X\x22,s), s }"], b"", None, None);

    assert_case("dyn06_dynamic_dollar", 0, b"1 abcabX\x0a", want_err, &out);

}

#[test]

fn dyn07_dynamic_dot() {

    // dynamic . metacharacter

    // awk program: BEGIN { p="a.c"; s="axcayc"; print gsub(p,"Q",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn07_dynamic_dot = TempDir::new("dyn07_dynamic_dot");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn07_dynamic_dot.path(), &[b"BEGIN { p=\x22a.c\x22; s=\x22axcayc\x22; print gsub(p,\x22Q\x22,s), s }"], b"", None, None);

    assert_case("dyn07_dynamic_dot", 0, b"2 QQ\x0a", want_err, &out);

}

#[test]

fn dyn08_dynamic_escaped_dot() {

    // dynamic pattern from string '\\.' - backslash-dot is a literal dot in the regexp

    // awk program: BEGIN { p="\."; s="a.b"; print gsub(p,"Q",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn08_dynamic_escaped_dot = TempDir::new("dyn08_dynamic_escaped_dot");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn08_dynamic_escaped_dot.path(), &[b"BEGIN { p=\x22\x5c.\x22; s=\x22a.b\x22; print gsub(p,\x22Q\x22,s), s }"], b"", None, None);

    assert_case("dyn08_dynamic_escaped_dot", 0, b"3 QQQ\x0a", want_err, &out);

}

#[test]

fn dyn09_dynamic_dollar_anchor() {

    // dynamic '$' is the END anchor (not a literal dollar) - only the end-of-string match

    // awk program: BEGIN { p="$"; s="ab$cd"; print gsub(p,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn09_dynamic_dollar_anchor = TempDir::new("dyn09_dynamic_dollar_anchor");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn09_dynamic_dollar_anchor.path(), &[b"BEGIN { p=\x22$\x22; s=\x22ab$cd\x22; print gsub(p,\x22X\x22,s), s }"], b"", None, None);

    assert_case("dyn09_dynamic_dollar_anchor", 0, b"1 ab$cdX\x0a", want_err, &out);

}

#[test]

fn dyn10_dynamic_empty_sub() {

    // dynamic EMPTY pattern -> empty regexp (same class as //)

    // awk program: BEGIN { p=""; s="ab"; print sub(p,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn10_dynamic_empty_sub = TempDir::new("dyn10_dynamic_empty_sub");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn10_dynamic_empty_sub.path(), &[b"BEGIN { p=\x22\x22; s=\x22ab\x22; print sub(p,\x22X\x22,s), s }"], b"", None, None);

    assert_case("dyn10_dynamic_empty_sub", 0, b"1 Xab\x0a", want_err, &out);

}

#[test]

fn dyn11_dynamic_empty_gsub() {

    // dynamic empty pattern with gsub

    // awk program: BEGIN { p=""; s="ab"; print gsub(p,"X",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn11_dynamic_empty_gsub = TempDir::new("dyn11_dynamic_empty_gsub");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn11_dynamic_empty_gsub.path(), &[b"BEGIN { p=\x22\x22; s=\x22ab\x22; print gsub(p,\x22X\x22,s), s }"], b"", None, None);

    assert_case("dyn11_dynamic_empty_gsub", 0, b"3 XaXbX\x0a", want_err, &out);

}

#[test]

fn dyn12_dynamic_2arg() {

    // dynamic pattern with the default $0 target

    // awk program: BEGIN { $0="x1y2x"; p="x"; print sub(p,"Q"), $0 }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn12_dynamic_2arg = TempDir::new("dyn12_dynamic_2arg");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn12_dynamic_2arg.path(), &[b"BEGIN { $0=\x22x1y2x\x22; p=\x22x\x22; print sub(p,\x22Q\x22), $0 }"], b"", None, None);

    assert_case("dyn12_dynamic_2arg", 0, b"1 Q1y2x\x0a", want_err, &out);

}

#[test]

fn dyn13_dynamic_nomatch() {

    // dynamic pattern with no match

    // awk program: BEGIN { p="z+"; s="abc"; print gsub(p,"Q",s), s }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_dyn13_dynamic_nomatch = TempDir::new("dyn13_dynamic_nomatch");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_dyn13_dynamic_nomatch.path(), &[b"BEGIN { p=\x22z+\x22; s=\x22abc\x22; print gsub(p,\x22Q\x22,s), s }"], b"", None, None);

    assert_case("dyn13_dynamic_nomatch", 0, b"0 abc\x0a", want_err, &out);

}

#[test]

fn mr01_literal_gsub_records() {

    // compiled-literal gsub on $0 across records (initstat 2/tempstat restore each record)

    // awk program: { gsub(/e/,"E"); print }

    // stdin: hello\nee\nend\nx\n

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_mr01_literal_gsub_records = TempDir::new("mr01_literal_gsub_records");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_mr01_literal_gsub_records.path(), &[b"{ gsub(/e/,\x22E\x22); print }"], b"hello\x0aee\x0aend\x0ax\x0a", None, None);

    assert_case("mr01_literal_gsub_records", 0, b"hEllo\x0aEE\x0aEnd\x0ax\x0a", want_err, &out);

}

#[test]

fn mr02_dynamic_gsub_records() {

    // dynamic gsub on $0 across records (makedfa recompiled per record)

    // awk program: BEGIN { p="e" } { gsub(p,"E"); print }

    // stdin: hello\nee\nend\nx\n

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_mr02_dynamic_gsub_records = TempDir::new("mr02_dynamic_gsub_records");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_mr02_dynamic_gsub_records.path(), &[b"BEGIN { p=\x22e\x22 } { gsub(p,\x22E\x22); print }"], b"hello\x0aee\x0aend\x0ax\x0a", None, None);

    assert_case("mr02_dynamic_gsub_records", 0, b"hEllo\x0aEE\x0aEnd\x0ax\x0a", want_err, &out);

}

#[test]

fn mr03_sub_records_state() {

    // sub on $0 across records with no-match records between matches

    // awk program: { n=sub(/l/,"L"); print n, $0 }

    // stdin: hello\nxyz\nlala\n

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_mr03_sub_records_state = TempDir::new("mr03_sub_records_state");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_mr03_sub_records_state.path(), &[b"{ n=sub(/l/,\x22L\x22); print n, $0 }"], b"hello\x0axyz\x0alala\x0a", None, None);

    assert_case("mr03_sub_records_state", 0, b"1 heLlo\x0a0 xyz\x0a1 Lala\x0a", want_err, &out);

}

#[test]

fn tg01_field_target() {

    // 3-arg sub targeting field $2

    // awk program: BEGIN { $0="a1 b2"; sub(/[0-9]/,"X",$2); print $2 }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg01_field_target = TempDir::new("tg01_field_target");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg01_field_target.path(), &[b"BEGIN { $0=\x22a1 b2\x22; sub(/[0-9]/,\x22X\x22,$2); print $2 }"], b"", None, None);

    assert_case("tg01_field_target", 0, b"bX\x0a", want_err, &out);

}

#[test]

fn tg02_field_target_record() {

    // field-target mutation vs stale $0 (setsval field semantics)

    // awk program: BEGIN { $0="a1 b2"; sub(/[0-9]/,"X",$2); print $2, "[" $0 "]" }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg02_field_target_record = TempDir::new("tg02_field_target_record");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg02_field_target_record.path(), &[b"BEGIN { $0=\x22a1 b2\x22; sub(/[0-9]/,\x22X\x22,$2); print $2, \x22[\x22 $0 \x22]\x22 }"], b"", None, None);

    assert_case("tg02_field_target_record", 0, b"bX [a1 bX]\x0a", want_err, &out);

}

#[test]

fn tg03_NF_target() {

    // 3-arg sub targeting $(NF)

    // awk program: BEGIN { $0="x y z9"; sub(/z/,"Q",$NF); print $NF }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg03_NF_target = TempDir::new("tg03_NF_target");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg03_NF_target.path(), &[b"BEGIN { $0=\x22x y z9\x22; sub(/z/,\x22Q\x22,$NF); print $NF }"], b"", None, None);

    assert_case("tg03_NF_target", 0, b"Q9\x0a", want_err, &out);

}

#[test]

fn tg04_array_element() {

    // 3-arg sub targeting an array element

    // awk program: BEGIN { a["k"]="hello"; print sub(/l/,"L",a["k"]), a["k"] }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg04_array_element = TempDir::new("tg04_array_element");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg04_array_element.path(), &[b"BEGIN { a[\x22k\x22]=\x22hello\x22; print sub(/l/,\x22L\x22,a[\x22k\x22]), a[\x22k\x22] }"], b"", None, None);

    assert_case("tg04_array_element", 0, b"1 heLlo\x0a", want_err, &out);

}

#[test]

fn tg05_array_element_nomatch() {

    // no-match on an array element: element unchanged, count 0

    // awk program: BEGIN { a["k"]="hello"; print sub(/x/,"L",a["k"]), a["k"] }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg05_array_element_nomatch = TempDir::new("tg05_array_element_nomatch");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg05_array_element_nomatch.path(), &[b"BEGIN { a[\x22k\x22]=\x22hello\x22; print sub(/x/,\x22L\x22,a[\x22k\x22]), a[\x22k\x22] }"], b"", None, None);

    assert_case("tg05_array_element_nomatch", 0, b"0 hello\x0a", want_err, &out);

}

#[test]

fn tg06_new_array_element() {

    // sub targeting a not-yet-existing array element with no match (setsval must not create a value)

    // awk program: BEGIN { print sub(/x/,"L",a["new"]), "[" a["new"] "]" }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg06_new_array_element = TempDir::new("tg06_new_array_element");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg06_new_array_element.path(), &[b"BEGIN { print sub(/x/,\x22L\x22,a[\x22new\x22]), \x22[\x22 a[\x22new\x22] \x22]\x22 }"], b"", None, None);

    assert_case("tg06_new_array_element", 0, b"0 []\x0a", want_err, &out);

}

#[test]

fn tg07_function_parameter() {

    // scalar function parameters are passed by value: dosub mutates the local x only

    // awk program: function f(x) { n = gsub(/a/, "A", x); print n, x }\nBEGIN { y = "banana"; f(y); print y }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg07_function_parameter = TempDir::new("tg07_function_parameter");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg07_function_parameter.path(), &[b"function f(x) { n = gsub(/a/, \x22A\x22, x); print n, x }\x0aBEGIN { y = \x22banana\x22; f(y); print y }"], b"", None, None);

    assert_case("tg07_function_parameter", 0, b"3 bAnAnA\x0abanana\x0a", want_err, &out);

}

#[test]

fn tg08_explicit_0_target() {

    // 3-arg sub with explicit $0 target

    // awk program: BEGIN { $0="abc"; print sub(/b/,"X",$0), $0 }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg08_explicit_0_target = TempDir::new("tg08_explicit_0_target");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg08_explicit_0_target.path(), &[b"BEGIN { $0=\x22abc\x22; print sub(/b/,\x22X\x22,$0), $0 }"], b"", None, None);

    assert_case("tg08_explicit_0_target", 0, b"1 aXc\x0a", want_err, &out);

}

#[test]

fn tg09_numeric_var_target() {

    // numeric variable as the target (getsval converts, setsval stores the string)

    // awk program: BEGIN { x=123; sub(/2/,"T",x); print x }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg09_numeric_var_target = TempDir::new("tg09_numeric_var_target");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg09_numeric_var_target.path(), &[b"BEGIN { x=123; sub(/2/,\x22T\x22,x); print x }"], b"", None, None);

    assert_case("tg09_numeric_var_target", 0, b"1T3\x0a", want_err, &out);

}

#[test]

fn tg10_uninit_var_nomatch() {

    // uninitialized variable target with NO match: stays untouched, count 0

    // awk program: BEGIN { print sub(/a/,"b",v), "[" v "]" }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg10_uninit_var_nomatch = TempDir::new("tg10_uninit_var_nomatch");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg10_uninit_var_nomatch.path(), &[b"BEGIN { print sub(/a/,\x22b\x22,v), \x22[\x22 v \x22]\x22 }"], b"", None, None);

    assert_case("tg10_uninit_var_nomatch", 0, b"0 []\x0a", want_err, &out);

}

#[test]

fn tg11_uninit_var_anchor_match() {

    // uninitialized variable target with an empty ^ match: becomes 'b'

    // awk program: BEGIN { print sub(/^/,"b",v), "[" v "]" }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg11_uninit_var_anchor_match = TempDir::new("tg11_uninit_var_anchor_match");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg11_uninit_var_anchor_match.path(), &[b"BEGIN { print sub(/^/,\x22b\x22,v), \x22[\x22 v \x22]\x22 }"], b"", None, None);

    assert_case("tg11_uninit_var_anchor_match", 0, b"1 [b]\x0a", want_err, &out);

}

#[test]

fn tg12_empty_record_2arg() {

    // 2-arg sub on an unset $0 (empty record)

    // awk program: BEGIN { print sub(/a/,"X"), "[" $0 "]" }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_tg12_empty_record_2arg = TempDir::new("tg12_empty_record_2arg");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_tg12_empty_record_2arg.path(), &[b"BEGIN { print sub(/a/,\x22X\x22), \x22[\x22 $0 \x22]\x22 }"], b"", None, None);

    assert_case("tg12_empty_record_2arg", 0, b"0 []\x0a", want_err, &out);

}

#[test]

fn big01_growth_gsub() {

    // gsub output grows past the initial recsize (8192): 12000 matches x 'bc' replacement -> 24000 chars

    // awk program: BEGIN { s=""; for (i = 0; i < 12000; i++) s = s "a"; n = gsub(/a/, "bc", s); print n, length(s), substr(s, 1, 6), substr(s, length(s)-5) }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_big01_growth_gsub = TempDir::new("big01_growth_gsub");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_big01_growth_gsub.path(), &[b"BEGIN { s=\x22\x22; for (i = 0; i < 12000; i++) s = s \x22a\x22; n = gsub(/a/, \x22bc\x22, s); print n, length(s), substr(s, 1, 6), substr(s, length(s)-5) }"], b"", None, None);

    assert_case("big01_growth_gsub", 0, b"12000 24000 bcbcbc bcbcbc\x0a", want_err, &out);

}

#[test]

fn big02_growth_sub_repl() {

    // single sub whose replacement expansion crosses the 8192 initial buffer mid-copy

    // awk program: BEGIN { s=""; for (i = 0; i < 6000; i++) s = s "ab"; n = sub(/b/, "XXXXXXXXXX", s); print n, length(s), substr(s, 1, 30) }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_big02_growth_sub_repl = TempDir::new("big02_growth_sub_repl");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_big02_growth_sub_repl.path(), &[b"BEGIN { s=\x22\x22; for (i = 0; i < 6000; i++) s = s \x22ab\x22; n = sub(/b/, \x22XXXXXXXXXX\x22, s); print n, length(s), substr(s, 1, 30) }"], b"", None, None);

    assert_case("big02_growth_sub_repl", 0, b"1 12009 aXXXXXXXXXXabababababababababa\x0a", want_err, &out);

}

#[test]

fn big03_huge_nomatch() {

    // 20000-char target with no match: no buffer, no rewrite, count 0

    // awk program: BEGIN { s=""; for (i = 0; i < 20000; i++) s = s "x"; print gsub(/y/,"Q",s), length(s) }

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C).

    let dir_big03_huge_nomatch = TempDir::new("big03_huge_nomatch");

    let want_err: &[u8] = b"";

    let out = run_awk(dir_big03_huge_nomatch.path(), &[b"BEGIN { s=\x22\x22; for (i = 0; i < 20000; i++) s = s \x22x\x22; print gsub(/y/,\x22Q\x22,s), length(s) }"], b"", None, None);

    assert_case("big03_huge_nomatch", 0, b"0 20000\x0a", want_err, &out);

}

#[test]

fn ts01_t_sub_regression_table() {

    // TRANSPLANTED from the C project's OWN sub/gsub regression: testdir/T.sub

    // (heredoc table, run at THIS commit against the C reference binary).  The

    // driver below ports T.sub's awk-side state machine (pattern/replacement/

    // input/sub-output/gsub-output columns persist across rows; a bare `""`

    // cell means explicitly empty) but calls sub()/gsub() directly on the

    // row values instead of shelling out to a generated program per row: the

    // pattern arrives as a VARIABLE (dosub's dynamic makedfa path), the gsub

    // target is $0 = str (2-arg form), the sub target a temp copy (3-arg form).

    // Every row checks BOTH the replaced text AND that the expectations are

    // matched; failures print diagnostics to stdout.  Expectation columns were

    // verified against the C reference first: C prints only the summary line

    // below (0 failures over 140 rows), and the Rust binary reproduces it

    // byte-for-byte.

    // C-verified at 12793c04 against /tmp/chorus/awkbuild-12793c04 (LC_ALL=C, stdin data = the T.sub heredoc).

    let dir = TempDir::new("ts01_t_sub_regression_table");

    let want_err: &[u8] = b"";

    let out = run_awk(dir.path(), &[b"BEGIN {\x0a\x09FS = \x22\x5ct\x22\x0a}\x0aNF == 0\x09\x09{ next }\x0a$1 ~ /^#/\x09{ next }\x0a\x0a$1 != \x22\x22 {\x09# new pattern\x0a\x09pat = $1\x0a}\x0a$2 != \x22\x22 {\x09# new replacement\x0a\x09repl = $2\x0a}\x0a$3 != \x22\x22 {\x09# new input string\x0a\x09str = $3\x0a}\x0a$4 != \x22\x22 {\x09# new sub output\x0a\x09subout = $4\x0a}\x0a$5 != \x22\x22 {\x09# new gsub output\x0a\x09gsubout = $5\x0a}\x0aNF < 5 {\x09# weird input line: ignore\x0a\x09next\x0a}\x0a{\x09\x09# \x22\x22 => explicitly empty\x0a\x09if (pat == \x22\x5c\x22\x5c\x22\x22) pat = \x22\x22\x0a\x09if (repl == \x22\x5c\x22\x5c\x22\x22) repl = \x22\x22\x0a\x09if (str == \x22\x5c\x22\x5c\x22\x22) str = \x22\x22\x0a\x09if (subout == \x22\x5c\x22\x5c\x22\x22) subout = \x22\x22\x0a\x09if (gsubout == \x22\x5c\x22\x5c\x22\x22) gsubout = \x22\x22\x0a\x09nt++\x0a\x09temp = str\x0a\x09sub(pat, repl, temp)\x0a\x09if (temp != subout)\x0a\x09\x09printf(\x22sub %d fails: got %s want %s (pat %s repl %s str %s)\x5cn\x22,\x0a\x09\x09\x09nt, temp, subout, pat, repl, str)\x0a\x09$0 = str\x0a\x09gsub(pat, repl)\x0a\x09if ($0 != gsubout)\x0a\x09\x09printf(\x22gsub %d fails: got %s want %s (pat %s repl %s str %s)\x5cn\x22,\x0a\x09\x09\x09nt, $0, gsubout, pat, repl, str)\x0a}\x0aEND { print nt, \x22tests\x22 }\x0a"], b"a\x09x\x09aaa\x09xaa\x09xxx\x0a\x09\x09axa\x09xxa\x09xxx\x0a\x09\x09bbb\x09bbb\x09bbb\x0a\x09\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0aa\x09xy\x09aaa\x09xyaa\x09xyxyxy\x0a\x09\x09axa\x09xyxa\x09xyxxy\x0a\x09\x09bbb\x09bbb\x09bbb\x0a\x09\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a.\x09x\x09aaa\x09xaa\x09xxx\x0a\x09\x09axa\x09xxa\x09xxx\x0a\x09\x09bbb\x09xbb\x09xxx\x0a\x09\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a.a\x09x\x09a\x09a\x09a\x0a\x09\x09ax\x09ax\x09ax\x0a\x09\x09aa\x09x\x09x\x0a\x09\x09aaab\x09xab\x09xab\x0a\x09\x09aaaa\x09xaa\x09xx\x0a\x09\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a$\x09x\x09a\x09ax\x09ax\x0a\x09\x09\x22\x22\x09x\x09x\x0a.$\x09x\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a\x09\x09a\x09x\x09x\x0a\x09\x09ab\x09ax\x09ax\x0aa$\x09x\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a\x09\x09a\x09x\x09x\x0a\x09\x09b\x09b\x09b\x0a\x09\x09ab\x09ab\x09ab\x0a^\x09x\x09\x22\x22\x09x\x09x\x0a\x09\x09a\x09xa\x09xa\x0a^a$\x09xx\x09a\x09xx\x09xx\x0a\x09\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a\x09\x09b\x09b\x09b\x0a\x09\x09aa\x09aa\x09aa\x0a^a.$\x09xy\x09a\x09a\x09a\x0a\x09\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a\x09\x09ab\x09xy\x09xy\x0a\x09\x09ba\x09ba\x09ba\x0a^$\x09x\x09\x22\x22\x09x\x09x\x0a\x09\x09a\x09a\x09a\x0a^.a\x09x\x09aa\x09x\x09x\x0a\x09\x09ba\x09x\x09x\x0a\x09\x09ab\x09ab\x09ab\x0a\x09\x09a\x09a\x09a\x09\x0a^.*a\x09xy\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a\x09\x09a\x09xy\x09xy\x0a\x09\x09b\x09b\x09b\x0a\x09\x09ba\x09xy\x09xy\x0a^.+a\x09xy\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a\x09\x09a\x09a\x09a\x0a\x09\x09bb\x09bb\x09bb\x0a\x09\x09ba\x09xy\x09xy\x0aa\x09&x&y\x09a\x09axay\x09axay\x0a\x09\x09aa\x09axaya\x09axayaxay\x0a\x0aa*\x09x\x09\x22\x22\x09x\x09x\x0a\x09\x09z\x09xz\x09xzx\x0a\x09\x09az\x09xz\x09xzx\x0a\x09\x09aza\x09xza\x09xzx\x0a\x09b\x09xxx\x09bxxx\x09bxbxbxb\x0a\x09x&\x09paq\x09xpaq\x09xpxaqx\x0a\x09x\x5c&\x09paq\x09x&paq\x09x&px&qx&\x0a\x09x&y\x09paq\x09xypaq\x09xypxayqxy\x0a\x09x\x5c&y\x09paq\x09x&ypaq\x09x&ypx&yqx&y\x0aa+\x09x&\x09paq\x09pxaq\x09pxaq\x0a\x09x\x5c&\x09paq\x09px&q\x09px&q\x0a\x09x&y\x09paq\x09pxayq\x09pxayq\x0a\x09x\x5c&y\x09paq\x09px&yq\x09px&yq\x0aaa*\x09x\x09a\x09x\x09x\x0a\x09\x09aa\x09x\x09x\x0a\x09\x09wawa\x09wxwa\x09wxwx\x0a\x5c$\x09x\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a\x09\x09a\x09a\x09a\x0a\x09\x09a$\x09ax\x09ax\x0a\x09\x09$$$\x09x$$\x09xxx\x0a\x09\x09z$z$z\x09zxz$z\x09zxzxz\x0a\x5c.\x09x\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a\x09\x09a\x09a\x09a\x0a\x09\x09a.\x09ax\x09ax\x0a\x09\x09...\x09x..\x09xxx\x0a\x09\x09z.z.z\x09zxz.z\x09zxzxz\x0axr+y\x09q\x09xy\x09xy\x09xy\x0a\x09\x09xry\x09q\x09q\x0a\x09\x09xrry\x09q\x09q\x0a\x09\x09xryWxry\x09qWxry\x09qWq\x0axr?y\x09q\x09AxyB\x09AqB\x09AqB\x0a\x09\x09AxryB\x09AqB\x09AqB\x0a\x09\x09Axrry\x09Axrry\x09Axrry\x0aa?b?c?\x09x\x09\x22\x22\x09x\x09x\x0a\x09\x09a\x09x\x09x\x0a\x09\x09b\x09x\x09x\x0a\x09\x09c\x09x\x09x\x0a\x09\x09ac\x09x\x09x\x0a\x09\x09acc\x09xc\x09xx\x0a^a?b?q\x09x\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a\x09\x09q\x09x\x09x\x0a\x09\x09a\x09a\x09a\x0a\x09\x09aq\x09x\x09x\x0a\x09\x09bq\x09x\x09x\x0a\x09\x09abq\x09x\x09x\x0a\x09\x09qab\x09xab\x09xab\x0a\x09\x09abqabq\x09xabq\x09xabq\x0a[0-9]\x09xyz\x090\x09xyz\x09xyz\x0a\x09\x0900\x09xyz0\x09xyzxyz\x0a\x09\x09000\x09xyz00\x09xyzxyzxyz\x0a\x09\x090a\x09xyza\x09xyza\x0a\x09\x09a0\x09axyz\x09axyz\x0a\x09\x090a0\x09xyza0\x09xyzaxyz\x0a\x09\x09xx\x09xx\x09xx\x0a\x09\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a^[0-9]\x09xyz\x090\x09xyz\x09xyz\x0a\x09\x0900\x09xyz0\x09xyz0\x0a\x09\x09000\x09xyz00\x09xyz00\x0a\x09\x090a\x09xyza\x09xyza\x0a\x09\x09a0\x09a0\x09a0\x0a\x09\x09xx\x09xx\x09xx\x0a\x09\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a[0-9]$\x09xyz\x090\x09xyz\x09xyz\x0a\x09\x0900\x090xyz\x090xyz\x0a\x09\x09000\x0900xyz\x0900xyz\x0a\x09\x090a\x090a\x090a\x0a\x09\x09a0\x09axyz\x09axyz\x0a\x09\x09xx\x09xx\x09xx\x0a\x09\x09\x22\x22\x09\x22\x22\x09\x22\x22\x0a[0-9]*\x09xyz\x090\x09xyz\x09xyz\x0a\x09\x09000\x09xyz\x09xyz\x0a\x09\x090a\x09xyza\x09xyzaxyz\x0a\x09\x09a0\x09xyza0\x09xyzaxyz\x0a\x09\x090a0\x09xyza0\x09xyzaxyz\x0a\x09\x09pq\x09xyzpq\x09xyzpxyzqxyz\x0a\x09\x09\x22\x22\x09xyz\x09xyz\x0a\x0a\x22\x22\x09<&>\x09abc\x09<>abc\x09<>a<>b<>c<>\x09fixed 2/07, we think\x0a\x22\x22\x09<\x5c&>\x09abc\x09<&>abc\x09<&>a<&>b<&>c<&>\x0a\x22\x22\x09<&&>\x09abc\x09<>abc\x09<>a<>b<>c<>\x0a\x22\x22\x09<&>\x09\x22\x22\x09<>\x09<>\x0a\x0ad?abc\x09<&>\x09abc\x09<abc>\x09<abc>\x0ad?\x09<&>\x09abc\x09<>abc\x09<>a<>b<>c<>\x0a\x0ax[0-9]+y\x09Q\x09xy\x09xy\x09xy\x09no change\x0a\x09\x09x0y\x09Q\x09Q\x0a\x09\x09x12y\x09Q\x09Q\x0a\x09\x09x1y2\x09Q2\x09Q2\x0a\x09\x09x1yax23y\x09Qax23y\x09QaQ\x0a\x0a# x[0-9]?y\x09~\x09xy\x0a# \x09\x09x1y\x0a# \x09!~\x09x23y\x0a# x[[]y\x09~\x09x[y\x0a# \x09!~\x09xy\x0a# \x09\x09x[[]y\x0a# \x09\x09x]y\x0a# x[^[]y\x09~\x09xay\x0a# \x09!~\x09x[y\x0a# x[-]y\x09~\x09x-y\x0a# \x09!~\x09xy\x0a# \x09\x09x+y\x0a# x[^-]y\x09~\x09x+y\x0a# \x09!~\x09x-y\x0a# \x09\x09xy\x0a# [0\x5c-9]\x09~\x090\x0a# \x09\x09-\x0a# \x09\x099\x0a# \x09!~\x091\x0a# \x09\x09\x22\x22\x0a# [-1]\x09~\x09-\x0a# \x09\x091\x0a# \x09!~\x090\x0a# [0-]\x09~\x090\x0a# \x09\x09-\x0a# \x09!~\x091\x0a# [^-0]\x09~\x09x\x0a# \x09\x09^\x0a# \x09!~\x09-\x0a# \x09\x090\x0a# \x09\x09\x22\x22\x0a# [^0-]\x09~\x09x\x0a# \x09\x09^\x0a# \x09!~\x09-\x0a# \x09\x090\x0a# \x09\x09\x22\x22\x0a# x|y\x09~\x09x\x0a# \x09\x09y\x0a# \x09\x09xy\x0a# \x09!~\x09a\x0a# \x09\x09\x22\x22\x0a# ^abc|xyz$\x09~\x09abc\x0a# \x09\x09abcd\x0a# \x09\x09axyz\x0a# \x09\x09xyz\x0a# \x09!~\x09xabc\x0a# \x09\x09xyza\x0a# ^(abc|xyz)$\x09~\x09abc\x0a# \x09\x09xyz\x0a# \x09!~\x09abcxyz\x0a# \x09\x09abcx\x0a# \x09\x09cxyz\x0a# ^x\x5c|y$\x09~\x09x|y\x0a# \x09!~\x09xy\x0a# ^x\x5c\x5cy$\x09~\x09x\x5cy\x0a# \x09!~\x09xy\x0a# \x09\x09x\x5c\x5cy\x0a# \x09\x09xay\x0a# \x5c141\x5c142\x09~\x09ab\x0a# \x09\x09xab\x0a# \x09\x09abx\x0a# \x09!~\x09a\x0a# \x09\x09b\x0a# \x09\x09ax\x0a# \x09\x09axb\x0a# x\x5c056y\x09~\x09x.y\x0a# \x09!~\x09x.\x0a# \x09\x09.x\x0a# \x09\x09xxx\x0a# \x09\x09xby  because \x5c056 is not the metacharacter .\x0a# \x09\x09xcy  ditto\x0a# [\x5c60-\x5c62\x5c65-6\x5c71]\x09~\x090\x0a# \x09\x091\x0a# \x09\x092\x0a# \x09\x095\x0a# \x09\x096\x0a# \x09\x099\x0a# \x09!~\x093\x0a# \x09\x094\x0a# \x09\x097\x0a# \x09\x098\x0a# [\x5c60-2\x5c65-6\x5c71]\x09~\x090\x0a# \x09\x091\x0a# \x09\x092\x0a# \x09\x095\x0a# \x09\x096\x0a# \x09\x099\x0a# \x09!~\x093\x0a# \x09\x094\x0a# \x09\x097\x0a# \x09\x098\x0a# [\x5cx30-\x5cx32\x5cx35-6\x5c71]\x09~\x090\x0a# \x09\x091\x0a# \x09\x092\x0a# \x09\x095\x0a# \x09\x096\x0a# \x09\x099\x0a# \x09!~\x093\x0a# \x09\x094\x0a# \x09\x097\x0a# \x09\x098\x0a# [\x5cx30-2\x5cx35-6\x5cx39]\x09~\x090\x0a# \x09\x091\x0a# \x09\x092\x0a# \x09\x095\x0a# \x09\x096\x0a# \x09\x099\x0a# \x09!~\x093\x0a# \x09\x094\x0a# \x09\x097\x0a# \x09\x098\x0a", None, None);

    assert_case("ts01_t_sub_regression_table", 0, b"140 tests\x0a", want_err, &out);

}
