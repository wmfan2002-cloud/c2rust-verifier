// Durable integration tests for the `awk` binary (crate `awk`) covering the
// semantics of unit e8fd02aa39ed ("Fix use-after-free in split", version
// 20220601): run.c's `split` now releases the source cell IMMEDIATELY after
// `strdup(getsval(y))` instead of at the end of the function, fixing a
// heap-use-after-free when the source string cell lives in the destination
// array that split() then wipes:
//
//     BEGIN { a[1]="a b"; print split(a[1],a),a[1],a[2] }   -> 2 a b
//
// (pre-fix C aborts under ASAN at the late tempfree).  The Rust mirror in
// src/run.rs `split` mirrors this: it copies the source into an owned
// `content` and releases the tempcell before wiping the destination array.
// These tests drive every split shape where the source cell aliases the
// wiped destination (default whitespace FS, regex FS, single-char FS, empty-
// FS char split, empty-regex sep, temps, numeric and empty sources, repeated
// in-place splits) through the CLI, plus an end-to-end main-loop variant over
// a real input file.
//
// The second section (nl01..nl11) adds the single-char-separator newline-scan
// regression for unit 11332a42 ("scan bug [newline] in split in the case the
// separator is a single character"): a literal '\n' inside the source string
// is ordinary field content again, documented in the section header below.
//
// GOLDEN PROVENANCE: every expected byte below was captured by running the C
// reference binary built from THIS unit's C view (commit e8fd02aa39ed, "Fix
// use-after-free in split", /tmp/chorus/awk-post/a.out, built 2026-09-04 from
// the C worktree /home/fcs/.chorus/c-worktrees/onetrueawk-9edc5fc89b49-view)
// on the identical input: stdout, stderr and exit code match byte-for-byte
// (stderr empty and exit 0 for every case below; the C run was executed with
// LC_ALL=C from an empty scratch dir).  argv0 appears only in messages; C
// output was captured with the binary path normalized to %BIN% and the tests
// substitute the real path at runtime.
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
fn sp01_commit_repro_source_in_wiped_array() {
    // C-verified command: awk 'BEGIN {
    //   a[1]="a b";
    //   print split(a[1],a),a[1],a[2];
    // }'   (C exit 0)
    // The commit's own repro (Todd C. Miller): the source cell a[1] lives in
    // the destination array a that split() wipes — the pre-fix C freed it at
    // the late tempfree (heap-use-after-free under ASAN).  Post-fix C prints
    // "2 a b".
    let dir = TempDir::new("sp01");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN {\x0a  a[1]=\x22a b\x22;\x0a  print split(a[1],a),a[1],a[2];\x0a}"],
        b"",
        None,
        None,
    );
    assert_case("sp01", 0, b"2 a b\x0a", &want_err, &out);
}

#[test]
fn sp02_multi_dim_source_in_wiped_array() {
    // C-verified command: awk 'BEGIN { a[1,2]="x y z"; n=split(a[1,2],a);
    // print n, a[1], a[2], a[3], (1 SUBSEP 2) in a }'   (C exit 0)
    // Source is the multi-dim element a[1,2] (key "1\0342") of the array
    // being wiped; after the split the multi-dim key must be gone (last 0).
    let dir = TempDir::new("sp02");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1,2]=\x22x y z\x22; n=split(a[1,2],a); print n, a[1], a[2], a[3], (1 SUBSEP 2) in a }"],
        b"",
        None,
        None,
    );
    assert_case("sp02", 0, b"3 x y z 0\x0a", &want_err, &out);
}

#[test]
fn sp03_numeric_source_in_wiped_array() {
    // C-verified command: awk 'BEGIN { a[1]=42; print split(a[1],a), a[1],
    // a[2] }'   (C exit 0)
    // Numeric source element in the wiped array: getsval stringifies 42, the
    // array is wiped, split yields one element; a[2] is empty after the wipe,
    // so print of the three args (OFS " ") leaves a trailing space: "1 42 \n".
    let dir = TempDir::new("sp03");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=42; print split(a[1],a), a[1], a[2] }"],
        b"",
        None,
        None,
    );
    assert_case("sp03", 0, b"1 42 \x0a", &want_err, &out);
}

#[test]
fn sp04_regex_fs_source_in_wiped_array() {
    // C-verified command: awk 'BEGIN { a[1]="x,y,z"; print split(a[1],a,/,/),
    // a[1], a[2], a[3] }'   (C exit 0)
    // Regex-FS (third arg /,/) path of split with the source cell inside the
    // destination array.
    let dir = TempDir::new("sp04");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=\x22x,y,z\x22; print split(a[1],a,/,/), a[1], a[2], a[3] }"],
        b"",
        None,
        None,
    );
    assert_case("sp04", 0, b"3 x y z\x0a", &want_err, &out);
}

#[test]
fn sp05_single_char_fs_source_in_wiped_array() {
    // C-verified command: awk 'BEGIN { a[1]="a:b:c"; print split(a[1],a,":"),
    // a[1], a[2], a[3] }'   (C exit 0)
    // Single-char FS string (":" — the C sep-is-one-char fast path) with the
    // source in the wiped destination array.
    let dir = TempDir::new("sp05");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=\x22a:b:c\x22; print split(a[1],a,\x22:\x22), a[1], a[2], a[3] }"],
        b"",
        None,
        None,
    );
    assert_case("sp05", 0, b"3 a b c\x0a", &want_err, &out);
}

#[test]
fn sp06_empty_fs_char_split_source_in_wiped_array() {
    // C-verified command: awk 'BEGIN { a[1]="abc"; print split(a[1],a,""),
    // a[1], a[2], a[3] }'   (C exit 0)
    // Empty-string FS -> per-character split, source cell inside the wiped
    // destination array.
    let dir = TempDir::new("sp06");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=\x22abc\x22; print split(a[1],a,\x22\x22), a[1], a[2], a[3] }"],
        b"",
        None,
        None,
    );
    assert_case("sp06", 0, b"3 a b c\x0a", &want_err, &out);
}

#[test]
fn sp07_empty_regex_sep_source_in_wiped_array() {
    // C-verified command: awk 'BEGIN { a[1]="ab"; print split(a[1],a,//),
    // a[1], a[2] }'   (C exit 0)
    // Empty-regex // third arg: treated as an empty separator (char split) by
    // this awk; source cell inside the wiped array.
    let dir = TempDir::new("sp07");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=\x22ab\x22; print split(a[1],a,//), a[1], a[2] }"],
        b"",
        None,
        None,
    );
    assert_case("sp07", 0, b"2 a b\x0a", &want_err, &out);
}

#[test]
fn sp08_whitespace_fs_tabs_source_in_wiped_array() {
    // C-verified command: awk 'BEGIN { a[1]="  spaced\tout  ";
    // print split(a[1],a), a[1], a[2] }'   (C exit 0)
    // Default whitespace FS (no third arg): leading/trailing blanks and an
    // interior tab are separators -> 2 fields "spaced" and "out" (interior
    // runs of whitespace collapse to a single separator).
    let dir = TempDir::new("sp08");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=\x22  spaced\x5ctout  \x22; print split(a[1],a), a[1], a[2] }"],
        b"",
        None,
        None,
    );
    assert_case("sp08", 0, b"2 spaced out\x0a", &want_err, &out);
}

#[test]
fn sp09_source_is_temp_not_in_array() {
    // C-verified command: awk 'BEGIN { a[1]="a b"; s = a[1] " c";
    // print split(s, a), a[1], a[2], a[3] }'   (C exit 0)
    // Source is a concatenation temp (not an element of a): the early
    // tempfree releases the temp cell right after the strdup; the split then
    // wipes a (which held "a b" from the earlier assignment) and stores the
    // three pieces.
    let dir = TempDir::new("sp09");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=\x22a b\x22; s = a[1] \x22 c\x22; print split(s, a), a[1], a[2], a[3] }"],
        b"",
        None,
        None,
    );
    assert_case("sp09", 0, b"3 a b c\x0a", &want_err, &out);
}

#[test]
fn sp10_two_live_elements_source_is_element_1() {
    // C-verified command: awk 'BEGIN { a[1]="p q"; a[2]="r";
    // print split(a[1],a), a[1], a[2] }'   (C exit 0)
    // Two live elements before the split, source is element 1: the wipe must
    // remove the stale a[2]="r" while the copied source survives.
    let dir = TempDir::new("sp10");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=\x22p q\x22; a[2]=\x22r\x22; print split(a[1],a), a[1], a[2] }"],
        b"",
        None,
        None,
    );
    assert_case("sp10", 0, b"2 p q\x0a", &want_err, &out);
}

#[test]
fn sp11_empty_source() {
    // C-verified command: awk 'BEGIN { a[1]=""; print split(a[1],a), (1 in a) }'
    //   (C exit 0)
    // Empty source: split returns 0 and the wipe leaves 1 not in a.
    let dir = TempDir::new("sp11");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=\x22\x22; print split(a[1],a), (1 in a) }"],
        b"",
        None,
        None,
    );
    assert_case("sp11", 0, b"0 0\x0a", &want_err, &out);
}

#[test]
fn sp12_double_in_place_use() {
    // C-verified command: awk 'BEGIN { a[1]="a b"; print split(a[1],a)
    // split(a[2],a) }'   (C exit 0)
    // Two in-place splits in one print: the first leaves a[1]="a" a[2]="b",
    // the second splits a[2] ("b") back into a -> 1 element, so the two
    // return values concatenate as "2" then "1" -> 21.
    let dir = TempDir::new("sp12");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { a[1]=\x22a b\x22; print split(a[1],a) split(a[2],a) }"],
        b"",
        None,
        None,
    );
    assert_case("sp12", 0, b"21\x0a", &want_err, &out);
}

#[test]
fn sp13_main_loop_default_fs_real_file() {
    // C-verified command: (input file "input13.txt", 4 records:
    //   alpha beta
    //   gamma
    //   delta epsilon zeta
    //   omega
    // ) awk '{ a[NR] = $0; n = split(a[NR], a);
    //   print NR ": n=" n " a1=[" a[1] "] a2=[" a[2] "]" }' input13.txt
    //   (C exit 0)
    // End-to-end main-loop variant over a real input file with the default
    // FS: each record's text is stashed at a[NR] and immediately split back
    // into a — so every split source IS an element of the wiped destination
    // (record 1 splits a[1]="alpha beta"; record 2 first overwrites the stale
    // a[2] from record 1 with "gamma", then splits that live element; record
    // 3 splits a[3]; record 4 splits a[4] after wiping record 3's three
    // elements).  Single-field records (2, 4) leave a[2] empty after the
    // wipe -> "a2=[]".
    let dir = TempDir::new("sp13");
    let want_err = subst_bin(b"");
    write_files(
        dir.path(),
        &[(
            "input13.txt",
            b"alpha beta\x0agamma\x0adelta epsilon zeta\x0aomega\x0a",
        )],
    );
    let out = run_awk(
        dir.path(),
        &[b"{ a[NR] = $0; n = split(a[NR], a); print NR \x22: n=\x22 n \x22 a1=[\x22 a[1] \x22] a2=[\x22 a[2] \x22]\x22 }", b"input13.txt"],
        b"",
        None,
        None,
    );
    assert_case(
        "sp13",
        0,
        b"1: n=2 a1=[alpha] a2=[beta]\x0a2: n=1 a1=[gamma] a2=[]\x0a3: n=3 a1=[delta] a2=[epsilon]\x0a4: n=1 a1=[omega] a2=[]\x0a",
        &want_err,
        &out,
    );
}

// ---------------------------------------------------------------------------
// Unit 11332a42 ("scan bug [newline] in split in the case the separator is a
// single character", parent ae724691): the single-char-separator field scan in
// C run.c removed the `*s != '\n'` clause — a literal '\n' inside the split
// SOURCE string is ordinary field content and no longer terminates the field.
// Affected: split(s,a,",")-style single-char separators only.  UNCHANGED: the
// default whitespace branch (sep==' ', ISWS still treats '\n' as whitespace),
// sep itself being '\n' (newlines still split, they ARE the separator), the
// empty-sep char-split, the regex-sep branch, and the trailing-empty-field
// rule.
//
// GOLDEN PROVENANCE (this section): every expected byte below was captured by
// running the C reference binary built from THIS unit's C source at commit
// 11332a42 (git rev-parse HEAD == 11332a42e59f40f0b06760515e8e0bc7364bfc14;
// run.c diffed byte-identical to the C view) — the copy at
// /tmp/chorus/awkbuild-11332a42 (cp -a of the view + `make`, bison/cc recipe
// as in /tmp/chorus/awkbuild-583e894/build.log) — on the identical program:
// stdout, stderr and exit code match byte-for-byte (stderr empty and exit 0
// for every case; LC_ALL=C from an empty scratch dir).  The "pre-fix" notes
// were captured the same way from the PARENT build
// /tmp/chorus/awkbuild-ae724691/a.out (rev-parse HEAD == ae72469143...): they
// document what the old code returned so this section reads as a regression
// discriminator, not as a spec of the post-fix C.
// ---------------------------------------------------------------------------

#[test]
fn nl01_newline_inside_field_several_seps() {
    // awk 'BEGIN { n = split("a,b\nc,d", x, ","); print n; for (i=1;i<=n;i++)
    //   printf "[%s]", x[i]; print "" }'   (C exit 0, stderr empty)
    // "a,b\nc,d" has TWO commas; post-fix C treats the '\n' as content of the
    // middle field: n=3, fields "a", "b\nc", "d".  Pre-fix C returned n=4 with
    // fields [a][b][c][d] ('\n' swallowed as a field terminator).
    let dir = TempDir::new("nl01");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"a,b\\nc,d\", x, \",\"); print n; for (i=1;i<=n;i++) printf \"[%s]\", x[i]; print \"\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl01", 0, b"3\x0a[a][b\x0ac][d]\x0a", &want_err, &out);
}

#[test]
fn nl02_newline_no_sep_single_field() {
    // awk 'BEGIN { n = split("a\nb", x, ","); print n, "[" x[1] "]" }'
    //   (C exit 0, stderr empty)
    // No ',' at all: the whole source (newline included) is ONE field, n=1.
    // Pre-fix C returned n=2 (fields "a", "b") because '\n' ended field 1.
    let dir = TempDir::new("nl02");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"a\\nb\", x, \",\"); print n, \"[\" x[1] \"]\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl02", 0, b"1 [a\x0ab]\x0a", &want_err, &out);
}

#[test]
fn nl03_newline_between_commas_stays_in_field() {
    // awk 'BEGIN { n = split("x,y\nz,w", x, ","); print n; for (i=1;i<=n;i++)
    //   printf "[%s]", x[i]; print "" }'   (C exit 0, stderr empty)
    // '\n' between the two commas is content of field 2: n=3, "x", "y\nz",
    // "w".  Pre-fix C: n=4, [x][y][z][w].
    let dir = TempDir::new("nl03");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"x,y\\nz,w\", x, \",\"); print n; for (i=1;i<=n;i++) printf \"[%s]\", x[i]; print \"\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl03", 0, b"3\x0a[x][y\x0az][w]\x0a", &want_err, &out);
}

#[test]
fn nl04_sep_is_newline_still_splits() {
    // awk 'BEGIN { n = split("a\nb", x, "\n"); print n, "[" x[1] "]", "[" x[2] "]" }'
    //   (C exit 0, stderr empty)
    // When the SEPARATOR ITSELF is '\n' (FS="\n"), newlines still split: n=2,
    // "a", "b" — unchanged by the commit (pre-fix C identical).
    let dir = TempDir::new("nl04");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"a\\nb\", x, \"\\n\"); print n, \"[\" x[1] \"]\", \"[\" x[2] \"]\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl04", 0, b"2 [a] [b]\x0a", &want_err, &out);
}

#[test]
fn nl05_default_fs_whitespace_newline_still_whitespace() {
    // awk 'BEGIN { n = split("a\n b", x); print n, "[" x[1] "]", "[" x[2] "]" }'
    //   (C exit 0, stderr empty)
    // Default FS (whitespace branch, sep==' '): ISWS still treats '\n' as
    // whitespace, unchanged by the commit: n=2, "a", "b".
    let dir = TempDir::new("nl05");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"a\\n b\", x); print n, \"[\" x[1] \"]\", \"[\" x[2] \"]\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl05", 0, b"2 [a] [b]\x0a", &want_err, &out);
}

#[test]
fn nl06_trailing_sep_after_newline_content() {
    // awk 'BEGIN { n = split("p,q\nr,", x, ","); print n; for (i=1;i<=n;i++)
    //   printf "[%s]", x[i]; print "" }'   (C exit 0, stderr empty)
    // Trailing ',' still yields a trailing EMPTY field (that rule is
    // unchanged), and the '\n' stays inside field 2: n=3, "p", "q\nr", "".
    // Pre-fix C: n=4, [p][q][r][].
    let dir = TempDir::new("nl06");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"p,q\\nr,\", x, \",\"); print n; for (i=1;i<=n;i++) printf \"[%s]\", x[i]; print \"\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl06", 0, b"3\x0a[p][q\x0ar][]\x0a", &want_err, &out);
}

#[test]
fn nl07_absent_sep_newline_kept() {
    // awk 'BEGIN { n = split("s\nt", x, ":"); print n, "[" x[1] "]" }'
    //   (C exit 0, stderr empty)
    // Single-char sep ':' not present: whole source incl. '\n' is one field,
    // n=1.  Pre-fix C: n=2 (fields "s", "t").
    let dir = TempDir::new("nl07");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"s\\nt\", x, \":\"); print n, \"[\" x[1] \"]\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl07", 0, b"1 [s\x0at]\x0a", &want_err, &out);
}

#[test]
fn nl08_leading_newline_kept_in_field() {
    // awk 'BEGIN { n = split("\na", x, ","); print n, "[" x[1] "]" }'
    //   (C exit 0, stderr empty)
    // Source STARTING with '\n': post-fix the newline is content, n=1 with
    // field "\na".  Pre-fix C: n=2, x[1]="" (empty first field at the '\n')
    // and x[2]="a".
    let dir = TempDir::new("nl08");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"\\na\", x, \",\"); print n, \"[\" x[1] \"]\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl08", 0, b"1 [\x0aa]\x0a", &want_err, &out);
}

#[test]
fn nl09_trailing_sep_empty_field_newline_kept() {
    // awk 'BEGIN { n = split("x\ny,", x, ","); print n; for (i=1;i<=n;i++)
    //   printf "[%s]", x[i]; print "" }'   (C exit 0, stderr empty)
    // Trailing ',' -> trailing empty field, '\n' inside field 1: n=2, "x\ny",
    // "".  Pre-fix C: n=3, [x][y][].
    let dir = TempDir::new("nl09");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"x\\ny,\", x, \",\"); print n; for (i=1;i<=n;i++) printf \"[%s]\", x[i]; print \"\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl09", 0, b"2\x0a[x\x0ay][]\x0a", &want_err, &out);
}

#[test]
fn nl10_consecutive_newlines_kept_in_field() {
    // awk 'BEGIN { n = split("a\n\nb", x, ","); print n, "[" x[1] "]" }'
    //   (C exit 0, stderr empty)
    // Two consecutive '\n's (no ',' anywhere): post-fix both are content,
    // n=1 with field "a\n\nb".  Pre-fix C: n=3, fields "a", "", "b".
    let dir = TempDir::new("nl10");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"a\\n\\nb\", x, \",\"); print n, \"[\" x[1] \"]\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl10", 0, b"1 [a\x0a\x0ab]\x0a", &want_err, &out);
}

#[test]
fn nl11_sep_newline_final_field_trailing() {
    // awk 'BEGIN { n = split("a\n", x, "\n"); print n, "[" x[1] "]", "[" x[2] "]" }'
    //   (C exit 0, stderr empty)
    // sep == '\n' with the source ENDING in the separator: the trailing
    // empty field rule still applies (n=2, "a", "") — unchanged by the
    // commit (pre-fix C identical).  Guards the sep=='\n' branch against
    // over-correction.
    let dir = TempDir::new("nl11");
    let want_err = subst_bin(b"");
    let out = run_awk(
        dir.path(),
        &[b"BEGIN { n = split(\"a\\n\", x, \"\\n\"); print n, \"[\" x[1] \"]\", \"[\" x[2] \"]\" }"],
        b"",
        None,
        None,
    );
    assert_case("nl11", 0, b"2 [a] []\x0a", &want_err, &out);
}
