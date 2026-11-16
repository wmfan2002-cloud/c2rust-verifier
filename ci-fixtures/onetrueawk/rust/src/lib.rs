//! lib.rs — record reading, field splitting, and the error machinery of the
//! One True AWK mirror (C file `lib.c`, 842 lines, at commit 8fd1d697664f
//! "version 20220530"), ported per the CHORUS plan §4/§5/§8/§9/§10/§12.2/§13.
//!
//! Every non-static C function of lib.c keeps its exact C name (coverage
//! oracles match names); module map with C line numbers:
//!
//! | C (lib.c)                       | Rust | notes |
//! |---------------------------------|------|-------|
//! | `recinit` (63)                  | `pub fn recinit(n: usize)` | |
//! | `makefields` (77)               | `pub fn makefields(n1: i32, n2: i32)` | |
//! | `initgetrec` (92)               | `pub fn initgetrec()` | |
//! | `savefs` (123)                  | `pub fn savefs()` | |
//! | `getrec` (140)                  | `pub fn getrec(pbuf: &mut Vec<u8>, pbufsize: &mut usize, isrecord: bool) -> i32` | §5 buffer-ref shape |
//! | `nextfile` (216)                | `pub fn nextfile()` | |
//! | `readcsvrec` (298)              | `pub fn readcsvrec(pbuf: &mut Vec<u8>, pbufsize: &mut usize, inf: &mut AwkFile, _newflag: bool) -> i32` | CSV record reader (line refs now from the csv-merge tree) |
//! | `readrec` (224)                 | `pub fn readrec(pbuf: &mut Vec<u8>, pbufsize: &mut usize, inf: &mut AwkFile, newflag: bool) -> i32` | `--csv` branch calls [`readcsvrec`] (lib.c:233-235) |
//! | `getargv` (336)                 | `pub fn getargv(n: i32) -> Option<BStr>` | C NULL = None |
//! | `setclvar` (298)                | `pub fn setclvar(s: &[u8])` | buffer left unchanged (C restores `*e='='`) |
//! | `fldbld` (318)                  | `pub fn fldbld()` | |
//! | `cleanfld` (430)                | `pub fn cleanfld(n1: i32, n2: i32)` | |
//! | `newfld` (444)                  | `pub fn newfld(n: i32)` | |
//! | `setlastfld` (453)              | `pub fn setlastfld(n: i32)` | |
//! | `fieldadr` (468)                | `pub fn fieldadr(n: i32) -> Cell` | |
//! | `growfldtab` (477)              | `pub fn growfldtab(n: i32)` | |
//! | `refldbld` (495)                | `pub fn refldbld(rec: &[u8], fs: &[u8]) -> i32` | |
//! | `recbld` (542)                  | `pub fn recbld()` | |
//! | `yyerror` (581)                 | `pub fn yyerror(s: &[u8])` | |
//! | `SYNTAX` (586)                  | `pub fn SYNTAX(fmt: &[u8], args: &[MsgArg])` | |
//! | `bracecheck` (610)              | `pub fn bracecheck()` | |
//! | `bcheck2` (624)                 | `pub fn bcheck2(n: i32, c1: u8, c2: u8)` | |
//! | `FATAL` (636)                   | `pub fn FATAL(fmt: &[u8], args: &[MsgArg]) -> !` | panic(Awexit::Fatal) per §8 |
//! | `WARNING` (652)                 | `pub fn WARNING(fmt: &[u8], args: &[MsgArg])` | |
//! | `error` (665)                   | `pub fn error()` | |
//! | `eprint` (688)                  | `pub fn eprint()` | |
//! | `bclass` (726)                  | `pub fn bclass(c: i32)` | |
//! | `errcheck` (738)                | `pub fn errcheck(x: Awkfloat, s: &[u8]) -> Awkfloat` | value-inspection, CONTRACT-NOTE below |
//! | `isclvar` (753)                 | `pub fn isclvar(s: &[u8]) -> bool` | |
//! | `is_valid_number` (783)         | `pub fn is_valid_number(s: &[u8], trailing_stuff_ok: bool, no_trailing: &mut bool, result: &mut f64) -> bool` | glibc-strtod-equivalent scanner below |
//!
//! C file-scope items owned elsewhere per plan §4: `EMPTY` → types, the
//! `errorflag` global → `g::errorflag()`, `record`/`recsize`/`fldtab`/
//! `nfields`/`donefld`/`donerec`/`lastfld`/`argno`/`infile`/`innew`/`file`
//! → `g`.  lib-local statics stay here as private thread-locals with their
//! C names: `inputFS`/`len_inputFS` (lib.c:47-48), `firsttime` (lib.c:138),
//! the `dollar0`/`dollar1` cell *templates* (lib.c:60-61) are inlined into
//! [`recinit`]/[`makefields`] (a fresh cell per slot, like C memcpy'ing the
//! template), and the function-static `been_here` counters of SYNTAX/
//! eprint/bracecheck (C names collide, so they are `syntax_been_here` /
//! `eprint_been_here` / `bracecheck_beenhere`).
//!
//! # Unresolved cross-module dependencies (later batches provide these)
//!
//! * `crate::run::adjbuf(buf, psiz, minlen, quantum, boff, whatrtn)` — the
//!   §5 shared buffer grower (plan §5, C run.c:115-119).  Contract: on
//!   entry `buf.len() == *psiz`; when `minlen > *psiz` grow (resize) so the
//!   invariant `buf.len() == *psiz` holds afterwards and `buf.len() >=
//!   minlen`; return false (or FATAL `"out of memory in %s"` when whatrtn
//!   is Some, per plan) only on allocation failure, which cannot occur.
//!   Byte offsets in `boff` stay valid (Vec::resize may move the heap
//!   block; C's pointer fix-up is a no-op here).
//! * `crate::run::stdin_stream() -> Rc<RefCell<AwkFile>>` — the one
//!   process-stdin AwkFile (run.rs files[] slot 0); lib uses it for the
//!   data-input stream when argv says `-` or no files were given, and
//!   compares stream identity with `Rc::ptr_eq` exactly where C tests
//!   `infile == stdin` (lib.c:160, 175-176, 205-206).  Must return the same
//!   Rc on every call so the `-f -`/data-input shared-position semantics of
//!   C hold.
//! * `crate::run::fflush_stdout_global()` — C `fflush(stdout)` before the
//!   FATAL/WARNING messages (lib.c:641, 657).  run.rs flushes its stdout
//!   AwkFile slot if it exists (nothing is buffered before stdinit — the
//!   parse-error case — and the call must then be a no-op).
//! * `crate::lex::input() -> i32` — the lexer's next-input-character
//!   function (lex.c:563-581).  Per the g.rs ebuf-ring contract it stores
//!   every returned character (EOF mapped to 0) into the ring via
//!   `g::ebuf_put`.  [`eprint`] drains the rest of the current source line
//!   through it and [`bracecheck`] drains the rest of the program.
//! * `crate::main::cursource() -> Option<BStr>` — the current `-f` program
//!   file name (main.c:251); SYNTAX/error print `" source file %s"` only
//!   while `compile_time == Compiling`.
//!
//! # Ownership notes / CONTRACT-NOTEs
//!
//! * **fields arena eliminated** (plan §5): C `fields`/`fieldssize`
//!   (lib.c:43-44) and the `sval` aliasing into them are gone; each field
//!   cell owns its `Sval::Str`.  `fldtab[0]`'s string is re-synced with the
//!   `record` buffer exactly where C aliases them: [`getrec`]'s normal
//!   record path (lib.c:189-196, truncated at the first NUL — C strlen
//!   semantics) and [`recbld`] (lib.c:569-572).
//! * **NUL pokes are NUL stores**: C `setptr(patbeg, '\0')` after a
//!   fnematch (readrec, lib.c:244) becomes `buf[patbeg] = 0` — the §5
//!   invariant `buf.len() == *pbufsize` must survive, so the buffer is NOT
//!   truncated (content is defined by the first NUL, exactly as in C).
//! * **`getargv` returns copies**; C's `setclvar` transiently pokes the
//!   `=` in the ARGV cell's own sval (lib.c:307) and restores it
//!   (`*e = '='`, lib.c:317, Mar-2022 fix f3d9187d4e0f) before returning,
//!   so the Rust model simply leaves ARGV cells unchanged (the getrec
//!   copy fed to the assignment never had to reproduce a truncation).
//!   Aug-2022 leak fix 13cb1f4 added `free(p)` (lib.c:316) after the
//!   DPRINTF: both C consumers of the qstring result (`setsymtab`,
//!   `setsval`) `tostring()`-copy it into the cell, so the `free` is pure
//!   memory hygiene — the port's owned `val` local (see
//!   `setclvar_symtab`) is released by drop at scope end instead
//!   (CONTRACT-NOTE below).
//! * **Directory data files**: C `fopen(dir, "r")` succeeds and reads hit
//!   EOF immediately (awk silently treats a directory argument as an empty
//!   file, verified against the reference).  Rust `File::open` refuses
//!   directories, so [`getrec`] substitutes an EOF stream
//!   (`AwkFile::open_readwrite_null`) when the failed path is a directory;
//!   any other open failure FATALs `"can't open file %s"` like C.  This
//!   argv-data-file site is C lib.c:162-181, a SEPARATE open from the
//!   redirection-site fix of commit ed43b8f6 ("don't try to read or write a
//!   directory", issue #249): that commit gated only `run.c openfile`
//!   (LT/GT/APPEND redirections via `getline`/`print`), and `lib.c` was left
//!   untouched, so C@ed43b8f6 still `fopen(dir, "r")`-succeeds for argv data
//!   files — this EOF-substitute MUST stay even though `src/run.rs
//!   openfile` now rejects existing directories before any stream exists.
//! * **`errcheck`** cannot inspect errno (Rust math never sets it).  Plan
//!   §10's value-inspection port: NaN → `"%s argument out of domain"`
//!   (C EDOM) and ±inf → `"%s result out of range"` (C ERANGE), both
//!   returning 1.0; otherwise x is returned.  Verified against the
//!   reference binary, the C behavior that this misses is glibc *underflow*
//!   to zero/denormal (e.g. `exp(-800)` prints a warning and 1 in C, 0
//!   silently here; `exp(-745)` — a denormal result with no glibc ERANGE —
//!   matches).  The 5 call sites (run.rs bltin/arith, C run.c:1081,1177,
//!   1626-1636) can be given the input value if full underflow parity is
//!   ever wanted.
//! * **Message text**: every literal is byte-exact from lib.c (§13
//!   catalog); `types::cmsg::format_msg` renders the directive parts.
//!   FATAL/WARNING print `{cmdname}: {msg}` then [`error`] (which prints
//!   `"\n"` plus the record/source context and calls [`eprint`]) — C
//!   lib.c:641-663; SYNTAX prints its own line (`" at source line %d"`,
//!   `" in function %s"`, `" source file %s"`), sets `errorflag = 2` and
//!   calls [`eprint`] (lib.c:594-605).  FATAL returns `!` by panicking
//!   `Awexit::Fatal` (§8) after `abort()` when `dbg > 1`.
//! * C `DPRINTF`s are not ported (dbg output is out of test scope, plan
//!   §16.7; tran.rs precedent).

use std::os::unix::ffi::OsStrExt;
use std::rc::Rc;

use crate::awfile::AwkFile;
use crate::g::{self, CompileTime};
use crate::types::cmsg::{MsgArg, format_msg};
use crate::types::{
    Awkfloat, BStr, CFLD, Cell, DONTFREE, FLD, Flags, NUM, OCELL, REC, STR, Sval, cell_new,
    cstr_len, isstr,
};

// ---------------------------------------------------------------------------
// lib-local statics (C file-scope / function-static), private thread-locals
// ---------------------------------------------------------------------------

/// Private `awk_global!`-style macro: same lazy per-thread state, private
/// accessor fn (b.rs `bglobal` precedent).
macro_rules! lglobal {
    ($tls:ident, $name:ident : $ty:ty = $init:expr) => {
        ::std::thread_local! {
            static $tls: ::std::cell::RefCell<Option<&'static ::std::cell::RefCell<$ty>>> =
                ::std::cell::RefCell::new(None);
        }
        #[allow(non_snake_case)] // C file-scope names kept verbatim
        fn $name() -> ::std::cell::RefMut<'static, $ty> {
            let cell: &'static ::std::cell::RefCell<$ty> = $tls.with(|slot| {
                *slot.borrow_mut().get_or_insert_with(|| {
                    ::std::boxed::Box::leak(::std::boxed::Box::new(::std::cell::RefCell::new(
                        $init,
                    )))
                })
            });
            cell.borrow_mut()
        }
    };
}

// C `static size_t len_inputFS = 0; static char *inputFS = NULL;`
// (lib.c:47-48) — the saved copy of FS used for field splitting.  None
// plays C's NULL ("not saved yet"); len_inputFS mirrors C's byte count of
// the allocation (len+1) only as a comparison base in savefs.
lglobal!(L_LEN_INPUTFS_TLS, len_inputFS: usize = 0);
lglobal!(L_INPUTFS_TLS, inputFS: Option<BStr> = None);

// C `static bool firsttime = true;` (lib.c:138) — getrec runs initgetrec
// once.
lglobal!(L_FIRSTTIME_TLS, firsttime: bool = true);

// C function-static counters: SYNTAX `static int been_here` (lib.c:589),
// eprint `static int been_here` (lib.c:692), bracecheck `static int
// beenhere` (lib.c:613).  The C names collide; mapped 1:1 with
// disambiguated accessor names.
lglobal!(L_SYNTAX_BEEN_HERE_TLS, syntax_been_here: i32 = 0);
lglobal!(L_EPRINT_BEEN_HERE_TLS, eprint_been_here: i32 = 0);
lglobal!(L_BRACECHECK_BEENHERE_TLS, bracecheck_beenhere: i32 = 0);

// ---------------------------------------------------------------------------
// record / field machinery (lib.c:37-578)
// ---------------------------------------------------------------------------

/// C `recinit(unsigned int n)` (lib.c:63-75): allocate the `record` buffer
/// (n bytes, content ""), build the `$0` cell (`fldtab[0]`, nval "0", sval
/// aliasing the empty record, `REC|STR|DONTFREE`) and field cells $1..$2
/// (nfields defaults to MAXFLD=2, g.rs).
///
/// C FATAL `"out of space for $0 and fields"` (lib.c:69) is unreachable in
/// Rust (allocation aborts).  C is called as `recinit(recsize)` (main.c);
/// to keep the §5 invariant `record.len() == *recsize()` for any argument
/// we also re-pair `*g::recsize() = n` (C `recinit(n != recsize)` would
/// overflow its malloc'd buffer — out of contract there too).
pub fn recinit(n: usize) {
    let n = n.max(1);
    *g::record() = vec![0u8; n]; // C malloc(n); *record = '\0' (rest is 0 here)
    *g::recsize() = n;
    // C: *fldtab[0] = dollar0; fldtab[0]->sval = record; fldtab[0]->nval = tostring("0")
    let f0 = cell_new();
    {
        let mut b = f0.borrow_mut();
        b.ctype = OCELL;
        b.csub = CFLD;
        b.nval = b"0".to_vec();
        b.sval = Sval::Str(BStr::new()); // record is "" at init
        b.tval = Flags(REC | STR | DONTFREE);
    }
    *g::fldtab() = vec![f0];
    let nf = *g::nfields();
    makefields(1, nf);
}

/// C `makefields(int n1, int n2)` (lib.c:77-90): create cells $n1..$n2
/// inclusive from the `dollar1` template: `{OCELL, CFLD, nval=decimal i,
/// sval=EMPTY, 0.0, FLD|STR|DONTFREE}`.  The C malloc failure FATAL
/// `"out of space in makefields %d"` (lib.c:85) is unreachable.
pub fn makefields(n1: i32, n2: i32) {
    for i in n1..=n2 {
        let c = cell_new();
        {
            let mut b = c.borrow_mut();
            b.ctype = OCELL;
            b.csub = CFLD;
            b.nval = i.to_string().into_bytes(); // C: snprintf(temp,"%d",i); nval = tostring(temp)
            b.sval = Sval::Str(BStr::new()); // C EMPTY
            b.tval = Flags(FLD | STR | DONTFREE);
        }
        g::fldtab().push(c);
    }
}

/// C `initgetrec(void)` (lib.c:92-112): scan ARGV[1..ARGC) for the first
/// real data-file name, running the `var=value` command-line assignments
/// seen on the way.  When a file name is found, FILENAME is set (via the
/// cell, tran setsval side effects included — C calls `setsval(...)`) and
/// argno points at it; when none exists the data input becomes stdin.
pub fn initgetrec() {
    let argc_v = g::argc();
    let mut i: i32 = 1;
    while (i as f64) < argc_v {
        // C: p = getargv(i); if (p == NULL || *p == '\0') { argno++; continue; }
        match getargv(i) {
            None => {
                *g::argno() += 1;
            }
            Some(p) if p.is_empty() => {
                *g::argno() += 1;
            }
            Some(p) => {
                if !isclvar(&p) {
                    // C: setsval(lookup("FILENAME", symtab), p) — g::filenamecell
                    // holds exactly that cell (syminit, g.rs).
                    let fcell = g::filenamecell().clone();
                    crate::tran::setsval(&fcell, &p);
                    return;
                }
                // C: setclvar(p) — p aliases the ARGV cell's sval, but C
                // restores the '=' poke (*e = '=', lib.c:317) before
                // returning, so the cell is left byte-for-byte unchanged
                // and later ARGV[i] reads see the full "name=value".
                run_clvar_assignment(&p);
                *g::argno() += 1;
            }
        }
        i += 1;
    }
    *g::infile() = Some(crate::run::stdin_stream()); // C: infile = stdin
    *g::innew() = true;
}

/// C `savefs(void)` (lib.c:123-136): copy the *current* FS value (the
/// getsval of the FS cell — the C call also converts a NUM-only FS cell,
/// after which the raw `*FS` read equals the conversion, so one string
/// serves both reads) into the private `inputFS` snapshot used by fldbld.
/// The C FATAL `"field separator %.10s... is too long"` (lib.c:134) is
/// unreachable in Rust.
pub fn savefs() {
    let fsl = g::fsloc().clone();
    let s = crate::tran::getsval(&fsl); // C: len = strlen(getsval(fsloc))
    if s.len() < *len_inputFS() {
        // C: strcpy(inputFS, *FS) — after the getsval above, *FS aliases s.
        *inputFS() = Some(s);
        return;
    }
    // C: len_inputFS = len + 1; realloc; memcpy(inputFS, *FS, len_inputFS)
    *len_inputFS() = s.len() + 1;
    *inputFS() = Some(s);
}

/// C `getrec(char **pbuf, int *pbufsize, bool isrecord)` (lib.c:140-214) —
/// fetch the next input record into `*pbuf` (whose length must equal
/// `*pbufsize`, the §5 capacity invariant; callers pass the g::record/
/// g::recsize pair for `$0` reads or a fresh buffer for `getline var`).
///
/// Returns 1 when a record was read (NR/FNR incremented; `$0` and its cell
/// re-synced when `isrecord`) and 0 at true EOF.  The C `saveb0` dance
/// (lib.c:158-159, 210) — clear `buf[0]` while trying files so an empty
/// file is distinguishable, restore it on the final EOF return — is
/// mirrored.
pub fn getrec(pbuf: &mut Vec<u8>, pbufsize: &mut usize, isrecord: bool) -> i32 {
    if *firsttime() {
        *firsttime() = false;
        initgetrec();
    }
    // C lib.c:158-159: saveb0 = buf[0]; buf[0] = 0;
    debug_assert!(!pbuf.is_empty(), "getrec buffer must be non-empty");
    let saveb0 = pbuf[0];
    pbuf[0] = 0;
    loop {
        // C lib.c:160: while (argno < *ARGC || infile == stdin)
        let on_stdin = match g::infile().clone() {
            None => false,
            Some(f) => Rc::ptr_eq(&f, &crate::run::stdin_stream()),
        };
        if !((*g::argno() as f64) < g::argc() || on_stdin) {
            break;
        }
        if g::infile().is_none() {
            // C lib.c:162-181: have to open a new file
            let fname = getargv(*g::argno());
            *g::file() = fname.clone(); // C: file = getargv(argno)
            let Some(fname) = fname else {
                *g::argno() += 1; // deleted
                continue;
            };
            if fname.is_empty() {
                *g::argno() += 1; // zapped
                continue;
            }
            if isclvar(&fname) {
                // C: setclvar(file); argno++; continue; — the '=' poke is
                // restored before return, so the ARGV cell keeps the full
                // string (verified: `awk '{ print ARGV[1] }' x=9 file`
                // prints `x=9` on both the BEGIN and per-record reads).
                run_clvar_assignment(&fname);
                *g::argno() += 1;
                continue;
            }
            // C: *FILENAME = file — the raw view write (no setsval side
            // effects); g::file was already kept in sync above.
            g::set_filename(&fname);
            let af = if fname == b"-" {
                Some(crate::run::stdin_stream()) // C: infile = stdin
            } else {
                match AwkFile::open_read(&fname) {
                    Some(af) => Some(af),
                    None => {
                        // C fopen(dir) succeeds and reads EOF; Rust open
                        // refuses → substitute an EOF stream (see module
                        // doc CONTRACT-NOTE).
                        let is_dir = std::fs::metadata(std::ffi::OsStr::from_bytes(&fname))
                            .map(|m| m.is_dir())
                            .unwrap_or(false);
                        if is_dir {
                            AwkFile::open_readwrite_null()
                        } else {
                            None
                        }
                    }
                }
            };
            let Some(af) = af else {
                FATAL(b"can't open file %s", &[MsgArg::S(fname)]);
            };
            *g::infile() = Some(af);
            *g::innew() = true;
            // C: setfval(fnrloc, 0.0)
            let fnrl = g::fnrloc().clone();
            crate::tran::setfval(&fnrl, 0.0);
        }
        // C lib.c:182-184: c = readrec(&buf, &bufsize, infile, innew);
        //                if (innew) innew = false;
        let c;
        {
            let inf = g::infile().clone().expect("infile set above");
            let innew = *g::innew();
            c = readrec(pbuf, pbufsize, &mut inf.borrow_mut(), innew);
            if *g::innew() {
                *g::innew() = false;
            }
        }
        if c != 0 || pbuf[0] != 0 {
            // C lib.c:185-197: normal record
            if isrecord {
                // $0 sync: sval = record bytes up to the first NUL
                // (C: fldtab[0]->sval = buf with strlen semantics),
                // tval = REC|STR|DONTFREE, is_number → NUM.
                let content = pbuf[..cstr_len(pbuf)].to_vec();
                let f0 = fldcell(0);
                let mut result = 0.0;
                let numeric = is_number(&content, &mut result);
                let mut b = f0.borrow_mut();
                b.sval = Sval::Str(content);
                b.tval = Flags(REC | STR | DONTFREE);
                if numeric {
                    b.fval = result;
                    b.tval = Flags(b.tval.0 | NUM);
                }
                // C lib.c:192-194 (commit 92aee59, PR#163): donerec/donefld
                // mark the fresh record unsplit and savefs snapshots the
                // CURRENT FS — after any isclvar command-line FS=x
                // assignment earlier in the ARGV walk — so the lazy split of
                // this record uses the FS in effect when the record was read
                // (POSIX).  Moved here from getrec entry so
                // `awk '{print $1}' FS=: file` splits with ':'.
                *g::donefld() = false;
                *g::donerec() = true;
                savefs();
            }
            // C lib.c:198-199: setfval(nrloc, nrloc->fval+1); same for FNR.
            {
                let nrl = g::nrloc().clone();
                let f = nrl.borrow().fval + 1.0;
                crate::tran::setfval(&nrl, f);
            }
            {
                let fnrl = g::fnrloc().clone();
                let f = fnrl.borrow().fval + 1.0;
                crate::tran::setfval(&fnrl, f);
            }
            return 1;
        }
        // C lib.c:204-208: EOF arrived on this file; set up next
        {
            let inf = g::infile().clone();
            if let Some(f) = inf.filter(|f| !Rc::ptr_eq(f, &crate::run::stdin_stream())) {
                drop(f); // C: fclose(infile) — last Rc closes the stream
            }
            *g::infile() = None;
        }
        *g::argno() += 1;
    }
    // C lib.c:210-213: buf[0] = saveb0; return 0
    pbuf[0] = saveb0;
    0
}

/// C `nextfile(void)` (lib.c:216-222): close the current data-input stream
/// (never stdin) and advance to the next ARGV file.  Used by run.rs for
/// the awk `nextfile` statement.
pub fn nextfile() {
    let inf = g::infile().clone();
    if let Some(f) = inf.filter(|f| !Rc::ptr_eq(f, &crate::run::stdin_stream())) {
        drop(f); // C: fclose(infile)
    }
    *g::infile() = None;
    *g::argno() += 1;
}

/// C `readcsvrec(char **pbuf, int *pbufsize, FILE *inf, bool newflag)`
/// (lib.c:298-333): the `--csv` record reader — a record is everything up
/// to a `\n` OUTSIDE a `"..."` quoted section, so csv records may span
/// lines (embedded newlines).  Comments in C: "csv can have \n's so read a
/// complete record that might be multiple lines".  `newflag` is unused in
/// C too.
///
/// Byte-level mirror of the C quirks:
/// * the only separator is `\n` (C `sep = '\n'`, lib.c:305); the loop
///   stops (without copying the `\n`) at a top-level separator;
/// * a `\r` immediately preceding an *in-quote* `\n` is removed (the
///   `\r\n` of a quoted multi-line field collapses to `\n`);
/// * a record *terminated by* `\n` whose last byte is `\r` has that `\r`
///   removed (the top-level `\r\n` terminator);
/// * a `\r` before EOF stays (lib.c:322 only fires when `c == '\n'`).
///
/// Returns the stopping byte (`\n`, or -1 at EOF — possibly WITH record
/// content, which the caller keeps: the last line of a csv file without a
/// trailing newline is a record).  The buffer is NUL-terminated at the
/// record end, mirroring `*rr = 0` (lib.c:328).
///
/// FIX-NOTE (commit 3c2e168a): the pre-fix C readrec called readcsvrec
/// with its *outer* pbuf/pbufsize, so readcsvrec's grown buffer landed in
/// the caller's variables while readrec's own tail `*pbuf = buf`
/// (lib.c:284) republished readrec's STALE entry pointer — a
/// use-after-free for records longer than the current buffer (the crash
/// 3c2e168 fixes).  The mirror's caller-owned Vec never had that
/// corruption.  Since 3c2e168 the C propagates the grown buffer through
/// readrec's locals exactly like the Vec does here, and readrec's CSV
/// isrec test observes the growth (see readrec's CSV-branch comment for
/// the mirrored EOF-without-newline boundary rule).
pub fn readcsvrec(
    pbuf: &mut Vec<u8>,
    pbufsize: &mut usize,
    inf: &mut AwkFile,
    _newflag: bool,
) -> i32 {
    // C lib.c:300-304: char *rr = *pbuf, *buf = *pbuf; bufsize = *pbufsize;
    // in_quote = false.  rr is a byte index here; buf is the caller's Vec.
    let mut rr: usize = 0;
    let mut in_quote: bool = false;
    // C lib.c:303: recsize as the adjbuf quantum — same entry-value
    // discipline as the other readrec branches (see readrec's doc).
    let quantum = *pbufsize;
    let mut c: i32;
    // C lib.c:307: while ((c = getc(inf)) != EOF)
    loop {
        c = inf.getc();
        if c == -1 {
            break;
        }
        if c == b'\n' as i32 {
            // C lib.c:308-313: a separator ends the record unless we are
            // inside "..." — where \r\n collapses to \n (C: rr[-1] == '\r'
            // → rr--, before the \n is appended).
            if !in_quote {
                break;
            }
            if rr > 0 && pbuf[rr - 1] == b'\r' {
                rr -= 1;
            }
        }
        // C lib.c:315-318: if (rr-buf+1 > bufsize) if (!adjbuf(...,
        // "readcsvrec 1")) FATAL(...) — unreachable (adjbuf with a whatrtn
        // FATALs first); kept for shape like the readrec branches.
        if rr + 1 > *pbufsize
            && !crate::run::adjbuf(
                pbuf,
                pbufsize,
                rr + 1,
                quantum,
                Some(&mut rr),
                Some("readcsvrec 1"),
            )
        {
            FATAL(
                b"input record `%.30s...' too long",
                &[MsgArg::S(pbuf[..cstr_len(pbuf)].to_vec())],
            );
        }
        pbuf[rr] = c as u8;
        rr += 1;
        if c == b'"' as i32 {
            in_quote = !in_quote; // C lib.c:320-321
        }
    }
    // C lib.c:323-324: trailing \r removal for a \r\n-terminated record
    // (only when the loop ended at the separator — at EOF c != '\n' and a
    // final \r stays in the record).
    if c == b'\n' as i32 && rr > 0 && pbuf[rr - 1] == b'\r' {
        rr -= 1;
    }
    // C lib.c:326-328: if (!adjbuf(..., "readcsvrec 4")) FATAL(...);
    // *rr = 0;
    if rr + 1 > *pbufsize
        && !crate::run::adjbuf(
            pbuf,
            pbufsize,
            rr + 1,
            quantum,
            Some(&mut rr),
            Some("readcsvrec 4"),
        )
    {
        FATAL(
            b"input record `%.30s...' too long",
            &[MsgArg::S(pbuf[..cstr_len(pbuf)].to_vec())],
        );
    }
    pbuf[rr] = 0;
    c // C lib.c:332: return c (the stopping byte or EOF)
}

/// C `readrec(char **pbuf, int *pbufsize, FILE *inf, bool newflag)`
/// (lib.c:226-287) — read one record from `inf` into `*pbuf` (length ==
/// `*pbufsize`, grown via `crate::run::adjbuf` as needed; `newflag` says
/// the stream was not yet read by readrec).
///
/// Three paths: `--csv` mode (readcsvrec, first branch), RS of length ≥ 2
/// is a regexp record separator (fnematch, with the C initstat dance for
/// continuation reads; on a found match the buffer is NUL-terminated at
/// `g::patbeg` — C `setptr(patbeg,'\0')`), and everything else uses the
/// plain character loop: RS "" = paragraph mode (`sep` newline, leading
/// blank lines skipped, single blank lines kept in the record), RS one
/// char = that separator, RS "\n" default.
///
/// Returns 1 when a record was read, 0 at EOF-without-data (CSV mode can
/// additionally return 0 at EOF *with* content — an EOF-terminated record
/// whose length did not force a buffer growth; the getrec caller's
/// `c != 0 || buf[0] != '\0'` fallback keeps the content either way — see
/// the CSV-branch comment).  C FATALs
/// `"input record `%.30s...' too long"` on buffer exhaustion are
/// unreachable (adjbuf with a whatrtn FATALs first) but kept for shape.
pub fn readrec(pbuf: &mut Vec<u8>, pbufsize: &mut usize, inf: &mut AwkFile, newflag: bool) -> i32 {
    // C lib.c:229: char *rs = getsval(rsloc)
    let rs = {
        let c = g::rsloc().clone();
        crate::tran::getsval(&c)
    };
    // C passes the global `recsize` as the adjbuf quantum.  At every
    // readrec entry *pbufsize equals that global (the record path aliases
    // it; awkgetline sizes its local buffer from it), so the entry value
    // is captured here — re-reading g::recsize() inside readrec would
    // double-borrow when the caller holds the g::recsize RefMut guard
    // (callers pass &mut *g::recsize() while keeping the guard alive).
    let quantum = *pbufsize;
    let isrec: bool;
    if *g::csv() {
        // C lib.c:233-235 (fix commit 3c2e168a "readcvsrec called with the
        // wrong pointers"): readcsvrec(&buf, &bufsize, ...) — readcsvrec's
        // reallocations now propagate to readrec's LOCAL buf/bufsize, and
        // the tail `*pbuf = buf` (lib.c:284) publishes them.  (Pre-fix the
        // call wrote through the OUTER pbuf/pbufsize while readrec's locals
        // kept the stale entry pointer, and the tail then republished that
        // stale pointer — a use-after-free for records longer than the
        // current buffer, the crash this commit fixes.)
        // The isrec test `(c == EOF && rr == buf) ? false : true`
        // (lib.c:235) compares the ENTRY snapshot rr (`char *rr = *pbuf`,
        // lib.c:229 — readcsvrec keeps its own cursor, rr never advances
        // here) with buf AFTER the call: an EOF-terminated record (final
        // line without a trailing newline) counts only when the buffer was
        // reallocated during the call.  C realloc ⟺ an adjbuf growth ⟺
        // `*pbufsize` increased (adjbuf is its only writer).  Verified vs
        // C@3c2e168 (fresh 8192-byte buffer): unterminated csv records
        // shorter than the entry size return 0 (content still delivered in
        // the buffer, and getrec's `c != 0 || buf[0] != '\0'` test keeps
        // it) — deterministic, no realloc is ever attempted; records of
        // exactly the entry size or longer trigger an adjbuf growth and
        // return 1 (the 3c2e168a >8k crash-fix subject; the exact-entry
        // record grows in the final NUL-room adjbuf "readcsvrec 4").
        // ALLOCATOR CAVEAT: C compares the realloc'd POINTER, so when
        // glibc happens to extend the block in place (rr == buf although
        // adjbuf grew) the C binary returns 0 for an unterminated
        // ≥ entry-size record read through `getline < file` — a malloc
        // lottery that flips with the parse tree's heap shape (~60/40
        // across probe programs, no observable difference through the
        // main-loop/getrec path where buf[0] decides).  The mirror has no
        // movable pointer to compare, so it follows the moved-block
        // semantics (growth ⇒ record) — the deterministic majority and
        // the behavior this commit's fix is FOR — by testing whether
        // readcsvrec grew *pbufsize during this call.
        let entry_size = *pbufsize;
        let c = readcsvrec(pbuf, pbufsize, inf, newflag);
        isrec = !(c == -1 && *pbufsize == entry_size);
    } else if !rs.is_empty() && rs.len() > 1 {
        // C lib.c:231-245: RS is a regular expression
        // C lib.c:239 (commit 89d12d31 "Additional fix in lib.c."):
        // memset(buf, 0, bufsize) before makedfa.  fnematch's EOF scan
        // reads buf[i] past the end of this call's data (the len-0 EOF
        // rune appends nothing and its scan continues while stale bytes
        // look non-NUL), so without the clear the reused buffer's stale
        // window from the previous record extended the scan.  The Vec
        // mirrors the C allocation exactly (len == *pbufsize, §5), so
        // filling it is C's memset(buf, 0, bufsize).
        pbuf.fill(0);
        let pfa = crate::b::makedfa(&rs, true);
        let found = if newflag {
            crate::b::fnematch(&pfa, inf, pbuf, pbufsize, quantum)
        } else {
            // C: tempstat = pfa->initstat; pfa->initstat = 2; fnematch;
            //    pfa->initstat = tempstat;
            let tempstat = pfa.borrow().initstat;
            pfa.borrow_mut().initstat = 2;
            let f = crate::b::fnematch(&pfa, inf, pbuf, pbufsize, quantum);
            pfa.borrow_mut().initstat = tempstat;
            f
        };
        if found {
            // C lib.c:244: setptr(patbeg, '\0') — a NUL *store*; the §5
            // len == *pbufsize invariant must survive (see module doc).
            let pb = *g::patbeg() as usize;
            pbuf[pb] = 0;
        }
        // C lib.c:245: isrec = (found == 0 && *buf == '\0') ? false : true
        isrec = found || pbuf[0] != 0;
    } else {
        // C lib.c:246-253: plain separator loop
        let rs_empty = rs.is_empty();
        let sep: i32 = if rs_empty {
            // C: sep = '\n'; skip leading \n's; push the first non-\n back
            let mut c = inf.getc();
            while c == b'\n' as i32 && c != -1 {
                c = inf.getc();
            }
            if c != -1 {
                inf.ungetc(c);
            }
            b'\n' as i32
        } else {
            rs[0] as i32
        };
        let mut rr: usize = 0;
        let mut c: i32;
        'outer: loop {
            // C lib.c:255-261: for (; (c=getc(inf)) != sep && c != EOF; )
            loop {
                c = inf.getc();
                if c == sep || c == -1 {
                    break;
                }
                // C lib.c:256-259: if (rr+1 > bufsize) if (!adjbuf(...))
                // FATAL(...) — collapsed per clippy; identical semantics.
                if rr + 1 > *pbufsize
                    && !crate::run::adjbuf(
                        pbuf,
                        pbufsize,
                        rr + 1,
                        quantum,
                        Some(&mut rr),
                        Some("readrec 1"),
                    )
                {
                    FATAL(
                        b"input record `%.30s...' too long",
                        &[MsgArg::S(pbuf[..cstr_len(pbuf)].to_vec())],
                    );
                }
                pbuf[rr] = c as u8;
                rr += 1;
            }
            // C lib.c:262-263: if (*rs == sep || c == EOF) break;
            if c == -1 || !rs_empty {
                break 'outer;
            }
            // C lib.c:264-265: if ((c = getc(inf)) == '\n' || c == EOF) break;
            c = inf.getc();
            if c == b'\n' as i32 || c == -1 {
                break 'outer;
            }
            // C lib.c:266-270: adjbuf(2+rr); *rr++ = '\n'; *rr++ = c;
            if rr + 2 > *pbufsize
                && !crate::run::adjbuf(
                    pbuf,
                    pbufsize,
                    rr + 2,
                    quantum,
                    Some(&mut rr),
                    Some("readrec 2"),
                )
            {
                FATAL(
                    b"input record `%.30s...' too long",
                    &[MsgArg::S(pbuf[..cstr_len(pbuf)].to_vec())],
                );
            }
            pbuf[rr] = b'\n';
            pbuf[rr + 1] = c as u8;
            rr += 2;
        }
        // C lib.c:272-275: adjbuf(1+rr); *rr = 0;
        //                 isrec = (c == EOF && rr == buf) ? false : true;
        if rr + 1 > *pbufsize
            && !crate::run::adjbuf(
                pbuf,
                pbufsize,
                rr + 1,
                quantum,
                Some(&mut rr),
                Some("readrec 3"),
            )
        {
            FATAL(
                b"input record `%.30s...' too long",
                &[MsgArg::S(pbuf[..cstr_len(pbuf)].to_vec())],
            );
        }
        pbuf[rr] = 0;
        isrec = !(c == -1 && rr == 0);
    }
    if isrec { 1 } else { 0 }
}

/// C `getargv(int n)` (lib.c:336-351): the string value of ARGV[n], or
/// NULL (None) when the entry does not exist (was deleted).
///
/// Reads through the *live* ARGV cell: C takes `ap = (Array *)ARGVcell->sval`
/// (lib.c:343) and looks the index up in whatever table the cell currently
/// holds.  This matters because awk `delete ARGV` replaces the table inside
/// the cell — freesymtab + a fresh makesymtab (run.c awkdelete:543-548) —
/// and the interpreter then walks the *new* table when opening input files.
/// Following the cell each call is the upstream 1ced796 fix (issue #229);
/// a separately cached table handle would dangle after the delete.
pub fn getargv(n: i32) -> Option<BStr> {
    let tmp = n.to_string().into_bytes(); // C: snprintf(temp, sizeof temp, "%d", n)
    let ap = {
        let argv_cell = g::argvcell().clone();
        match &argv_cell.borrow().sval {
            Sval::Table(t) => t.clone(),
            // C: ap = (Array *)ARGVcell->sval; — pre-arginit ARGVcell is
            // NULL in C (deref would crash); production calls arginit
            // before any input walk, so this is unreachable.
            _ => {
                debug_assert!(false, "getargv before arginit");
                return None;
            }
        }
    };
    // C: lookup == NULL → return NULL; x = setsymtab(temp, "", 0.0, STR,
    // ap) — setsymtab early-returns the existing cell, so a single
    // lookup yields the same cell C's setsymtab call would.
    let x = crate::tran::lookup(&tmp, &ap)?;
    Some(crate::tran::getsval(&x))
}

/// Shared `setclvar` body (C lib.c:298-318 after the `=` split): unescape
/// the value with qstring, `setsymtab(name, value, STR)`, `setsval` and
/// mark the cell NUM when the value is a full number.
fn setclvar_symtab(name: &[u8], value_raw: &[u8]) {
    // C: p = qstring(p, '\0') — qstring mallocs a fresh buffer that C
    // releases at the end of setclvar (`free(p)`, lib.c:316, since
    // Aug-2022 leak-fix commit 13cb1f4; the buffer is safe to free there
    // because both consumers below tostring()-copy it into the cell).
    // The port's `val` is an owned BStr that lives exactly as long as C's
    // p and is released by drop at scope end — the automatic analogue of
    // that free (CONTRACT-NOTE above).  It must stay alive across the
    // setsymtab/setsval calls below, which is why it is not consumed.
    let val = crate::tran::qstring(value_raw, 0);
    // C: q = setsymtab(s, p, 0.0, STR, symtab); setsval(q, p);
    let q = {
        let st = g::symtab().clone();
        crate::tran::setsymtab(Some(name), Some(&val), 0.0, STR, &st)
    };
    crate::tran::setsval(&q, &val);
    // C: if (is_number(q->sval, &result)) { q->fval = result; q->tval |= NUM; }
    let sv = match &q.borrow().sval {
        Sval::Str(s) => s.clone(),
        _ => BStr::new(),
    };
    let mut result = 0.0;
    if is_number(&sv, &mut result) {
        let mut b = q.borrow_mut();
        b.fval = result;
        b.tval = Flags(b.tval.0 | NUM);
    }
}

/// `var=value` argv handling for [`initgetrec`]/[`getrec`]: run the
/// assignment (C `setclvar(p)`, lib.c:298-318).  C's `setclvar(p)`
/// transiently pokes the `=` inside the ARGV cell's own sval (when `p`
/// aliases it) and restores it (`*e = '='`, lib.c:317) before returning,
/// so the cell ends up byte-for-byte unchanged — verified against the
/// reference binary: `awk '{ print ARGV[1] }' x=9 file` prints `x=9`.
/// `full` is the ARGV string (it passed `isclvar`).
fn run_clvar_assignment(full: &[u8]) {
    let eq = full
        .iter()
        .position(|&b| b == b'=')
        .expect("isclvar passed");
    setclvar_symtab(&full[..eq], &full[eq + 1..]);
}

/// C `setclvar(char *s)` (lib.c:298-318): set `var=value` from a
/// command-line `-v` argument.  C splits the caller's buffer in place at
/// the first `=`, remembers the `=` position (`e = p`, lib.c:306) and
/// restores it before returning (`*e = '='`, lib.c:317), so the caller's
/// buffer is left byte-for-byte unchanged; `main.rs` gates on `isclvar`
/// so the `=` always exists.
#[allow(non_snake_case)]
pub fn setclvar(s: &[u8]) {
    let n = cstr_len(s);
    let Some(eq) = s[..n].iter().position(|&b| b == b'=') else {
        // C walks past the NUL (undefined) when no '=' exists; every
        // caller checks isclvar() first, so this is unreachable.
        debug_assert!(false, "setclvar without '='");
        return;
    };
    // C (lib.c:304-317): p = s; while *p != '=': p++; e = p; *p++ = 0;
    // ... assignment on the split parts ... free(p) (commit 13cb1f4) ...
    // *e = '=' — the transient NUL poke is undone, so no truncation is
    // observable to the caller.
    setclvar_symtab(&s[..eq], &s[eq + 1..]);
}

/// Index `fldtab[i]`, cloning the cell out of the global (the RefMut guard
/// must never outlive a call that can grow the table).
fn fldcell(i: i32) -> Cell {
    let t = g::fldtab();
    t[i as usize].clone()
}

/// C `fldbld(void)` (lib.c:376-509, csv-merge tree): lazily split the
/// current `$0` into fields $1.. using the saved `inputFS` snapshot, then
/// resync NF, clean the stale tail fields, mark numeric fields and set
/// `donerec`.  Field content is copied per cell (arena eliminated, plan
/// §5).
///
/// Branch order mirrors C lib.c:402-496 exactly: (1) regexp FS
/// (len > 1, gated `!CSV` — commit a964213, Wilbert van der Poel's -F/--csv
/// consistency fix: under --csv the regexp branch must not steal the record
/// from CSV splitting); (2) `!CSV` whitespace; (3) CSV comma/quote
/// splitting (reached under --csv whatever FS holds); (4) `FS == ""` →
/// one utf-8 *sequence* per field (u8_nextlen, csv-merge change: replaces
/// the locale mblen loop); (5) single-char FS.
pub fn fldbld() {
    if *g::donefld() {
        return;
    }
    // C lib.c:385-386: if (!isstr(fldtab[0])) getsval(fldtab[0]);
    let f0 = fldcell(0);
    if !isstr(&f0) {
        crate::tran::getsval(&f0);
    }
    let rec0 = match &f0.borrow().sval {
        Sval::Str(s) => s.clone(),
        _ => BStr::new(),
    };
    let r = &rec0[..cstr_len(&rec0)];
    // C lib.c:399-400: if (inputFS == NULL) savefs();
    if inputFS().is_none() {
        savefs();
    }
    let fs: BStr = match inputFS().as_ref() {
        Some(s) => s.clone(),
        None => BStr::new(),
    };
    let mut i: i32 = 0; // number of fields accumulated
    if !*g::csv() && fs.len() > 1 {
        // C lib.c:402 (commit a964213: the branch is now gated on
        // `!CSV`): it's a regular expression.  Under --csv a multi-char FS
        // no longer wins over CSV splitting — the record falls through to
        // the CSV branch below.
        i = refldbld(r, &fs);
    } else {
        let sep: u8 = fs.first().copied().unwrap_or(0);
        if !*g::csv() && sep == b' ' {
            // C lib.c:403-421: default whitespace splitting (skipped under
            // --csv: the branch is gated on `!CSV`).  Leading
            // space/tab/newline trimmed, fields run to the next one.
            let mut pos = 0usize;
            loop {
                while pos < r.len() && (r[pos] == b' ' || r[pos] == b'\t' || r[pos] == b'\n') {
                    pos += 1;
                }
                if pos == r.len() {
                    break;
                }
                i += 1;
                if i > *g::nfields() {
                    growfldtab(i);
                }
                let cell = fldcell(i);
                let start = pos;
                while pos < r.len() && r[pos] != b' ' && r[pos] != b'\t' && r[pos] != b'\n' {
                    pos += 1;
                }
                let mut b = cell.borrow_mut();
                b.sval = Sval::Str(r[start..pos].to_vec());
                b.tval = Flags(FLD | STR | DONTFREE);
            }
        } else if *g::csv() {
            // C lib.c:422-455: CSV field splitting — ',' separator, '"'
            // quoting with "" as the escaped quote; "no error handling".
            // Gated on the record being non-empty (`if (*r != 0)`,
            // lib.c:423): $0 = "" keeps i == 0 → NF 0 (probe-verified).
            let mut pos = 0usize;
            if !r.is_empty() {
                loop {
                    i += 1; // C lib.c:425
                    if i > *g::nfields() {
                        growfldtab(i);
                    }
                    let cell = fldcell(i);
                    // C lib.c:430-431: fldtab[i]->sval = fr (arena slot);
                    // tval = FLD|STR|DONTFREE — each Rust cell owns an
                    // independent copy accumulated below (DONTFREE mirrors
                    // the C arena allocation).
                    let mut field: Vec<u8> = Vec::new();
                    // C lib.c:432: if (*r == '"') — the test reads the
                    // byte at the cursor, which may be the NUL that ends
                    // the record (after a trailing comma the loop runs
                    // once more and produces an empty field); the
                    // NUL-free view reads "not a quote" at pos == len.
                    if pos < r.len() && r[pos] == b'"' {
                        // C lib.c:432-444: a quoted field: copy to the
                        // closing quote; "" inside is an escaped quote.
                        pos += 1; // C: r++ past the opening quote
                        loop {
                            if pos == r.len() {
                                break; // C: for (r++; *r != '\0'; )
                            }
                            if r[pos] == b'"'
                                && pos + 1 < r.len()
                                && r[pos + 1] == b'"'
                            {
                                // C: doubled quote → one literal quote
                                pos += 2;
                                field.push(b'"');
                            } else if r[pos] == b'"'
                                && (pos + 1 == r.len() || r[pos + 1] == b',')
                            {
                                // C: closing quote before ',' or end
                                pos += 1;
                                break;
                            } else {
                                field.push(r[pos]);
                                pos += 1;
                            }
                        }
                    } else {
                        // C lib.c:445-448: unquoted field to the next ','
                        while pos < r.len() && r[pos] != b',' {
                            field.push(r[pos]);
                            pos += 1;
                        }
                    }
                    let mut b = cell.borrow_mut();
                    b.sval = Sval::Str(field);
                    b.tval = Flags(FLD | STR | DONTFREE);
                    drop(b);
                    // C lib.c:450-451: if (*r++ == 0) break; — the byte at
                    // pos is the ',' that ends the field (consume it, keep
                    // splitting — a trailing comma yields one more empty
                    // field, probe-verified: "a," → $1 = "a", $2 = "") or
                    // the record-ending NUL (done).  In the NUL-free view
                    // the NUL is exactly at pos == r.len().
                    if pos == r.len() {
                        break;
                    }
                    pos += 1;
                }
            }
            // C lib.c:455: *fr = 0 — arena tail NUL, no Rust equivalent.
        } else if sep == 0 {
            // C lib.c:456-471: FS == "" → one utf-8 *sequence* per field.
            // (csv-merge: u8_nextlen replaces the old locale mblen scan —
            // invalid high-bit bytes still split one byte at a time.)
            // Cell strings are tostring'd (no DONTFREE).
            let mut pos = 0usize;
            while pos < r.len() {
                i += 1;
                if i > *g::nfields() {
                    growfldtab(i);
                }
                let cell = fldcell(i);
                let nb = crate::run::u8_nextlen(&r[pos..]); // C lib.c:464
                let mut b = cell.borrow_mut();
                b.sval = Sval::Str(r[pos..pos + nb].to_vec());
                b.tval = Flags(FLD | STR); // C: tostring'd → freeable
                drop(b);
                pos += nb;
            }
        } else if !r.is_empty() {
            // C lib.c:472-494: single-char FS (non-space, non-empty).
            // "subtlecase: if length(FS) == 1 && length(RS > 0), \n is NOT
            // a field separator (cf awk book 61,84)" — with RS == "" a
            // newline terminates fields too (rtest = '\n'), otherwise
            // rtest is '\0' (never fires on the NUL-free view).
            let rtest: u8 = if cstr_len(&g::rs()) > 0 { 0 } else { b'\n' };
            let mut pos = 0usize;
            loop {
                i += 1;
                if i > *g::nfields() {
                    growfldtab(i);
                }
                let cell = fldcell(i);
                let start = pos;
                while pos < r.len() && r[pos] != sep && r[pos] != rtest {
                    pos += 1;
                }
                let mut b = cell.borrow_mut();
                b.sval = Sval::Str(r[start..pos].to_vec());
                b.tval = Flags(FLD | STR | DONTFREE);
                drop(b);
                if pos == r.len() {
                    break; // C: if (*r++ == 0) break;
                }
                pos += 1; // consume the separator
            }
        }
    }
    // C lib.c:496-497 (unreachable: growfldtab keeps nfields >= i)
    if i > *g::nfields() {
        FATAL(
            b"record `%.30s...' has too many fields; can't happen",
            &[MsgArg::S(rec0)],
        );
    }
    // C lib.c:498-500
    cleanfld(i + 1, *g::lastfld());
    *g::lastfld() = i;
    *g::donefld() = true;
    // C lib.c:501-509: mark numeric fields
    for j in 1..=i {
        let cell = fldcell(j);
        let sv = match &cell.borrow().sval {
            Sval::Str(s) => s.clone(),
            _ => BStr::new(),
        };
        let mut result = 0.0;
        if is_number(&sv, &mut result) {
            let mut b = cell.borrow_mut();
            b.fval = result;
            b.tval = Flags(b.tval.0 | NUM);
        }
    }
    // C lib.c:510-511: setfval(nfloc, lastfld); donerec = true; /* restore */
    let nfl = g::nfloc().clone();
    crate::tran::setfval(&nfl, i as Awkfloat);
    *g::donerec() = true;
}

/// C `cleanfld(int n1, int n2)` (lib.c:430-442): reset cells n1..=n2
/// (inclusive; the C loop is empty when n1 > n2) to the empty string with
/// `FLD|STR|DONTFREE`; nval (the field number) stays intact.
pub fn cleanfld(n1: i32, n2: i32) {
    if n1 > n2 {
        return;
    }
    for i in n1..=n2 {
        let cell = fldcell(i);
        let mut b = cell.borrow_mut();
        b.sval = Sval::Str(BStr::new()); // C: p->sval = EMPTY
        b.tval = Flags(FLD | STR | DONTFREE);
    }
}

/// C `newfld(int n)` (lib.c:444-451): extend the fields through $n after
/// the current lastfld, cleaning the new cells, and set NF to n.
pub fn newfld(n: i32) {
    if n > *g::nfields() {
        growfldtab(n);
    }
    cleanfld(*g::lastfld() + 1, n);
    *g::lastfld() = n;
    let nfl = g::nfloc().clone();
    crate::tran::setfval(&nfl, n as Awkfloat);
}

/// C `setlastfld(int n)` (lib.c:453-466): the NF-assignment side effect —
/// grow the field table to n, then clean the cells outside the new range
/// (either the tail beyond n or the fields between n+1 and lastfld when
/// shrinking).  NF's fval itself is written by the caller (tran setfval).
pub fn setlastfld(n: i32) {
    if n < 0 {
        FATAL(b"cannot set NF to a negative value", &[]);
    }
    if n > *g::nfields() {
        growfldtab(n);
    }
    if *g::lastfld() < n {
        cleanfld(*g::lastfld() + 1, n);
    } else {
        cleanfld(n + 1, *g::lastfld());
    }
    *g::lastfld() = n;
}

/// C `fieldadr(int n)` (lib.c:468-475): the cell for $n; negative n is a
/// FATAL, n beyond nfields grows the table (but does not raise NF).
pub fn fieldadr(n: i32) -> Cell {
    if n < 0 {
        FATAL(
            b"trying to access out of range field %d",
            &[MsgArg::D(n as i64)],
        );
    }
    if n > *g::nfields() {
        growfldtab(n); // but does not increase NF
    }
    fldcell(n)
}

/// C `growfldtab(int n)` (lib.c:477-493): double the allocated field count
/// (or extend to n), creating the new cells.  The C realloc-failure FATAL
/// `"out of space creating %d fields"` is unreachable in Rust.
pub fn growfldtab(n: i32) {
    // C: int nf = 2 * nfields — C int overflow here is UB; wrapping
    // reproduces the compiled behavior for absurd field counts.
    let mut nf = 2i32.wrapping_mul(*g::nfields());
    if n > nf {
        nf = n;
    }
    makefields(*g::nfields() + 1, nf);
    *g::nfields() = nf;
}

/// C `refldbld(const char *rec, const char *fs)` (lib.c:495-540): split
/// `rec` on the *regular expression* `fs`, storing each field into its
/// cell (the arena is eliminated; per-field owned copies).  Field i is the
/// text before the i-th match; when no further match exists the rest
/// becomes the last field.  Returns the number of fields (C's `i`).
///
/// Match offsets follow the b.rs contract: `g::patbeg`/`g::patlen` are
/// offsets into the `rec` slice of the last `nematch` call; C's temporary
/// NUL poke (`strncpy(fr, rec, patbeg-rec)`) is slicing per plan §6.3.
/// The C FATAL `"out of space for fields in refldbld %d"` (lib.c:507) is
/// unreachable.
pub fn refldbld(rec: &[u8], fs: &[u8]) -> i32 {
    let rec = &rec[..cstr_len(rec)];
    if rec.is_empty() {
        return 0; // C lib.c:512-513: if (*rec == '\0') return 0;
    }
    let pfa = crate::b::makedfa(fs, true);
    let tempstat = pfa.borrow().initstat;
    let mut rest = rec;
    let mut i: i32 = 1;
    loop {
        if i > *g::nfields() {
            growfldtab(i);
        }
        let cell = fldcell(i);
        // C lib.c:522-523: tval = FLD|STR|DONTFREE; sval = fr (owned copy)
        if crate::b::nematch(&pfa, rest) != 0 {
            // C lib.c:526-531: initstat = 2 (horrible coupling to b.c);
            // field = rest[..patbeg]; continue after the match.
            pfa.borrow_mut().initstat = 2;
            let pb = *g::patbeg() as usize;
            let pl = *g::patlen() as usize;
            let field = rest[..pb].to_vec();
            let mut b = cell.borrow_mut();
            b.sval = Sval::Str(field);
            b.tval = Flags(FLD | STR | DONTFREE);
            drop(b);
            rest = &rest[pb + pl..];
        } else {
            // C lib.c:532-537: no match: the rest is the last field
            let field = rest.to_vec();
            let mut b = cell.borrow_mut();
            b.sval = Sval::Str(field);
            b.tval = Flags(FLD | STR | DONTFREE);
            drop(b);
            pfa.borrow_mut().initstat = tempstat;
            break;
        }
        i += 1;
    }
    i
}

/// C `recbld(void)` (lib.c:542-577): rebuild `$0` (the record buffer) from
/// $1..$NF joined with the OFS string, then re-sync the $0 cell (sval =
/// record bytes up to the first NUL, tval = REC|STR|DONTFREE — C also
/// clears NUM here) and set `donerec`.  The C FATALs `"created $0
/// `%.30s...' too long"` (recbld 1/2) and `"built giant record
/// `%.30s...'"` (recbld 3) are unreachable (adjbuf with whatrtn FATALs
/// first); kept for shape.
pub fn recbld() {
    if *g::donerec() {
        return;
    }
    // C lib.c:546: char *sep = getsval(ofsloc)
    let sep = {
        let c = g::ofsloc().clone();
        crate::tran::getsval(&c)
    };
    let quantum = *g::recsize();
    // The record buffer + its capacity live in g; hold both RefMuts across
    // the assembly (nothing reachable from getsval below touches them).
    let mut rec_g = g::record();
    let mut sz_g = g::recsize();
    let mut r: usize = 0; // C: char *r = record — content cursor
    let mut i: i32 = 1;
    // C lib.c:551: for (i = 1; i <= *NF; i++) — NF's raw fval, re-read per
    // iteration (a lazy fldbld inside getsval can rewrite it).
    while (i as f64) <= g::nf() {
        let p = {
            let t = g::fldtab();
            crate::tran::getsval(&t[i as usize].clone())
        };
        // C lib.c:553-556: adjbuf(1+strlen(p)+r-record, "recbld 1"); copy p
        let plen = cstr_len(&p);
        if r + plen + 1 > *sz_g
            && !crate::run::adjbuf(
                &mut rec_g,
                &mut sz_g,
                r + plen + 1,
                quantum,
                Some(&mut r),
                Some("recbld 1"),
            )
        {
            FATAL(
                b"created $0 `%.30s...' too long",
                &[MsgArg::S(rec_g[..cstr_len(&rec_g)].to_vec())],
            );
        }
        rec_g[r..r + plen].copy_from_slice(&p[..plen]);
        r += plen;
        if (i as f64) < g::nf() {
            // C lib.c:557-562: adjbuf(2+strlen(sep)+..., "recbld 2"); copy sep
            let slen = cstr_len(&sep);
            if r + slen + 2 > *sz_g
                && !crate::run::adjbuf(
                    &mut rec_g,
                    &mut sz_g,
                    r + slen + 2,
                    quantum,
                    Some(&mut r),
                    Some("recbld 2"),
                )
            {
                FATAL(
                    b"created $0 `%.30s...' too long",
                    &[MsgArg::S(rec_g[..cstr_len(&rec_g)].to_vec())],
                );
            }
            rec_g[r..r + slen].copy_from_slice(&sep[..slen]);
            r += slen;
        }
        i += 1;
    }
    // C lib.c:564-566: adjbuf(2+r-record, "recbld 3"); *r = '\0';
    if r + 2 > *sz_g
        && !crate::run::adjbuf(
            &mut rec_g,
            &mut sz_g,
            r + 2,
            quantum,
            Some(&mut r),
            Some("recbld 3"),
        )
    {
        FATAL(
            b"built giant record `%.30s...'",
            &[MsgArg::S(rec_g[..cstr_len(&rec_g)].to_vec())],
        );
    }
    rec_g[r] = 0;
    // C lib.c:569-572: $0 cell re-sync (see module doc; NUM is cleared by
    // the tval replacement exactly like C).
    let content = rec_g[..cstr_len(&rec_g)].to_vec();
    drop(rec_g);
    drop(sz_g);
    let f0 = fldcell(0);
    let mut b = f0.borrow_mut();
    b.tval = Flags(REC | STR | DONTFREE);
    b.sval = Sval::Str(content);
    drop(b);
    *g::donerec() = true;
}

// ---------------------------------------------------------------------------
// error machinery (lib.c:579-736)
// ---------------------------------------------------------------------------

/// stderr byte sink — C `fprintf(stderr, ...)`/`putc` (stderr is
/// unbuffered in both C and Rust).
fn err_put(b: &[u8]) {
    use std::io::Write;
    let mut err = std::io::stderr();
    let _ = err.write_all(b);
}

/// C `yyerror(const char *s)` (lib.c:581-584): the bison error hook —
/// `SYNTAX("%s", s)`.
#[allow(non_snake_case)]
pub fn yyerror(s: &[u8]) {
    SYNTAX(b"%s", &[MsgArg::S(s.to_vec())]);
}

/// C `SYNTAX(const char *fmt, ...)` (lib.c:586-606): print a compile-time
/// error to stderr: `{cmdname}: {msg} at source line {lineno}` plus
/// `" in function {curfname}"` when a function is being defined and
/// `" source file {cursource}"` while compiling from a `-f` file; set
/// `errorflag = 2` and print the source context (eprint).  The static
/// `been_here` counter suppresses everything after the third call.
#[allow(non_snake_case)]
pub fn SYNTAX(fmt: &[u8], args: &[MsgArg]) {
    let b = *syntax_been_here();
    *syntax_been_here() = b + 1;
    if b > 2 {
        return;
    }
    let mut out: Vec<u8> = Vec::with_capacity(96);
    // C lib.c:594-603
    out.extend_from_slice(&g::cmdname().clone());
    out.extend_from_slice(b": ");
    out.extend_from_slice(&format_msg(fmt, args));
    out.extend_from_slice(b" at source line ");
    out.extend_from_slice((*g::lineno()).to_string().as_bytes());
    if let Some(f) = g::curfname().as_ref() {
        out.extend_from_slice(b" in function ");
        out.extend_from_slice(f);
    }
    if *g::compile_time() == CompileTime::Compiling
        && let Some(s) = crate::main::cursource()
    {
        out.extend_from_slice(b" source file ");
        out.extend_from_slice(&s);
    }
    out.push(b'\n');
    err_put(&out);
    // C lib.c:604-605
    *g::errorflag() = 2;
    eprint();
}

/// C `bracecheck(void)` (lib.c:610-622): after a compile error, drain the
/// rest of the program through `input()` (updating the brace/paren
/// counters via [`bclass`]) and report the imbalances to stderr.
pub fn bracecheck() {
    let b = *bracecheck_beenhere();
    *bracecheck_beenhere() = b + 1;
    if b != 0 {
        return; // C: if (beenhere++) return;
    }
    // C lib.c:617-618: while ((c = input()) != EOF && c != '\0') bclass(c);
    // (lex::input maps EOF to 0 per lex.c, so the EOF test is subsumed.)
    loop {
        let c = crate::lex::input();
        if c == -1 || c == 0 {
            break;
        }
        bclass(c);
    }
    bcheck2(*g::bracecnt(), b'{', b'}');
    bcheck2(*g::brackcnt(), b'[', b']');
    bcheck2(*g::parencnt(), b'(', b')');
}

/// C `bcheck2(int n, int c1, int c2)` (lib.c:624-634) — report `n`
/// unbalanced `c1`/`c2` delimiters.  c1 is unused in C too.
pub fn bcheck2(n: i32, _c1: u8, c2: u8) {
    if n == 1 {
        err_put(&format_msg(b"\tmissing %c\n", &[MsgArg::C(c2)]));
    } else if n > 1 {
        err_put(&format_msg(
            b"\t%d missing %c's\n",
            &[MsgArg::D(n as i64), MsgArg::C(c2)],
        ));
    } else if n == -1 {
        err_put(&format_msg(b"\textra %c\n", &[MsgArg::C(c2)]));
    } else if n < -1 {
        err_put(&format_msg(
            b"\t%d extra %c's\n",
            &[MsgArg::D((-n) as i64), MsgArg::C(c2)],
        ));
    }
}

/// C `FATAL(const char *fmt, ...)` (lib.c:636-650): flush awk's buffered
/// stdout, print `{cmdname}: {msg}` + the [`error`] context to stderr,
/// `abort()` when `dbg > 1`, else exit(2) — the Rust port panics with
/// `Awexit::Fatal` (§8; caught at the awk_main boundary).
#[allow(non_snake_case)]
pub fn FATAL(fmt: &[u8], args: &[MsgArg]) -> ! {
    // C lib.c:641: fflush(stdout) — run.rs flushes the stdout AwkFile slot
    // (a no-op before stdinit; see module doc).
    crate::run::fflush_stdout_global();
    let mut out: Vec<u8> = Vec::with_capacity(96);
    out.extend_from_slice(&g::cmdname().clone());
    out.extend_from_slice(b": ");
    out.extend_from_slice(&format_msg(fmt, args));
    err_put(&out);
    error();
    if *g::dbg() > 1 {
        // C lib.c:648: core dump if serious debugging on
        std::process::abort();
    }
    crate::types::aw_fatal_panic()
}

/// C `WARNING(const char *fmt, ...)` (lib.c:652-663): like FATAL but does
/// not exit.
#[allow(non_snake_case)]
pub fn WARNING(fmt: &[u8], args: &[MsgArg]) {
    crate::run::fflush_stdout_global(); // C lib.c:657
    let mut out: Vec<u8> = Vec::with_capacity(96);
    out.extend_from_slice(&g::cmdname().clone());
    out.extend_from_slice(b": ");
    out.extend_from_slice(&format_msg(fmt, args));
    err_put(&out);
    error();
}

/// C `error(void)` (lib.c:665-686): the context block printed after every
/// FATAL/WARNING message.  Always prints a leading newline; while
/// `compile_time != ERROR_PRINTING` also prints the input-record number
/// (only when NR > 0 — the number printed is FNR, as in C), the file name
/// (when FILENAME != "-"), the source line (of `curnode`, else the global
/// lineno) and — while compiling from a `-f` file — the source file name,
/// then the source context via [`eprint`].
pub fn error() {
    err_put(b"\n");
    if *g::compile_time() != CompileTime::ErrorPrinting {
        // C lib.c:671-676: if (NR && *NR > 0) { ... (int)(*FNR) ... }
        if g::nr() > 0.0 {
            let mut out: Vec<u8> = Vec::with_capacity(48);
            out.extend_from_slice(b" input record number ");
            out.extend_from_slice((g::fnr() as i32).to_string().as_bytes());
            let fname = g::filename_str();
            if !crate::types::cstr_eq(&fname, b"-") {
                out.extend_from_slice(b", file ");
                out.extend_from_slice(&fname[..cstr_len(&fname)]);
            }
            out.push(b'\n');
            err_put(&out);
        }
        // C lib.c:677-680: if (curnode) lineno = curnode->lineno;
        //                  else if (lineno) ...
        let src_line: Option<i32> = match g::curnode().as_ref() {
            Some(n) => Some(n.lineno),
            None => {
                let l = *g::lineno();
                if l != 0 { Some(l) } else { None }
            }
        };
        if let Some(l) = src_line {
            let mut out = b" source line number ".to_vec();
            out.extend_from_slice(l.to_string().as_bytes());
            err_put(&out);
        }
        // C lib.c:681-682
        if *g::compile_time() == CompileTime::Compiling
            && let Some(s) = crate::main::cursource()
        {
            let mut out = b" source file ".to_vec();
            out.extend_from_slice(&s);
            err_put(&out);
        }
        err_put(b"\n");
        eprint();
    }
}

/// C `eprint(void)` (lib.c:688-724): print `" context is\n\t"` plus the
/// source around the error from the lexer's 300-byte ebuf ring, marking
/// the error point `>>> ... <<<`, then (when the ring cursor slot holds a
/// byte) drain the rest of the current source line through `lex::input()`
/// (counting braces via bclass), a newline, and reset the ring.
///
/// Ring access goes through `g::ebuf_snapshot` (a clone — the drain below
/// mutates the live ring through lex::input, so no borrow may be held
/// across it, per g.rs).  Only active while `compile_time == Compiling`
/// and once per error (function-static been_here, C lib.c:695).
pub fn eprint() {
    if *g::compile_time() != CompileTime::Compiling {
        return;
    }
    let b = *eprint_been_here();
    *eprint_been_here() = b + 1;
    if b > 0 {
        return;
    }
    let (buf, ep) = g::ebuf_snapshot();
    if ep == 0 {
        return; // C: ebuf == ep
    }
    let (mut out, drain) = eprint_context_bytes(&buf, ep);
    // C lib.c:717-721: if (*ep) while ((c = input()) != '\n' && c != '\0'
    //   && c != EOF) { putc(c, stderr); bclass(c); }
    if drain {
        loop {
            let c = crate::lex::input();
            if c == b'\n' as i32 || c == 0 || c == -1 {
                break;
            }
            out.push(c as u8);
            bclass(c);
        }
    }
    out.push(b'\n'); // C lib.c:722: putc('\n', stderr)
    err_put(&out);
    g::ebuf_reset(); // C lib.c:723: ep = ebuf
}

/// Pure half of [`eprint`] (C lib.c:699-721 without the `input()` drain):
/// given the ring snapshot `(buf, ep)` produce the exact context bytes
/// (`" context is\n\t"` + the pre-error line part + `" >>> "` + the error
/// part + `" <<< "`) and whether the `*ep` drain must run.  Factored out
/// so the pointer dance can be pinned byte-for-byte against the reference
/// binary.
fn eprint_context_bytes(buf: &[u8], ep: usize) -> (Vec<u8>, bool) {
    // bounded ring read: C reads one-past-end as static garbage; our model
    // (g.rs) returns 0 there.
    let bat = |i: usize| -> u8 { if i < buf.len() { buf[i] } else { 0 } };
    // C lib.c:699-705: p walks back from ep-1 over the current line
    let mut p = ep - 1;
    if p > 0 && bat(p) == b'\n' {
        p -= 1;
    }
    while p > 0 && bat(p) != b'\n' && bat(p) != 0 {
        p -= 1;
    }
    while bat(p) == b'\n' {
        p += 1;
    }
    // C lib.c:706-708: q = last space/tab/newline at or before ep-1
    let mut q: isize = ep as isize - 1;
    while q >= p as isize {
        let c = bat(q as usize);
        if c == b' ' || c == b'\t' || c == b'\n' {
            break;
        }
        q -= 1;
    }
    let mut out: Vec<u8> = Vec::with_capacity(ep + 16);
    out.extend_from_slice(b" context is\n\t");
    // C lib.c:709-711: for (; p < q; p++) if (*p) putc(*p, stderr);
    let mut pi = p;
    while (pi as isize) < q {
        let c = bat(pi);
        if c != 0 {
            out.push(c);
        }
        pi += 1;
    }
    out.extend_from_slice(b" >>> ");
    // C lib.c:712-715: for (; p < ep; p++) if (*p) putc(*p, stderr);
    while pi < ep {
        let c = bat(pi);
        if c != 0 {
            out.push(c);
        }
        pi += 1;
    }
    out.extend_from_slice(b" <<< ");
    (out, bat(ep) != 0)
}

/// C `bclass(int c)` (lib.c:726-736): update the brace/bracket/paren
/// balance counters (lex.c's compile-time bookkeeping).
pub fn bclass(c: i32) {
    match c as u8 {
        b'{' => *g::bracecnt() += 1,
        b'}' => *g::bracecnt() -= 1,
        b'[' => *g::brackcnt() += 1,
        b']' => *g::brackcnt() -= 1,
        b'(' => *g::parencnt() += 1,
        b')' => *g::parencnt() -= 1,
        _ => {}
    }
}

/// C `errcheck(double x, const char *s)` (lib.c:738-751): the caller has
/// just run a libm call with errno cleared; glibc sets errno EDOM (domain)
/// or ERANGE (result out of range).  This reads and clears errno (via
/// `crate::types::cenv`) and warns with C's exact texts, returning 1.0 on
/// either condition; otherwise returns x unchanged.  The NaN/±inf value
/// checks remain as a belt-and-braces fallback for paths that bypass the
/// cenv libm wrappers (they can only fire when errno was already handled).
pub fn errcheck(x: Awkfloat, s: &[u8]) -> Awkfloat {
    use crate::types::cenv;
    const EDOM: i32 = 33;
    const ERANGE: i32 = 34;
    match cenv::errno_take() {
        EDOM => {
            WARNING(b"%s argument out of domain", &[MsgArg::S(s.to_vec())]);
            1.0
        }
        ERANGE => {
            WARNING(b"%s result out of range", &[MsgArg::S(s.to_vec())]);
            1.0
        }
        _ => {
            if x.is_nan() {
                WARNING(b"%s argument out of domain", &[MsgArg::S(s.to_vec())]);
                1.0
            } else if x.is_infinite() {
                WARNING(b"%s result out of range", &[MsgArg::S(s.to_vec())]);
                1.0
            } else {
                x
            }
        }
    }
}

/// C `isclvar(const char *s)` (lib.c:753-763): is `s` of the form
/// `var=something`?  The name must start with a letter or `_` and contain
/// only letters/digits/`_` before the `=` (checked with locale ctype).
pub fn isclvar(s: &[u8]) -> bool {
    use crate::types::cenv;
    let s = &s[..cstr_len(s)];
    let Some(&c0) = s.first() else {
        return false; // C: !isalpha('\0') && '\0' != '_' → 0
    };
    if !cenv::isalpha(c0) && c0 != b'_' {
        return false;
    }
    // C: for (; *s; s++) if (!(isalnum(*s) || *s == '_')) break;
    // return *s == '=' && s > os — the first char is alpha/_ so the scan
    // always advances past position 0 before a '=' can be reached; the
    // `s > os` test is implied.
    let mut i = 0usize;
    while i < s.len() && (cenv::isalnum(s[i]) || s[i] == b'_') {
        i += 1;
    }
    i < s.len() && s[i] == b'='
}

// ---------------------------------------------------------------------------
// number validation (lib.c:765-840)
// ---------------------------------------------------------------------------

/// C `is_number(s, val)` (awk.h/proto.h): `is_valid_number(s, false, NULL,
/// val)` — the string must be a complete number (trailing junk not
/// allowed) for the NUM bit.
pub fn is_number(s: &[u8], val: &mut f64) -> bool {
    let mut no_trailing = false;
    is_valid_number(s, false, &mut no_trailing, val)
}

/// C `is_valid_number(const char *s, bool trailing_stuff_ok, bool
/// *no_trailing, double *result)` (lib.c:783-840) — the awk number test
/// with a glibc-`strtod`-equivalent scanner (plan §12.2).  Reproduces the
/// C behavior verified against the reference binary:
///
/// * leading whitespace is skipped; `0x`/`0X` after an *unsigned* start is
///   rejected only when an actual hex digit follows (`isxdigit(s[2])`,
///   lib.c:892 — fix cd89968); hex without a following digit (`0x`, `0xz`)
///   falls through to strtod, which converts the decimal `0` prefix and
///   stops at the `x`, while a dot-led spelling (`0x.8`) also passes the
///   guard (`.` is no hex digit) and parses as a C99 hex float.
///   **Signed** hex floats never hit the guard (it only
///   tests `s[0] == '0'`) and always reach strtod (glibc C99 hex support;
///   `-0x1p3` → -8),
/// * only the spelled `+nan/-nan/+inf/-inf` (case-insensitive, followed by
///   whitespace or end) are accepted letter forms; `nan`, `inf`,
///   `infinity`, `nan(foo)` are not numbers (lib.c:802-813),
/// * ERANGE (glibc strtod errno) invalidates: decimal overflow → inf and
///   underflow → 0/subnormal both fail; a zero significand never underflows
///   (`0e-9999` is a valid 0); hex results ERANGE only when inexact in the
///   subnormal range or overflowing (glibc hex parse behavior),
/// * the result is written whenever strtod converted (even when trailing
///   junk makes the return value false), and `no_trailing` says whether
///   only whitespace followed the number.
pub fn is_valid_number(
    s: &[u8],
    trailing_stuff_ok: bool,
    no_trailing: &mut bool,
    result: &mut f64,
) -> bool {
    use crate::types::cenv;
    *no_trailing = false;
    let s0 = &s[..cstr_len(s)];
    let mut k = 0usize;
    while k < s0.len() && cenv::isspace(s0[k]) {
        k += 1;
    }
    let t = &s0[k..];
    // byte at offset i of t; the implicit NUL past the end (C reads s[4]
    // for the spelled-nan/inf check).
    let at = |i: usize| -> u8 { if i < t.len() { t[i] } else { 0 } };
    // C lib.c:892: no hex floating point, sorry — an unsigned `0x`/`0X`
    // start is rejected only when an actual hex digit follows (isxdigit
    // of s[2]); `0x`/`0xz`/`0xq` fall through to strtod, which converts
    // the leading `0` and stops at the `x`.  The guard never fires on a
    // sign, so signed hex floats reach strtod and parse; reproduced.
    if at(0) == b'0' && cenv::tolower(at(1)) == b'x' && cenv::isxdigit(at(2)) {
        return false;
    }
    // C lib.c:802-813: allow +nan/-nan/+inf/-inf (exactly spelled, ws/end
    // after); anything else must start with a digit or '.'.
    let sign = at(0) == b'+' || at(0) == b'-';
    if sign {
        let three = t.get(1..4);
        let is_nan = three.is_some_and(|w| w.eq_ignore_ascii_case(b"nan"));
        let is_inf = three.is_some_and(|w| w.eq_ignore_ascii_case(b"inf"));
        if (is_nan || is_inf) && (cenv::isspace(at(4)) || at(4) == 0) {
            // goto convert
        } else if !cenv::isdigit(at(1)) && at(1) != b'.' {
            return false;
        }
    } else if !cenv::isdigit(at(0)) && at(0) != b'.' {
        return false;
    }
    // C lib.c:815-819: convert — errno = 0; r = strtod(s, &ep);
    //                  if (ep == s || errno == ERANGE) return false;
    let Some((mut r, ep, erange)) = strtod_core(t) else {
        return false;
    };
    if erange {
        return false;
    }
    // C lib.c:821-822: if (isnan(r) && s[0] == '-' && signbit(r) == 0)
    //                  r = -r;
    if r.is_nan() && at(0) == b'-' && !r.is_sign_negative() {
        r = -r;
    }
    // C lib.c:824-825: *result = r
    *result = r;
    // C lib.c:830-837: skip trailing whitespace; retval = end || trailing ok
    let mut e = ep;
    while e < t.len() && cenv::isspace(t[e]) {
        e += 1;
    }
    *no_trailing = e == t.len();
    e == t.len() || trailing_stuff_ok
}

/// glibc `strtod` on the forms that pass the [`is_valid_number`] guards:
/// optional sign then digits/dot/exponent, signed `0x` hex floats, or the
/// spelled `nan`/`inf`.  Returns `(value, end offset, errno==ERANGE)`;
/// None when no conversion happened (C `ep == s`, e.g. a lone `.`).
fn strtod_core(t: &[u8]) -> Option<(f64, usize, bool)> {
    let at = |i: usize| -> u8 { if i < t.len() { t[i] } else { 0 } };
    let si = if at(0) == b'+' || at(0) == b'-' {
        1usize
    } else {
        0usize
    };
    // Spelled nan/inf (the guards admit only these three-letter forms).
    if t.get(si..si + 3)
        .is_some_and(|w| w.eq_ignore_ascii_case(b"nan"))
    {
        // strtod would also eat "nan(...)" / further chars; the guards
        // ensure ws/end follows, so the prefix is exactly 3 letters.
        return Some((f64::NAN, si + 3, false));
    }
    if t.get(si..si + 3)
        .is_some_and(|w| w.eq_ignore_ascii_case(b"inf"))
    {
        let v = if at(0) == b'-' {
            f64::NEG_INFINITY
        } else {
            f64::INFINITY
        };
        return Some((v, si + 3, false));
    }
    if at(si) == b'0' && (at(si + 1) == b'x' || at(si + 1) == b'X') {
        return hex_strtod(t, si);
    }
    decimal_strtod(t)
}

/// The decimal half of the strtod port: C99 optional sign, digit run,
/// optional `.` + digit run, optional `e`/`E` exponent (consumed only when
/// digits follow).  The prefix is parsed by Rust's correctly-rounded
/// `f64::from_str` (identical to glibc's correctly-rounded strtod); range
/// classification reproduces glibc's ERANGE rule for decimal input,
/// verified against the reference (any subnormal or zero result from a
/// nonzero significand, and overflow, fail; an all-zero significand never
/// fails: `0e-9999` is valid).
fn decimal_strtod(t: &[u8]) -> Option<(f64, usize, bool)> {
    let at = |i: usize| -> u8 { if i < t.len() { t[i] } else { 0 } };
    let mut i = 0usize;
    if at(0) == b'+' || at(0) == b'-' {
        i = 1;
    }
    let mut ndig = 0usize;
    while i < t.len() && t[i].is_ascii_digit() {
        ndig += 1;
        i += 1;
    }
    if i < t.len() && t[i] == b'.' {
        i += 1;
        while i < t.len() && t[i].is_ascii_digit() {
            ndig += 1;
            i += 1;
        }
    }
    if ndig == 0 {
        return None; // C: ep == s ("." / "+.")
    }
    let mant_end = i;
    if i < t.len() && (t[i] == b'e' || t[i] == b'E') {
        let mut j = i + 1;
        if j < t.len() && (t[j] == b'+' || t[j] == b'-') {
            j += 1;
        }
        let d0 = j;
        while j < t.len() && t[j].is_ascii_digit() {
            j += 1;
        }
        if j > d0 {
            i = j; // exponent consumed only when digits follow (C strtod)
        }
    }
    // any nonzero mantissa digit? (an all-zero significand never
    // underflows, even with a huge negative exponent)
    let mut nonzero_sig = false;
    for c in &t[..mant_end] {
        if c.is_ascii_digit() && *c != b'0' {
            nonzero_sig = true;
            break;
        }
    }
    // prefix is pure ASCII; from_str accepts inf/nan spellings too but the
    // guards keep them out of the digit path.
    let txt = std::str::from_utf8(&t[..i]).ok()?;
    let v: f64 = txt.parse().ok()?; // overflow → inf, underflow → 0 (both Ok)
    let erange = if v.is_infinite() {
        true // C: ERANGE overflow
    } else if !nonzero_sig {
        false
    } else {
        v == 0.0 || v.is_subnormal() // C: ERANGE underflow (glibc decimal)
    };
    Some((v, i, erange))
}

/// Hex nibble value of an ASCII byte.
fn hexval(c: u8) -> Option<u8> {
    match c {
        b'0'..=b'9' => Some(c - b'0'),
        b'a'..=b'f' => Some(c - b'a' + 10),
        b'A'..=b'F' => Some(c - b'A' + 10),
        _ => None,
    }
}

/// The signed-hex half of the strtod port (reachable through a leading
/// sign, or unsigned once the awk hex guard at lib.c:892 has declined:
/// the guard fires only when a hex digit follows `0x`/`0X` at s[2], so
/// `0x1p3` unsigned is still rejected there while a dot-led `0x.8` passes
/// and parses as a C99 hex float; `0x`-without-a-hex-digit is not caught
/// either and falls back to the decimal prefix parse of the `0`).  glibc
/// behavior pinned by probe: hex digit runs around an optional `.`, an
/// optional `p`/`P` binary exponent (consumed only with digits); when no
/// hex digit exists at all glibc falls back to the decimal prefix parse
/// (`-0x…` → `-0`, stopping at `x`).  Values are exact binary so the
/// conversion assembles the f64 from the digit bits with a single
/// round-to-nearest-even step; ERANGE follows the probed glibc hex rule
/// (overflow → fail; subnormal/zero results fail only when inexact;
/// all-zero significands never fail).
fn hex_strtod(t: &[u8], si: usize) -> Option<(f64, usize, bool)> {
    let at = |i: usize| -> u8 { if i < t.len() { t[i] } else { 0 } };
    let neg = at(0) == b'-';
    let sign_zero = if neg { -0.0 } else { 0.0 };
    let mut i = si + 2; // past "0x"
    let mut frac = false;
    let mut fdigits: i64 = 0; // hex digits after the '.'
    let mut q: u128 = 0; // kept mantissa bits (top ~124)
    let mut drops: i64 = 0; // low nibbles shifted out of q
    let mut sticky = false; // dropped nibbles were nonzero
    let mut any = false;
    while i < t.len() {
        if let Some(v) = hexval(t[i]) {
            any = true;
            if frac {
                fdigits += 1;
            }
            if q > (u128::MAX >> 4) {
                sticky |= q & 0xF != 0;
                q >>= 4;
                drops += 1;
            }
            q = (q << 4) | u128::from(v);
            i += 1;
        } else if !frac && t[i] == b'.' {
            frac = true;
            i += 1;
        } else {
            break;
        }
    }
    if !any {
        // C: no hex digits at all — glibc falls back to the decimal
        // prefix parse of the same string ("-0…" stops at the 'x').
        return decimal_strtod(t);
    }
    // optional binary exponent (consumed only when digits follow)
    let mut p: i64 = 0;
    if i < t.len() && (t[i] == b'p' || t[i] == b'P') {
        let mut j = i + 1;
        let mut negp = false;
        if j < t.len() && (t[j] == b'+' || t[j] == b'-') {
            negp = t[j] == b'-';
            j += 1;
        }
        let d0 = j;
        let mut pe: i64 = 0;
        while j < t.len() && t[j].is_ascii_digit() {
            pe = pe.saturating_mul(10).saturating_add(i64::from(t[j] - b'0'));
            if pe > 1 << 40 {
                pe = 1 << 40; // outcome decided by the range checks below
            }
            j += 1;
        }
        if j > d0 {
            p = if negp { -pe } else { pe };
            i = j;
        }
    }
    if q == 0 {
        // zero significand: exact ±0 whatever the exponent (probed: no
        // ERANGE for "-0x0p99999")
        return Some((sign_zero, i, false));
    }
    // value = q · 2^e0 + tail(< 2^e0); digits dropped from q are counted
    // back in via +4·drops (each drop = one hex nibble = 4 bits).
    let e0 = p - 4 * fdigits + 4 * drops;
    if e0 < -2000 {
        // value < 2^-2000+128 ≪ half the smallest grid step → ±0, ERANGE
        return Some((sign_zero, i, true));
    }
    if e0 > 2000 {
        // value ≥ 2^2000 → overflow, ERANGE
        return Some((
            if neg {
                f64::NEG_INFINITY
            } else {
                f64::INFINITY
            },
            i,
            true,
        ));
    }
    let (v, erange) = hex_assemble(q, e0, sticky, neg);
    Some((v, i, erange))
}

/// Assemble `q·2^e0` (+ a sticky tail < 2^e0) into an f64 with a single
/// round-to-nearest-even step.  `(value, ERANGE)` per the probed glibc
/// hex rules: overflow → inf/ERANGE; subnormal/zero results are ERANGE
/// only when the rounding was inexact; exact subnormals pass.
fn hex_assemble(q: u128, e0: i64, sticky: bool, neg: bool) -> (f64, bool) {
    let sign_bit: u64 = if neg { 1 << 63 } else { 0 };
    let signed_zero = if neg { -0.0 } else { 0.0 };
    if q == 0 {
        return (signed_zero, false);
    }
    let t = (127 - q.leading_zeros()) as i64; // top bit index of q
    let l = t + e0; // floor(log2 value)
    if l >= -1022 {
        // normal-range rounding to 53 significant bits
        let s = t - 52;
        let (sig0, _inx) = if s > 0 {
            rshift_even(q, s as usize)
        } else {
            ((q << (-s)) as u64, false) // q < 2^52: exact
        };
        let mut sig = sig0;
        let mut exp2 = l - 52; // value = sig · 2^exp2, sig in [2^52, 2^53)
        if sig >= 1 << 53 {
            sig >>= 1;
            exp2 += 1; // rounding carry
        }
        if exp2 > 971 {
            // value ≥ 2^1024 → overflow (ERANGE)
            return (
                if neg {
                    f64::NEG_INFINITY
                } else {
                    f64::INFINITY
                },
                true,
            );
        }
        debug_assert!((-1074..=971).contains(&exp2));
        // f64 field = exp2 + 1075: value = sig·2^exp2 with sig (53 bits) in
        // [2^52, 2^53) ⇒ field = exp2 + 1023 + 52 = exp2 + 1075.
        let bits = sign_bit | (((exp2 + 1075) as u64) << 52) | (sig & ((1 << 52) - 1));
        return (f64::from_bits(bits), false);
    }
    // subnormal: value < 2^-1022, grid step 2^-1074 → n = value·2^1074
    let sh = e0 + 1074;
    if sh >= 0 {
        // exact shift left (n ≤ 2^51 here; sticky impossible in this
        // range — q would need ≥ 120 bits, pushing l above -1022)
        let n = (q << sh) as u64;
        return (f64::from_bits(sign_bit | n), sticky);
    }
    let (n, inx) = rshift_even(q, (-sh) as usize);
    if n == 0 {
        return (signed_zero, true); // underflow to zero → ERANGE
    }
    debug_assert!(n < (1 << 52));
    (f64::from_bits(sign_bit | n), inx || sticky)
}

/// Round `q` right by `s` bits to nearest, ties to even.  Returns the kept
/// integer and whether any bit was dropped (inexact).
fn rshift_even(q: u128, s: usize) -> (u64, bool) {
    if s == 0 {
        return (q as u64, false);
    }
    let kept = if s >= 128 { 0u128 } else { q >> s };
    let dropped = q - (kept << s);
    if dropped == 0 {
        return (kept as u64, false);
    }
    if s > 128 {
        // q < 2^128 < half = 2^(s-1) → always round down
        return (0, true);
    }
    let half = 1u128 << (s - 1);
    let up = dropped > half || (dropped == half && kept & 1 == 1);
    ((kept + u128::from(up)) as u64, true)
}

#[cfg(test)]
mod tests {
    // The float expectations pin the exact C-probed doubles (see
    // is_valid_number_matches_c_reference); the "excess" digits are the
    // values under test.
    #![allow(clippy::excessive_precision)]
    use super::*;

    /// Install the special view cells exactly as tran::syminit would (a
    /// fresh main symtab plus FS/RS/OFS/NF/... entries), so fldbld/
    /// recbld/getsval paths see valid cells.  Returns the symtab.
    fn install_specials() -> crate::types::Array {
        let st = crate::tran::makesymtab(8);
        *g::symtab() = st.clone();
        let fs = crate::tran::setsymtab(Some(b"FS"), Some(b" "), 0.0, STR | DONTFREE, &st);
        *g::fsloc() = fs.clone();
        let rs = crate::tran::setsymtab(Some(b"RS"), Some(b"\n"), 0.0, STR | DONTFREE, &st);
        *g::rsloc() = rs.clone();
        let ofs = crate::tran::setsymtab(Some(b"OFS"), Some(b" "), 0.0, STR | DONTFREE, &st);
        *g::ofsloc() = ofs.clone();
        let ors = crate::tran::setsymtab(Some(b"ORS"), Some(b"\n"), 0.0, STR | DONTFREE, &st);
        *g::orsloc() = ors.clone();
        let nf = crate::tran::setsymtab(Some(b"NF"), Some(b""), 0.0, NUM, &st);
        *g::nfloc() = nf.clone();
        let nr = crate::tran::setsymtab(Some(b"NR"), Some(b""), 0.0, NUM, &st);
        *g::nrloc() = nr.clone();
        let fnr = crate::tran::setsymtab(Some(b"FNR"), Some(b""), 0.0, NUM, &st);
        *g::fnrloc() = fnr.clone();
        let fname = crate::tran::setsymtab(Some(b"FILENAME"), Some(b""), 0.0, STR | DONTFREE, &st);
        *g::filenamecell() = fname.clone();
        let argc = crate::tran::setsymtab(Some(b"ARGC"), Some(b""), 0.0, NUM, &st);
        *g::argcloc() = argc.clone();
        st
    }

    /// Fresh full record/field state: recinit + specials + empty ARGV.
    fn fresh_state() {
        install_specials();
        recinit(8192);
        // ARGV cell in the symtab holding an empty table; g::argvcell must
        // point at the cell (not the table — `delete ARGV` replaces the
        // table inside the cell, upstream 1ced796/issue #229).
        let st = g::symtab().clone();
        let argvtab = crate::tran::makesymtab(8);
        let argv_cell =
            crate::tran::setsymtab(Some(b"ARGV"), Some(b""), 0.0, crate::types::ARR, &st);
        argv_cell.borrow_mut().sval = Sval::Table(argvtab);
        *g::argvcell() = argv_cell;
        *g::argno() = 1;
        *g::file() = Some(BStr::new());
        *g::donefld() = false;
        *g::donerec() = false;
        *g::lastfld() = 0;
    }

    /// Set $0 the way tran::setsval does on the $0 cell (also flips the
    /// lazy flags exactly like C).
    fn set_dollar0(content: &[u8]) {
        let f0 = fldcell(0);
        crate::tran::setsval(&f0, content);
    }

    fn dollar0() -> BStr {
        let f0 = fldcell(0);
        match &f0.borrow().sval {
            Sval::Str(s) => s.clone(),
            _ => BStr::new(),
        }
    }

    fn field_str(i: i32) -> BStr {
        let c = fldcell(i);
        match &c.borrow().sval {
            Sval::Str(s) => s.clone(),
            _ => BStr::new(),
        }
    }

    #[test]
    fn is_valid_number_matches_c_reference() {
        // ok/val/no_trailing captured from a C probe of the verbatim lib.c
        // is_valid_number (trailing_stuff_ok = false) and from the
        // reference awk binary (x+0 conversions).  `val` is what *result
        // must hold after the call: the parsed prefix for rows where C
        // converts (written even when the return value is false), or the
        // 12345.0 sentinel for rows where C returns before writing
        // (ERANGE / no-conversion / guard rejection).
        let cases: &[(&[u8], bool, f64, bool, bool)] = &[
            // (s, ok, result-after-call, no_trailing, ok_with_trailing)
            (b"1e9999", false, 12345.0, false, false), // ERANGE overflow
            (b"1e-9999", false, 12345.0, false, false), // ERANGE underflow
            (b"4.9406564584124654e-324", false, 12345.0, false, false), // ERANGE subnormal
            (b"5e-324", false, 12345.0, false, false),
            (b"0e-9999", true, 0.0, true, true), // zero significand: OK
            (b"-0x1p3", true, -8.0, true, true), // signed hex parses (C quirk)
            (b"+0x2", true, 2.0, true, true),
            (b"0x1p3", false, 12345.0, false, false), // unsigned 0x rejected
            (b"0x1", false, 12345.0, false, false),
            // hex guard fix cd89968: rejection needs a real hex digit at
            // s[2] (isxdigit).  C-probed at cd89968: without one the string
            // falls through to strtod, which converts just the "0" and
            // stops at the 'x' (junk; ok only with trailing_stuff_ok).
            (b"0x", false, 0.0, false, true),
            (b"0X", false, 0.0, false, true),
            (b"0xz", false, 0.0, false, true),
            (b"0xq1", false, 0.0, false, true),
            (b"0xG", false, 0.0, false, true),
            (b"0xgarbage", false, 0.0, false, true),
            (b"0xp3", false, 0.0, false, true),
            (b"0x.p1", false, 0.0, false, true),
            (b"0x.", false, 0.0, false, true),
            (b"0xx", false, 0.0, false, true),
            (b"00x1", false, 0.0, false, true),
            (b"0x 1", false, 0.0, false, true),
            (b"0x\t", false, 0.0, false, true),
            // high-bit byte at s[2]: glibc isxdigit(>=0x80) == 0, so the
            // guard must NOT fire (C-probed at cd89968; same fall-through).
            (b"0x\xff", false, 0.0, false, true),
            (b"0X\xff", false, 0.0, false, true),
            (b"0x\xc3\xa9", false, 0.0, false, true),
            (b"0x\xe9z", false, 0.0, false, true),
            // leading whitespace is skipped before the guard, as in C
            (b" 0x", false, 0.0, false, true),
            (b"\t0x1", false, 12345.0, false, false),
            // ...but a '.' before the digits still parses as a hex float
            // (guard tests only s[2]): C-probed at cd89968.
            (b"0x.8", true, 0.5, true, true),
            (b"0x.8p0", true, 0.5, true, true),
            (b"0x.e1", true, 0.87890625, true, true),
            (b"0x.e1p2", true, 3.515625, true, true),
            (b"0X.8", true, 0.5, true, true), // uppercase 0X, dot-led
            (b"0x.8e2", true, 0.55517578125, true, true), // e is a hex digit
            (b"0x.8g", false, 0.5, false, true), // junk after; value written
            // guard still rejects when s[2] IS a hex digit (result unwritten)
            (b"0Xe2", false, 12345.0, false, false),
            (b"0X1", false, 12345.0, false, false),
            (b"0x0", false, 12345.0, false, false),
            (b"0x1.8p0", false, 12345.0, false, false),
            (b"0x1.2p3junk", false, 12345.0, false, false),
            (b"-0x1.8p+2", true, -6.0, true, true),
            (b"inf", false, 12345.0, false, false),
            (b"-inf", true, f64::NEG_INFINITY, true, true),
            (b"+inf", true, f64::INFINITY, true, true),
            (b"infinity", false, 12345.0, false, false),
            (b"nan", false, 12345.0, false, false),
            (b"-nan", true, f64::NAN, true, true),
            (b"+nan", true, f64::NAN, true, true),
            (b"nan(foo)", false, 12345.0, false, false),
            (b" 1", true, 1.0, true, true),
            (b"1.5e+3", true, 1500.0, true, true),
            (b"-0", true, -0.0, true, true),
            (b"00", true, 0.0, true, true),
            (b"0", true, 0.0, true, true),
            (b"0 1", false, 0.0, false, true), // "0", ws, then junk '1'
            (b"1x", false, 1.0, false, true), // decimal sibling of the 0x rows
            (b"1.", true, 1.0, true, true),
            (b".5", true, 0.5, true, true),
            (b".", false, 12345.0, false, false), // ep == s
            (b"+", false, 12345.0, false, false),
            (b"1e", false, 1.0, false, true), // parses "1"; junk 'e'
            (b"1e+", false, 1.0, false, true),
            (b"12abc", false, 12.0, false, true),
            (b"0.0000e-9999", true, 0.0, true, true),
            (b"1e-320", false, 12345.0, false, false),
            (b"1e-323", false, 12345.0, false, false),
            (
                b"2.2250738585072014e-308",
                true,
                2.2250738585072014e-308,
                true,
                true,
            ),
            (
                b"1.7976931348623157e308",
                true,
                1.7976931348623157e308,
                true,
                true,
            ),
            (b"1.7976931348623159e308", false, 12345.0, false, false),
            (b"1e308", true, 1e308, true, true),
            (b"-1e9999", false, 12345.0, false, false),
            (b"1e+3x", false, 1000.0, false, true),
            (b"0.5e", false, 0.5, false, true),
            (b"-0x", false, -0.0, false, true), // hex fails → decimal "-0"
            (b"-0x1", true, -1.0, true, true),
            (b"-0x1p", false, -1.0, false, true),
            (b"-0x1p+", false, -1.0, false, true),
            (b"1e-307", true, 9.9999999999999991e-308, true, true),
            (b"2e-308", false, 12345.0, false, false),
            (b"4e-324", false, 12345.0, false, false),
            (b"0e0", true, 0.0, true, true),
            (b"000", true, 0.0, true, true),
            (b"- 1", false, 12345.0, false, false),
            (b"\t1\n", true, 1.0, true, true),
            (b"12.", true, 12.0, true, true),
            (b"+.5", true, 0.5, true, true),
            (b"-.5", true, -0.5, true, true),
            (
                b"1.7976931348623158e308",
                true,
                1.7976931348623157e308,
                true,
                true,
            ),
            (b"  +nan", true, f64::NAN, true, true),
            (b"+nanx", false, 12345.0, false, false),
            (b"-nan ", true, f64::NAN, true, true),
            (b"1e+309", false, 12345.0, false, false),
            (b"9e-325", false, 12345.0, false, false),
            (b"-0x0p0", true, -0.0, true, true),
            (b"5.e3", true, 5000.0, true, true),
            (b"+5e3", true, 5000.0, true, true),
            // hex range edges (C probe: value/errno)
            (b"-0x1p-1074", true, -4.9406564584124654e-324, true, true),
            (b"-0x1p-1075", false, 12345.0, false, false),
            (b"-0x1p1024", false, 12345.0, false, false),
            (b"-0x1p1023", true, -8.9884656743115795e307, true, true),
            (
                b"-0x1.fffffffffffffp1023",
                true,
                -1.7976931348623157e308,
                true,
                true,
            ),
            (b"-0x1.fffffffffffff8p1023", false, 12345.0, false, false),
            (b"-0x1.00000000000001p0", true, -1.0, true, true), // tie → even
            (b"-0x1.0000000000001p-1074", false, 12345.0, false, false), // inexact subnormal
            (b"-0x1.0000000000002p-1074", false, 12345.0, false, false),
            (
                b"-0x1.ffffffffffffep-1023",
                true,
                -2.2250738585072009e-308,
                true,
                true,
            ), // exact subnormal
            (b"-0x1.8p-1073", true, -1.4821969375237396e-323, true, true),
            (b"-0x0p99999", true, -0.0, true, true),
            (b"-0x0.0000000000001p-1074", false, 12345.0, false, false),
            (b"-0x1.8e2p0", true, -1.55517578125, true, true),
            (b"-0x.8p0", true, -0.5, true, true),
            (b"-0x1p-1073", true, -9.8813129168249309e-324, true, true),
            // 1.5 grid units: rounds to 2·2^-1074 (even) inexactly → ERANGE
            (b"-0x1.8p-1074", false, 12345.0, false, false),
            (b"-0x1.0000000000001p-1023", false, 12345.0, false, false),
            (b"-0x1.0000000000004p-1074", false, 12345.0, false, false),
            (
                b"-0x1.000000000000000000000000000000000000001p0",
                true,
                -1.0,
                true,
                true,
            ),
            (
                b"-0xffffffffffffffffffffffffffffffffffffffffp0",
                true,
                -1.4615016373309029e48,
                true,
                true,
            ),
            (
                b"-0x10000000000000p0",
                true,
                -4503599627370496.0,
                true,
                true,
            ),
        ];
        for &(s, ok, val, no_tr, ok_trail) in cases {
            let mut nt = true; // sentinel: reset to false at entry
            let mut res: f64 = 12345.0;
            let got = is_valid_number(s, false, &mut nt, &mut res);
            assert_eq!(
                got,
                ok,
                "is_valid_number({:?}, false)",
                String::from_utf8_lossy(s)
            );
            if val.is_nan() {
                assert!(res.is_nan(), "value for {:?}", String::from_utf8_lossy(s));
            } else {
                assert_eq!(
                    res,
                    val,
                    "value for {:?} (ok={})",
                    String::from_utf8_lossy(s),
                    ok
                );
            }
            assert_eq!(
                nt,
                no_tr,
                "no_trailing for {:?}",
                String::from_utf8_lossy(s)
            );
            // trailing_stuff_ok variant (probe column ok_trail)
            let mut res2: f64 = 0.0;
            let mut nt2 = false;
            let got2 = is_valid_number(s, true, &mut nt2, &mut res2);
            assert_eq!(
                got2,
                ok_trail,
                "trailing variant of {:?}",
                String::from_utf8_lossy(s)
            );
        }
        // is_number = is_valid_number(s, false, NULL, val)
        let mut v = 0.0;
        assert!(is_number(b"12", &mut v));
        assert_eq!(v, 12.0);
        assert!(!is_number(b"12abc", &mut v));
        assert!(is_number(b" 12 ", &mut v));
        assert!(!is_number(b"0x12", &mut v));
        // the awk-level conversions from the reference binary
        let conv = |s: &[u8]| {
            let mut v = 0.0;
            let _ = is_valid_number(s, true, &mut false, &mut v);
            v
        };
        assert_eq!(conv(b"-0x1p3"), -8.0);
        assert_eq!(conv(b"0x1p3"), 0.0);
        assert_eq!(conv(b"1e9999"), 0.0);
    }

    #[test]
    fn isclvar_matches_c() {
        // expectations verified against the C reference binary
        assert!(isclvar(b"x=1"));
        assert!(isclvar(b"_x=1"));
        assert!(isclvar(b"a1_b=2"));
        assert!(!isclvar(b"="));
        assert!(!isclvar(b"x"));
        assert!(!isclvar(b"x1"));
        assert!(!isclvar(b"1x=1")); // digits cannot start a name (a file arg)
        assert!(isclvar(b"x=y=z")); // split at the FIRST '='; value "y=z"
        assert!(!isclvar(b""));
        assert!(!isclvar(b"x =1"));
        assert!(isclvar(b"a="));
        assert!(isclvar(b"a=b c")); // the scan stops at '=' before the space
        assert!(!isclvar(b" a=1"));
    }

    #[test]
    fn recinit_makes_dollar0_and_fields() {
        fresh_state();
        // fldtab[0]: $0 cell; cells 1..=nfields exist with decimal nvals
        assert_eq!(g::fldtab().len(), 3);
        let f0 = fldcell(0);
        assert_eq!(f0.borrow().nval, b"0");
        assert_eq!(f0.borrow().tval.0, REC | STR | DONTFREE);
        assert_eq!(&dollar0(), b"");
        assert_eq!(field_str(1), b"");
        assert_eq!(fldcell(1).borrow().nval, b"1");
        assert_eq!(fldcell(2).borrow().nval, b"2");
        assert_eq!(*g::nfields(), 2);
        // record is an empty NUL-terminated buffer of recsize capacity
        assert_eq!(*g::recsize(), 8192);
        assert_eq!(g::record().len(), 8192);
        assert_eq!(cstr_len(&g::record()), 0);
    }

    #[test]
    fn fldbld_whitespace_splitting() {
        fresh_state();
        set_dollar0(b" a b  c ");
        *g::donefld() = false;
        *g::donerec() = true;
        crate::lib::fldbld();
        assert!(*g::donefld());
        assert!(*g::donerec());
        assert_eq!(g::nf(), 3.0);
        assert_eq!(*g::lastfld(), 3);
        assert_eq!(&field_str(1), b"a");
        assert_eq!(&field_str(2), b"b");
        assert_eq!(&field_str(3), b"c");
        assert_eq!(&field_str(4), b""); // cleaned tail
        // numeric field marking
        set_dollar0(b"12 3.5 x");
        *g::donefld() = false;
        *g::donerec() = true;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 3.0);
        assert!(crate::types::isnum(&fldcell(1)));
        assert_eq!(fldcell(1).borrow().fval, 12.0);
        assert!(crate::types::isnum(&fldcell(2)));
        assert_eq!(fldcell(2).borrow().fval, 3.5);
        assert!(!crate::types::isnum(&fldcell(3)));
    }

    #[test]
    fn fldbld_single_char_fs() {
        fresh_state();
        // FS = ":" single char: "a::b" → 3 fields [a][][b]; trailing
        // separators produce a trailing empty field ("a:" → 2).
        let fs = g::fsloc().clone();
        crate::tran::setsval(&fs, b":");
        set_dollar0(b"a::b");
        *g::donefld() = false;
        *g::donerec() = true;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 3.0);
        assert_eq!(&field_str(1), b"a");
        assert_eq!(&field_str(2), b"");
        assert_eq!(&field_str(3), b"b");
        set_dollar0(b"a:");
        *g::donefld() = false;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 2.0);
        assert_eq!(&field_str(1), b"a");
        assert_eq!(&field_str(2), b"");
        // empty record → NF = 0
        set_dollar0(b"");
        *g::donefld() = false;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 0.0);
    }

    #[test]
    fn fldbld_regex_fs() {
        fresh_state();
        let fs = g::fsloc().clone();
        crate::tran::setsval(&fs, b":+");
        set_dollar0(b"a::b:c");
        *g::donefld() = false;
        *g::donerec() = true;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 3.0);
        assert_eq!(&field_str(1), b"a");
        assert_eq!(&field_str(2), b"b");
        assert_eq!(&field_str(3), b"c");
        // trailing separator → trailing empty field
        set_dollar0(b"a::");
        *g::donefld() = false;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 2.0);
        assert_eq!(&field_str(1), b"a");
        assert_eq!(&field_str(2), b"");
    }

    #[test]
    fn fldbld_empty_fs_per_char() {
        fresh_state();
        let fs = g::fsloc().clone();
        crate::tran::setsval(&fs, b"");
        set_dollar0(b"abc");
        *g::donefld() = false;
        *g::donerec() = true;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 3.0);
        assert_eq!(&field_str(1), b"a");
        assert_eq!(&field_str(2), b"b");
        assert_eq!(&field_str(3), b"c");
        // field cells from the FS=="" path are freeable (no DONTFREE);
        // the $0 cell became freeable too when setsval assigned it a fresh
        // string (setsval clears DONTFREE unconditionally, C tran.c:365-372
        // — the May-2022 leak fix; the record alias is gone once $0 is
        // rewritten).
        assert!(crate::types::freeable(&fldcell(1)));
        assert!(crate::types::freeable(&fldcell(0)));
    }

    #[test]
    fn fldbld_uses_saved_fs_at_record_time() {
        fresh_state();
        // read a record with FS=":"; then change FS before splitting —
        // fields must still split with the saved ":"
        let fs = g::fsloc().clone();
        crate::tran::setsval(&fs, b":");
        set_dollar0(b"a:b");
        crate::lib::savefs();
        crate::tran::setsval(&fs, b" ");
        *g::donefld() = false;
        *g::donerec() = true;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 2.0);
        assert_eq!(&field_str(1), b"a");
        assert_eq!(&field_str(2), b"b");
    }

    #[test]
    fn recbld_joins_fields_with_ofs() {
        fresh_state();
        set_dollar0(b"a b c");
        *g::donefld() = false;
        *g::donerec() = true;
        crate::lib::fldbld();
        // touch $2, invalidating $0
        let f2 = fldcell(2);
        crate::tran::setsval(&f2, b"X");
        assert!(!*g::donerec());
        crate::lib::recbld();
        assert!(*g::donerec());
        assert_eq!(&dollar0(), b"a X c");
        let rec_content = {
            let r = g::record();
            r[..cstr_len(&r)].to_vec()
        };
        assert_eq!(rec_content, b"a X c");
        // the $0 cell is REC|STR|DONTFREE and not NUM after recbld
        let f0 = fldcell(0);
        assert_eq!(
            f0.borrow().tval.0 & (REC | STR | DONTFREE),
            REC | STR | DONTFREE
        );
        // OFS join: invalidate $0 again (touch $2), then set OFS; recbld
        // reads the OFS cell fresh on every call (the OFS-set itself only
        // triggers recbld when donerec is already false, C tran.c).
        let ofs = g::ofsloc().clone();
        crate::tran::setsval(&ofs, b"-");
        assert!(*g::donerec(), "OFS change alone does not rebuild");
        let f2 = fldcell(2);
        crate::tran::setsval(&f2, b"X");
        assert!(!*g::donerec());
        crate::lib::recbld();
        assert_eq!(&dollar0(), b"a-X-c");
        // NF = 0 → $0 becomes empty
        let nf = g::nfloc().clone();
        crate::tran::setfval(&nf, 0.0);
        crate::lib::recbld();
        assert_eq!(&dollar0(), b"");
    }

    #[test]
    fn newfld_setlastfld_fieldadr_semantics() {
        fresh_state();
        assert_eq!(*g::lastfld(), 0);
        crate::lib::newfld(3);
        assert_eq!(*g::lastfld(), 3);
        assert_eq!(g::nf(), 3.0);
        // growfldtab doubles: 2*2 = 4 ≥ 3 → nfields 4 (C lib.c:479)
        assert_eq!(*g::nfields(), 4);
        assert_eq!(g::fldtab().len(), 5);
        // $0 was untouched: it is now stale → recbld empties it
        assert_eq!(&dollar0(), b"");
        // fieldadr beyond NF but ≤ nfields works
        let c = crate::lib::fieldadr(4);
        assert_eq!(c.borrow().nval, b"4");
        // fieldadr far beyond grows the table but not NF
        let c = crate::lib::fieldadr(7);
        assert_eq!(c.borrow().nval, b"7");
        assert_eq!(*g::nfields(), 8);
        assert_eq!(g::nf(), 3.0);
        // setlastfld shrinks and cleans
        crate::lib::setlastfld(1);
        assert_eq!(*g::lastfld(), 1);
        assert_eq!(&field_str(2), b"");
        assert_eq!(&field_str(3), b"");
    }

    #[test]
    fn fldbld_csv_fields() {
        // All expectations captured from the C reference binary at the
        // csv merge (0a497bc5) with --csv (verified vs C).
        fresh_state();
        *g::csv() = true;
        // basic comma split; quoted fields with embedded commas; "" is an
        // escaped quote inside a quoted field
        for (rec, fields) in [
            (b"a,b".as_slice(), &[b"a".as_slice(), b"b"][..]),
            (b"\"x,y\",z,", &[b"x,y".as_slice(), b"z", b""][..]),
            (b"a,\"b\"\"c\",d", &[b"a".as_slice(), b"b\"c", b"d"][..]),
            (b"a, \"b c\",d", &[b"a".as_slice(), b" \"b c\"", b"d"][..]),
            (b",\"lead empty\",", &[b"".as_slice(), b"lead empty", b""][..]),
            // an unterminated quoted field runs to the end of the record
            (b"\"unterminated,x", &[b"unterminated,x".as_slice()][..]),
            // quote mid-field is literal text (unquoted parse)
            (b"a\"\"b", &[b"a\"\"b".as_slice()][..]),
            // whitespace is NOT trimmed under csv
            (b"  spaced  ,ok", &[b"  spaced  ".as_slice(), b"ok"][..]),
        ] {
            set_dollar0(rec);
            *g::donefld() = false;
            *g::donerec() = true;
            crate::lib::fldbld();
            assert_eq!(g::nf(), fields.len() as f64, "$0 = {:?}", rec);
            assert_eq!(*g::lastfld(), fields.len() as i32);
            for (i, f) in fields.iter().enumerate() {
                assert_eq!(&field_str(i as i32 + 1), *f, "$0 = {:?}, ${}", rec, i + 1);
            }
        }
        // a trailing comma produces a trailing EMPTY field (C: the comma
        // is consumed by the same `if (*r++ == 0) break` that tests the
        // record end, so the loop runs once more with an empty field)
        set_dollar0(b"a,");
        *g::donefld() = false;
        *g::donerec() = true;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 2.0);
        assert_eq!(&field_str(1), b"a");
        assert_eq!(&field_str(2), b"");
        // $0 = "" under csv → NF 0 (no field loop runs at all)
        set_dollar0(b"");
        *g::donefld() = false;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 0.0);
        // stale fields from a previous record are cleaned out
        set_dollar0(b"1,2,3,4");
        *g::donefld() = false;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 4.0);
        set_dollar0(b"x");
        *g::donefld() = false;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 1.0);
        assert_eq!(&field_str(2), b"");
        assert_eq!(&field_str(3), b"");
        // numeric fields are marked NUM like every other branch
        set_dollar0(b"12,x,3.5");
        *g::donefld() = false;
        crate::lib::fldbld();
        assert!(crate::types::isnum(&fldcell(1)));
        assert_eq!(fldcell(1).borrow().fval, 12.0);
        assert!(!crate::types::isnum(&fldcell(2)));
        assert!(crate::types::isnum(&fldcell(3)));
        assert_eq!(fldcell(3).borrow().fval, 3.5);
        *g::csv() = false;
    }

    #[test]
    fn fldbld_csv_overrides_any_fs() {
        // C branch order (lib.c:402-496, commit a964213 "inconsistent
        // handling of -F and --csv"): under --csv NO FS setting reaches the
        // field splitting — the regexp (len > 1) branch is now gated
        // `!CSV`, so single-char, whitespace and multi-char (regexp) FS all
        // lose to the CSV comma/quote split.  Verified vs the reference:
        // `--csv -F: 'x,y'` → NF 2 (csv split),
        // `--csv -F':+' 'x,y'` → NF 2 (regexp FS no longer wins: ':+' has
        // no ':' in "x,y", but CSV splits on the comma regardless).
        fresh_state();
        *g::csv() = true;
        let fs = g::fsloc().clone();
        crate::tran::setsval(&fs, b":");
        crate::lib::savefs(); // snapshot FS=":" like a real record read
        set_dollar0(b"x,y");
        *g::donefld() = false;
        *g::donerec() = true;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 2.0, "single-char FS does not override csv");
        crate::tran::setsval(&fs, b":+");
        crate::lib::savefs();
        set_dollar0(b"x,y");
        *g::donefld() = false;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 2.0, "regexp FS does not override csv (a964213)");
        assert_eq!(&field_str(1), b"x");
        assert_eq!(&field_str(2), b"y");
        // non-CSV mode keeps the old order: regexp FS splits first.
        *g::csv() = false;
        *g::donefld() = false;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 1.0, "regexp FS splits first without --csv");
        assert_eq!(&field_str(1), b"x,y");
        // whitespace FS=" " does not split under csv either: one field per
        // record via the CSV branch
        *g::csv() = true;
        crate::tran::setsval(&fs, b" ");
        crate::lib::savefs();
        set_dollar0(b"a b");
        *g::donefld() = false;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 1.0);
        assert_eq!(&field_str(1), b"a b");
        *g::csv() = false;
    }

    #[test]
    fn fldbld_empty_fs_per_utf8_sequence() {
        // csv merge: the FS=="" per-field split uses u8_nextlen (utf-8
        // sequences) instead of the old locale mblen.  Verified vs the C
        // reference: 'a\u00e9b' splits into [a][\u00e9][b] (é = C3 A9),
        // and a raw high byte (0xFF) is a 1-byte field.  The per-sequence
        // split is multibyte-gated on g::awk_mb_cur_max (run.c u8_nextlen,
        // Oct-2023 locale fix) — arm it like C main does so the C.UTF-8
        // test locale takes the utf-8 path (single-byte mode would give
        // four 1-byte fields for the first record).
        crate::types::cenv::setlocale_ctype();
        *g::awk_mb_cur_max() = crate::types::cenv::mb_cur_max();
        fresh_state();
        let fs = g::fsloc().clone();
        crate::tran::setsval(&fs, b"");
        set_dollar0(b"a\xc3\xa9b");
        *g::donefld() = false;
        *g::donerec() = true;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 3.0);
        assert_eq!(&field_str(1), b"a");
        assert_eq!(&field_str(2), b"\xc3\xa9");
        assert_eq!(&field_str(3), b"b");
        // invalid continuation byte: the 0xC3 starts a 2-byte sequence
        // that is not completed, so it is one 1-byte field (u8_isutf 0)
        set_dollar0(b"a\xc3b");
        *g::donefld() = false;
        crate::lib::fldbld();
        assert_eq!(g::nf(), 3.0);
        assert_eq!(&field_str(1), b"a");
        assert_eq!(&field_str(2), b"\xc3");
        assert_eq!(&field_str(3), b"b");
    }

    #[test]
    fn readrec_csv_mode() {
        // All expectations captured from the C reference binary at the
        // csv merge (0a497bc5) with --csv (verified vs C).
        fresh_state();
        *g::csv() = true;
        let dir = std::env::temp_dir();
        let path = dir.join(format!("awk_lib_readcsv_{}.txt", std::process::id()));
        // a record pair where the file does NOT end in a newline: the
        // last record is delivered by the getrec `c != 0 || buf[0] != 0`
        // test — readrec itself returns 0 for it (EOF-terminated and the
        // buffer did not grow during the call, the commit-3c2e168a isrec
        // rule; the "c,d" content still arrives in the buffer)
        std::fs::write(&path, b"a,b\r\nc,d").unwrap();
        let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
        let mut f = rc.borrow_mut();
        let mut buf: Vec<u8> = vec![0; 8192];
        let mut sz = 8192usize;
        // \r\n record terminator is stripped; quotes stay in $0
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, true), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"a,b");
        // EOF right after "c,d": content is delivered, return is 0 (no
        // growth: 2 bytes fit the entry 8192)
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 0);
        assert_eq!(&buf[..cstr_len(&buf)], b"c,d");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 0);
        assert_eq!(cstr_len(&buf), 0);
        drop(f);
        // quoted multiline field: \n inside "..." is part of the record;
        // the \r of an in-quote \r\n collapses to \n (lib.c:311-312)
        std::fs::write(&path, b"\"x\ny\"\r\nz\r\n").unwrap();
        let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
        let mut f = rc.borrow_mut();
        let mut buf: Vec<u8> = vec![0; 8192];
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, true), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"\"x\ny\"");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"z");
        drop(f);
        // in-quote \r\n → \n (the \r is removed, the \n kept)
        std::fs::write(&path, b"\"\r\ninside\",b\r\n").unwrap();
        let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
        let mut f = rc.borrow_mut();
        let mut buf: Vec<u8> = vec![0; 8192];
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, true), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"\"\ninside\",b");
        drop(f);
        // a \r before EOF stays in the record (only a \n terminator
        // triggers the trailing \r removal)
        std::fs::write(&path, b"a\r").unwrap();
        let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
        let mut f = rc.borrow_mut();
        let mut buf: Vec<u8> = vec![0; 8192];
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, true), 0);
        assert_eq!(&buf[..cstr_len(&buf)], b"a\r");
        drop(f);
        // long \n-terminated record across the 8192-byte initial buffer
        // (pre-3c2e168a C readrec's stale `*pbuf = buf` was a
        // use-after-free here; the Vec model keeps the grown buffer — see
        // readcsvrec FIX-NOTE)
        let mut big: Vec<u8> = vec![b'x'; 10000];
        big.extend_from_slice(b"y\n");
        std::fs::write(&path, &big).unwrap();
        let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
        let mut f = rc.borrow_mut();
        let mut buf: Vec<u8> = vec![0; 8192];
        let mut sz = 8192usize;
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, true), 1);
        assert_eq!(cstr_len(&buf), 10001);
        assert!(buf[..10000].iter().all(|&b| b == b'x'));
        assert_eq!(buf[10000], b'y');
        assert!(sz >= 10001, "buffer was grown");
        assert_eq!(buf.len(), sz);
        drop(f);
        let _ = std::fs::remove_file(&path);
        *g::csv() = false;
    }

    #[test]
    fn readrec_csv_eof_growth_boundaries() {
        // The commit-3c2e168a isrec rule for EOF-terminated (no trailing
        // newline) csv records: readrec returns 0 exactly when the buffer
        // did NOT grow during the readcsvrec call.  Boundaries below
        // verified against the C reference built at 3c2e168a with --csv
        // via `getline v < f` on a fresh 8192-byte buffer (n=1/len kept vs
        // n=0/dropped): 8191 bytes → 0; 8192 (the final NUL-room adjbuf
        // "readcsvrec 4" grows 8192→16384) → 1; 10000 (append-loop
        // growth) → 1; empty → 0.  (The ≥-entry-size rows follow the
        // moved-block reading of C's `rr == buf` pointer test — C itself
        // can return 0 when glibc extends the block in place; see the
        // ALLOCATOR CAVEAT in readrec's CSV-branch comment.)
        fresh_state();
        *g::csv() = true;
        let dir = std::env::temp_dir();
        let path = dir.join(format!("awk_lib_readcsv_eof_{}.txt", std::process::id()));
        let cases: &[(usize, i32)] = &[
            (0, 0),      // empty file: EOF before any byte
            (8191, 0),   // fits: no growth, EOF-terminated → dropped flag
            (8192, 1),   // exact: final NUL-room adjbuf grows → record
            (8193, 1),   // append-loop growth → record
            (10000, 1),  // ditto (the 3c2e168a >8k crash-fix subject)
        ];
        for &(n, want) in cases {
            let data: Vec<u8> = vec![b'q'; n];
            std::fs::write(&path, &data).unwrap();
            let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
            let mut f = rc.borrow_mut();
            let mut buf: Vec<u8> = vec![0; 8192];
            let mut sz = 8192usize;
            let got = crate::lib::readrec(&mut buf, &mut sz, &mut f, true);
            assert_eq!(got, want, "readrec return for {n}-byte unterminated record");
            if n == 0 {
                assert_eq!(cstr_len(&buf), 0, "empty file: no content");
            } else {
                // content is delivered in the buffer either way (getrec's
                // `c != 0 || buf[0] != 0` fallback keeps it)
                assert_eq!(cstr_len(&buf), n, "content length for {n}-byte record");
            }
            drop(f);
        }
        let _ = std::fs::remove_file(&path);
        *g::csv() = false;
    }

    #[test]
    fn readrec_csv_eof_growth_relative_to_entry_size() {
        // The commit-3c2e168a isrec rule is RELATIVE to the window's ENTRY
        // size, not an absolute threshold: readrec returns 0 for an
        // EOF-terminated record exactly when the record (plus its NUL room)
        // fits the entry *pbufsize, whatever that size is.  These rows use a
        // PRE-GROWN 16384-byte window (the state the main loop is in after a
        // >8k record already grew the buffer — cf. csvg07), so a 9000-byte
        // unterminated record now FITS: no adjbuf is attempted (deterministic
        // in C too — no realloc ⇒ no move-vs-in-place lottery), readrec
        // returns 0, and the content is still delivered in the window.  An
        // 16384-byte unterminated record needs the final NUL-room adjbuf
        // "readcsvrec 4" (rr+1 = 16385 > 16384) → returns 1 (moved-block
        // reading, the ALLOCATOR-CAVEAT rows).  A hardcoded-8192 or
        // absolute-length reimplementation fails these rows.
        fresh_state();
        *g::csv() = true;
        let dir = std::env::temp_dir();
        let path = dir.join(format!("awk_lib_readcsv_eof2_{}.txt", std::process::id()));
        let cases: &[(usize, i32)] = &[
            (9000, 0),   // fits the 16384 entry window: no growth → dropped
            (16383, 0),  // fits (rr+1 = 16384 <= 16384): no growth → dropped
            (16384, 1),  // exact: final NUL-room adjbuf grows 16384 → record
            (20000, 1),  // append-loop growth past 16384 → record
        ];
        for &(n, want) in cases {
            let data: Vec<u8> = vec![b'w'; n];
            std::fs::write(&path, &data).unwrap();
            let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
            let mut f = rc.borrow_mut();
            let mut buf: Vec<u8> = vec![0; 16384];
            let mut sz = 16384usize;
            let got = crate::lib::readrec(&mut buf, &mut sz, &mut f, true);
            assert_eq!(got, want, "readrec return for {n}-byte unterminated record (entry 16384)");
            assert_eq!(cstr_len(&buf), n, "content length for {n}-byte record");
            drop(f);
        }
        let _ = std::fs::remove_file(&path);
        *g::csv() = false;
    }

    #[test]
    fn readrec_csv_mode_respects_rs_cell() {
        // C readrec calls getsval(rsloc) at entry even in CSV mode
        // (lib.c:231) but the branch never reads it — a csv read with any
        // RS value behaves identically (verified vs C: --csv ignores RS).
        fresh_state();
        *g::csv() = true;
        let rs = g::rsloc().clone();
        crate::tran::setsval(&rs, b":");
        let dir = std::env::temp_dir();
        let path = dir.join(format!("awk_lib_readcsv_rs_{}.txt", std::process::id()));
        std::fs::write(&path, b"a,b\nc").unwrap();
        let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
        let mut f = rc.borrow_mut();
        let mut buf: Vec<u8> = vec![0; 8192];
        let mut sz = 8192usize;
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, true), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"a,b");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 0);
        assert_eq!(&buf[..cstr_len(&buf)], b"c");
        let _ = std::fs::remove_file(&path);
        *g::csv() = false;
    }

    #[test]
    fn readrec_plain_and_paragraph_modes() {
        fresh_state();
        let dir = std::env::temp_dir();
        let path = dir.join(format!("awk_lib_readrec_{}.txt", std::process::id()));
        std::fs::write(&path, b"one\ntwo\n\nthree").unwrap();
        let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
        let mut buf: Vec<u8> = vec![0; 8192];
        let mut sz = 8192usize;
        // RS = "\n" default
        let rs = g::rsloc().clone();
        crate::tran::setsval(&rs, b"\n");
        let mut f = rc.borrow_mut();
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, true), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"one");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"two");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"three");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 0);
        drop(f);
        // RS = "" paragraph mode
        std::fs::write(&path, b"a\nb\n\nc").unwrap();
        let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
        crate::tran::setsval(&rs, b"");
        let mut f = rc.borrow_mut();
        let mut buf: Vec<u8> = vec![0; 8192];
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, true), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"a\nb");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"c");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 0);
        drop(f);
        // single-char RS ":"
        std::fs::write(&path, b"x:y:").unwrap();
        let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
        crate::tran::setsval(&rs, b":");
        let mut f = rc.borrow_mut();
        let mut buf: Vec<u8> = vec![0; 8192];
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, true), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"x");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 1);
        assert_eq!(&buf[..cstr_len(&buf)], b"y");
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 0);
        drop(f);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn readrec_regex_rs() {
        fresh_state();
        let dir = std::env::temp_dir();
        let path = dir.join(format!("awk_lib_readrec_re_{}.txt", std::process::id()));
        // records split on the regex RS; a long record forces buffer
        // growth through fnematch's adjbuf path
        let mut content: Vec<u8> = Vec::new();
        content.extend(std::iter::repeat_n(b'x', 20000));
        content.extend_from_slice(b"\n\nnext");
        std::fs::write(&path, &content).unwrap();
        let rc = AwkFile::open_read(path.as_os_str().as_encoded_bytes()).expect("open");
        let rs = g::rsloc().clone();
        crate::tran::setsval(&rs, b"\n\n");
        let mut f = rc.borrow_mut();
        let mut buf: Vec<u8> = vec![0; 8192];
        let mut sz = 8192usize;
        // The C getrec caller clears buf[0] before every readrec
        // (lib.c:158-159, the saveb0 dance) — without it, a bare readrec
        // loop at commit c78a04e re-returns the stale EOF record forever
        // (fnematch's found=0 path leaves buf[0] non-zero; verified in a
        // direct-readrec C harness built from this commit's view).
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, true), 1);
        assert_eq!(cstr_len(&buf), 20000);
        assert!(buf[..20000].iter().all(|&b| b == b'x'));
        // C-verified at 89d12d3 (a.out at /tmp/chorus/awkbuild-89d12d3,
        // RS="\n\n", same input): commit 89d12d3 ("Additional fix in
        // lib.c.") added `memset(buf, 0, bufsize)` at the top of the
        // regex-RS branch (lib.c:239), zeroing the reused window before
        // fnematch.  At its parent c625b97 the rewritten fnematch
        // re-read the STALE window at EOF — record 2 was "next" followed
        // by 19996 leftover 'x' bytes up to the old NUL at 20000 (a.out
        // printed length($0) == 20000 for NR 2).  Zeroed, the EOF scan
        // stops at the data end, so record 2 is now the clean 4-byte
        // "next" (a.out prints length($0) == 4 for NR 2, end NR=2).
        buf[0] = 0; // C getrec's per-call clear
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 1);
        assert_eq!(cstr_len(&buf), 4);
        assert_eq!(&buf[..4], b"next");
        assert_eq!(buf[4], 0, "the memset left the stale window zeroed");
        buf[0] = 0; // C getrec's per-call clear → clean EOF this time
        assert_eq!(crate::lib::readrec(&mut buf, &mut sz, &mut f, false), 0);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn getrec_end_to_end_with_files() {
        fresh_state();
        // ARGV: cmdname + one data file — the real tran::arginit construction
        let dir = std::env::temp_dir();
        let path = dir.join(format!("awk_lib_getrec_{}.txt", std::process::id()));
        std::fs::write(&path, b"r1\nr2\n").unwrap();
        let args = [
            b"awk".to_vec(),
            path.as_os_str().as_encoded_bytes().to_vec(),
        ];
        crate::tran::arginit(args.len(), &args);
        // ARGC = 2: arginit's setsymtab("ARGC", …, ac, NUM, symtab)
        // early-returns the ARGC cell install_specials created (C behavior —
        // existing cells are never updated by setsymtab), so fval is still
        // 0.0; set it like the C main flow would.
        let argc = g::argcloc().clone();
        crate::tran::setfval(&argc, 2.0);
        assert_eq!(g::argc(), 2.0);
        // drive the real g::record/g::recsize pair like run.rs program()
        let n = {
            let mut rec = g::record();
            let mut rsz = g::recsize();
            crate::lib::getrec(&mut rec, &mut rsz, true)
        };
        assert_eq!(n, 1);
        assert_eq!(&dollar0(), b"r1");
        assert_eq!(g::nr(), 1.0);
        assert_eq!(g::fnr(), 1.0);
        assert_eq!(&*g::filename_str(), path.as_os_str().as_encoded_bytes());
        assert!(!*g::donefld());
        assert!(*g::donerec());
        let n = {
            let mut rec = g::record();
            let mut rsz = g::recsize();
            crate::lib::getrec(&mut rec, &mut rsz, true)
        };
        assert_eq!(n, 1);
        assert_eq!(&dollar0(), b"r2");
        assert_eq!(g::nr(), 2.0);
        let n = {
            let mut rec = g::record();
            let mut rsz = g::recsize();
            crate::lib::getrec(&mut rec, &mut rsz, true)
        };
        assert_eq!(n, 0);
        assert!(g::infile().is_none());
        // EOF of the last file: argno advanced past ARGC-1 (C: argno++ on
        // the EOF branch of getrec, lib.c:208) and stays there.
        assert_eq!(*g::argno(), 2);
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn getrec_handles_clvar_argv_entries() {
        // C reference behavior (Mar-2022 fix, commit f3d9187d4e0f):
        // `awk '{ print "[" ARGV[1] "]" }' x=9 file` processes "x=9" as a
        // variable assignment before the first file; setclvar's in-place
        // '=' poke is restored (*e = '=', lib.c:317), so the ARGV[1] cell
        // is left INTACT ("x=9") while x is set to "9" (numeric:
        // is_number marks NUM).
        fresh_state();
        let dir = std::env::temp_dir();
        let path = dir.join(format!("awk_lib_getrec_cl_{}.txt", std::process::id()));
        std::fs::write(&path, b"r1\n").unwrap();
        let args: Vec<BStr> = vec![
            b"awk".to_vec(),
            b"x=9".to_vec(),
            path.as_os_str().as_encoded_bytes().to_vec(),
        ];
        crate::tran::arginit(args.len(), &args);
        let argc = g::argcloc().clone();
        crate::tran::setfval(&argc, 3.0);
        let n = {
            let mut rec = g::record();
            let mut rsz = g::recsize();
            crate::lib::getrec(&mut rec, &mut rsz, true)
        };
        assert_eq!(n, 1);
        assert_eq!(&dollar0(), b"r1");
        // the assignment ran and the ARGV cell is intact (not truncated
        // at '=' — C restores the poke before setclvar returns)
        assert_eq!(&*g::filename_str(), path.as_os_str().as_encoded_bytes());
        // read ARGV[1] through the live ARGV cell (tran.c ARGVcell)
        let st = g::symtab().clone();
        let argv_cell = crate::tran::lookup(b"ARGV", &st).expect("ARGV cell");
        let at = match &argv_cell.borrow().sval {
            Sval::Table(t) => t.clone(),
            _ => panic!("ARGV cell must hold the argv table"),
        };
        let cell = crate::tran::lookup(b"1", &at).expect("argv[1] exists");
        let sv = match &cell.borrow().sval {
            Sval::Str(s) => s.clone(),
            _ => BStr::new(),
        };
        assert_eq!(sv, b"x=9");
        let x = crate::tran::lookup(b"x", &st).expect("x assigned");
        assert_eq!(
            match &x.borrow().sval {
                Sval::Str(s) => s.clone(),
                _ => BStr::new(),
            },
            b"9"
        );
        assert!(crate::types::isnum(&x));
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn getargv_reads_table_replaced_by_delete_argv() {
        // End-to-end model of the C ARGV use-after-free fix (upstream
        // 1ced796, issue #229, merged as 829f525 / testdir/T.argv): awk
        // `delete ARGV` in a BEGIN block frees the ARGV table and installs
        // a fresh one INSIDE the ARGV cell (run.c awkdelete:543-548:
        // freesymtab(x); x->tval &= ~STR; x->tval |= ARR; x->sval =
        // makesymtab(NSYMTAB)).  getargv() therefore must read through the
        // live ARGV *cell* (tran.c ARGVcell), not a cached table handle —
        // the pre-fix C crashed (use-after-free) when the input walk then
        // called getargv, and this exact scenario is T.argv's "delete ARGV"
        // block (delete ARGV; ARGV[0]="awk"; ARGV[1]="/dev/null"; ARGC=2).
        fresh_state();
        crate::tran::arginit(
            4,
            &[
                b"awk".to_vec(),
                b"foo".to_vec(),
                b"bar".to_vec(),
                b"baz".to_vec(),
            ],
        );
        assert_eq!(getargv(1), Some(b"foo".to_vec()));

        // awk `delete ARGV` (whole array): mirror run.rs awkdelete's
        // a[1]==nil branch (run.rs 1017-1022, C run.c:543-548) on the ARGV
        // cell fetched from the main symtab.
        let st = g::symtab().clone();
        let argv_cell = crate::tran::lookup(b"ARGV", &st).expect("ARGV cell");
        crate::tran::freesymtab(&argv_cell);
        let mut xb = argv_cell.borrow_mut();
        xb.tval = Flags((xb.tval.0 & !STR) | crate::types::ARR);
        xb.sval = Sval::Table(crate::tran::makesymtab(crate::types::NSYMTAB as usize));
        drop(xb);

        // the awk program refills the NEW cell table: ARGV[0]="awk",
        // ARGV[1]="/dev/null" (T.argv delete-ARGV block).
        let at = match &argv_cell.borrow().sval {
            Sval::Table(t) => t.clone(),
            _ => panic!("ARGV cell must hold the argv table"),
        };
        crate::tran::setsymtab(Some(b"0"), Some(b"awk"), 0.0, STR, &at);
        crate::tran::setsymtab(Some(b"1"), Some(b"/dev/null"), 0.0, STR, &at);

        // the input walk reads the fresh table through the live cell
        assert_eq!(getargv(0), Some(b"awk".to_vec()));
        assert_eq!(getargv(1), Some(b"/dev/null".to_vec()));
        // "2" existed only in the deleted table (it held "baz"): a read
        // through a stale cached handle would still see it, the cell-
        // following read correctly reports the entry gone.
        assert_eq!(getargv(2), None);
    }

    #[test]
    fn error_messages_reach_stderr() {
        // The message functions print to the process stderr; capture at
        // least that they do not panic on the catalog shapes used by the
        // rest of the crate.
        fresh_state();
        crate::lib::WARNING(b"%s argument out of domain", &[MsgArg::S(b"sqrt".to_vec())]);
        crate::lib::errcheck(f64::NAN, b"sqrt");
        let r = std::panic::catch_unwind(|| {
            crate::lib::FATAL(b"division by zero", &[]);
        });
        assert!(r.is_err());
        // errcheck value pass-through
        assert_eq!(crate::lib::errcheck(2.0, b"sqrt"), 2.0);
    }

    #[test]
    fn eprint_context_bytes_match_c_reference() {
        // Expected strings captured from the reference binary
        // (./awkbuild/a.out) for the same lexer ring contents; C lib.c
        // eprint prints " context is\n\t" + line part + " >>> " + error
        // part + " <<< " (+ "\n" and the drain outside this helper).
        let ring = |s: &[u8]| -> (Vec<u8>, usize) {
            let mut buf = vec![0u8; 300];
            buf[..s.len()].copy_from_slice(s);
            (buf, s.len())
        };
        // probe: 'BEGIN { print x } END {' — one line, no trailing NL
        let (buf, ep) = ring(b"BEGIN { print x } END {");
        let (out, drain) = eprint_context_bytes(&buf, ep);
        assert!(!drain);
        assert_eq!(&out, b" context is\n\tBEGIN { print x } END >>>  { <<< ");
        // probe: 'BEGIN {\n print 1\n' (-f - file, error at the final NL)
        let (buf, ep) = ring(b"BEGIN {\n print 1\n");
        let (out, drain) = eprint_context_bytes(&buf, ep);
        assert!(!drain);
        assert_eq!(&out, b" context is\n\t print 1 >>> \n <<< ");
        // ring content whose last line is "y = 2": the part before the
        // last space ("y =") precedes the >>> marker, " 2" follows it
        let (buf, ep) = ring(b"x = 1 +\ny = 2");
        let (out, _) = eprint_context_bytes(&buf, ep);
        assert_eq!(&out, b" context is\n\ty = >>>  2 <<< ");
        // last line without separators: q ends before p, the whole line is
        // the error part (" >>> " then " print1")
        let (buf, ep) = ring(b"BEGIN {\n print1");
        let (out, _) = eprint_context_bytes(&buf, ep);
        assert_eq!(&out, b" context is\n\t >>>  print1 <<< ");
        // interior NUL bytes in the ring are skipped by the putc loops;
        // the NUL also stops the p back-scan (C: *p != '\0'), so p sits
        // past it and the 'a' is not part of the context
        let (buf, ep) = ring(b"a\0b");
        let (out, _) = eprint_context_bytes(&buf, ep);
        assert_eq!(&out, b" context is\n\t >>> b <<< ");
        // full-ring cursor (ep == 300, one-past-end): the p/q walks stay
        // in bounds; byte-at-cursor is 0 in our model → no drain.  The
        // context starts after the '\n' at index 2, and the line part is
        // empty (q ran to the newline): " >>> cxxx…x <<< "
        let mut big = vec![0u8; 300];
        big[..4].copy_from_slice(b"ab\nc");
        big[4..].fill(b'x');
        let (out, drain) = eprint_context_bytes(&big, 300);
        assert!(!drain);
        assert_eq!(out.len(), 13 + 5 + 297 + 5);
        assert!(out.starts_with(b" context is\n\t >>> c"));
        assert!(out.ends_with(b"x <<< "));
    }
}
