//! main.rs — the awk driver (C file `main.c`, 257 lines, at commit
//! 8fd1d697664f780b8adac60cb236d2f08f546f9b "version 20220530"), ported
//! per the CHORUS plan §4/§8/§9/§10/§13.
//!
//! Module map (C function → Rust item):
//!
//! | C (main.c:line) | Rust | notes |
//! |---|---|---|
//! | `version` (25) | `g::version` (plan §4: owner g) | `"version 20260426"` |
//! | `main` (114) | `pub fn awk_main(args: Vec<String>) -> i32` | renamed per plan §14.1 (the bin target calls it); the C `main(int, char**)` argv arrives as `Vec<String>` |
//! | `fpecatch` (58) | — | **not ported** (plan §8: x86-64 glibc masks FP exceptions, so no SIGFPE can arise from awk arithmetic; no behavioral delta) |
//! | `setfs` (92) | `fn setfs` (private) | C static: the `-F` `t`→`\t` wart |
//! | `getarg` (101) | `fn getarg` (private) | C static: option-argument extraction (`-fsomething` / `-f something`) |
//! | `pgetc` (243) | `pub fn pgetc() -> i32` | lex.rs `input()` consumes it (maps -1 → 0) |
//! | `cursource` (266) | `pub fn cursource() -> Option<BStr>` | read by lib.rs SYNTAX/error while `compile_time == Compiling` |
//! | `dbg`/`safe`/`srand_seed`/`cmdname`/`compile_time`/`lexprog` (39-45, 52) | `g` accessors | plan §4 |
//! | `pfile`/`maxpfile`/`npfile`/`curpfile`/`yyin` (47-50, 42) | module-private thread-locals | plan §4: private statics of module `main` (awk.h's `extern FILE *yyin`); `yyin` is `Option<Rc<RefCell<AwkFile>>>` |
//!
//! # The panic boundary (plan §8)
//!
//! C's `exit(2)` (FATAL), `exit(1)` (usage), `exit(0)` (-d debug exit) and
//! `return errorflag` all funnel through [`awk_main`]'s single
//! `catch_unwind`: FATAL panics with `Awexit::Fatal` (message already
//! printed by lib.rs FATAL) → exit code 2; an awk `exit` escaping the
//! program machinery (`Awexit::ExitCode`) → `errorflag`; any other panic
//! (translator bug) → its message to stderr (default-hook style) + exit
//! code 2 (C aborts in the analogous case).
//!
//! The panic hook installed first in [`awk_main`] suppresses the default
//! "thread 'main' panicked" report exactly when the payload is
//! [`Awexit`] — FATAL prints its own `{cmdname}: {msg}` line before
//! panicking and awk `exit` is silent by design.  All other panics print
//! a default-style report.
//!
//! # Stdout plumbing
//!
//! C prints (`printf("awk %s\n", version)`, main.c:150/193) go to glibc
//! stdout and are flushed by `exit()`/return from main.  Here every such
//! print is written to the canonical stdout [`AwkFile`] that run.rs owns
//! ([`crate::run::stdout_stream`]) with its glibc-identical buffering,
//! and [`awk_main`] flushes that stream on every exit path via
//! [`crate::run::fflush_stdout_global`] (the same flush lib.rs FATAL/
//! WARNING do — C `fflush(stdout)`) before returning the code to the bin
//! target, which calls `std::process::exit` (destructors never run).

use std::cell::RefCell;
use std::rc::Rc;

use crate::awfile::AwkFile;
use crate::g::{self, CompileTime};
use crate::types::cmsg::{MsgArg, format_msg};
use crate::types::{Awexit, BStr, cstr_eq};

// ---------------------------------------------------------------------------
// module-private statics of main.c (plan §4: pfile/npfile/curpfile/maxpfile/
// yyin stay in module main) — the lex.rs `lstatic!`/lib.rs `lglobal!`/b.rs
// `bglobal!` private accessor idiom.
// ---------------------------------------------------------------------------

/// Private `awk_global!`-style macro: same lazy per-thread state, private
/// accessor fn (lib.rs `lglobal!` precedent).
macro_rules! mglobal {
    ($tls:ident, $name:ident : $ty:ty = $init:expr) => {
        ::std::thread_local! {
            static $tls: ::std::cell::RefCell<Option<&'static ::std::cell::RefCell<$ty>>> =
                ::std::cell::RefCell::new(None);
        }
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

// C `static char **pfile; static size_t maxpfile; static size_t npfile;
// static size_t curpfile;` (main.c:47-50) — the program filenames from
// `-f`, the count, and the cursor.  C grows pfile by 20 entries on demand
// (main.c:171-176); Vec grows itself, so maxpfile is kept only to mirror
// the C growth decision (the FATAL on realloc failure is unreachable).
mglobal!(M_PFILE_TLS, pfile: Vec<BStr> = Vec::new());
mglobal!(M_MAXPFILE_TLS, maxpfile: usize = 0);
mglobal!(M_NPFILE_TLS, npfile: usize = 0);
mglobal!(M_CURPFILE_TLS, curpfile: usize = 0);

// C `FILE *yyin` (main.c:42, awk.h; owner main per plan §4) — the current
// `-f` program stream.  None plays C's NULL ("no open program file").
// `-f -` binds the *shared* process-stdin stream (run.rs stdin_stream),
// exactly as C sets `yyin = stdin`: the parse consumes the same stdin
// FILE position that the later data input reads from.
mglobal!(M_YYIN_TLS, yyin: Option<Rc<RefCell<AwkFile>>> = None);

// ---------------------------------------------------------------------------
// awk_main — C main() (main.c:114-241)
// ---------------------------------------------------------------------------

/// C `main` under its C name (coverage anchor): identical to [`awk_main`].
/// The bin target uses [`awk_main`]; this delegate exists so the C symbol
/// name is present in the mirror.
#[allow(non_snake_case)]
pub fn main(args: Vec<Vec<u8>>) -> i32 {
    awk_main(args)
}

/// C `static noreturn void fpecatch(int n)` (main.c:58-103): the SIGFPE
/// signal handler.  Ported for completeness; NOT registered (plan §8:
/// x86-64 glibc masks FP exceptions, so C awk's handler can never fire
/// either; registering signal handlers would add unsafe with no behavioral
/// delta).  The SA_SIGINFO variant's code-to-message mapping is compiled
/// out with the plain message in C when SA_SIGINFO is undefined.  Head C
/// (commit d11704b3, the May-3-2024 g++ warning cleanup) rewrote that
/// mapping from a designated-initializer `emsg[]` array into an explicit
/// `switch (si->si_code)`; the FPE_* correspondence is unchanged
/// (FPE_INTDIV -> "Integer divide by zero", ..., FPE_FLTSUB -> "Subscript
/// out of range"; si_code 0 and default -> "Unknown error"), so the
/// mirror's plain FATAL stays faithful.
#[allow(non_snake_case)]
pub fn fpecatch(_n: i32) -> ! {
    crate::lib::FATAL(b"floating point exception", &[]);
}

/// C `int main(int argc, char *argv[])` (main.c:114-241), renamed per plan
/// §14.1 — the bin target calls `awk::main::awk_main(args)` and
/// `std::process::exit`s the code.
///
/// Flow (C line refs in the body): install the panic hook, then run the
/// whole driver under `catch_unwind`; the match converts the panic payload
/// to C's exit code (§8).  The canonical stdout stream is flushed on every
/// return path (C flushes stdio at exit).
pub fn awk_main(args: Vec<Vec<u8>>) -> i32 {
    // Panic hook FIRST — before anything can FATAL.  lib.rs FATAL prints
    // `{cmdname}: {msg}` + context itself and then panics `Awexit::Fatal`;
    // awk `exit` (Awexit::ExitCode) is silent.  Suppress the default
    // "thread 'main' panicked" report for those two payloads; print a
    // default-style report for any other (translator-bug) panic so its
    // message is not lost.
    std::panic::set_hook(Box::new(|info| {
        if info.payload().downcast_ref::<Awexit>().is_some() {
            return;
        }
        let msg = panic_message(info.payload());
        match info.location() {
            // Default hook shape: `thread 'main' panicked at SRC:LINE:COL:\nMSG`
            Some(loc) => eprintln!("thread 'main' panicked at {}:\n{}", loc, msg),
            None => eprintln!("thread 'main' panicked:\n{}", msg),
        }
    }));

    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| awk_main_inner(args)));
    match result {
        Ok(code) => {
            // C returns from main → exit() flushes stdio.
            crate::run::fflush_stdout_global();
            code
        }
        Err(payload) => {
            // FATAL already flushed stdout before printing (lib.rs), but
            // C exit() flushes again — mirror that for the other payloads.
            crate::run::fflush_stdout_global();
            if let Some(exit) = payload.downcast_ref::<Awexit>() {
                match exit {
                    // C lib.c:649 exit(2) after FATAL.
                    Awexit::Fatal => 2,
                    // An awk `exit` escaping to here means run.rs's
                    // program() catch never ran (it always does for a
                    // parsed program).  Mirror C: jump()'s EXIT case stored
                    // the code in errorflag before the longjmp.
                    Awexit::ExitCode => *g::errorflag(),
                }
            } else {
                // Non-awk panic: the hook above printed the message; C
                // aborts here (main.c FATAL-with-dbg>1), so exit 2.
                2
            }
        }
    }
}

/// The driver body (panics are caught by [`awk_main`]).
fn awk_main_inner(args: Vec<Vec<u8>>) -> i32 {
    // argv cells (C `char *argv[]`): args are byte strings.  `base`/`argc`
    // model C's pointer shifts: the current argument list is always
    // `argv[base .. base+argc]`, and each processed option does
    // `argc--; base++` exactly like C.
    let argv = args;
    let mut base = 0usize; // C: char **argv
    let mut argc = argv.len(); // C: int argc

    // Reset the C file-scope initializers main.c declares (39-45, 52) and
    // the globals main's flow writes before reading (errorflag, winner), so
    // repeated in-process awk_main calls behave like fresh C processes.
    // (The thread-locals default to these values on a new thread.)
    *g::dbg() = 0;
    *g::safe() = false;
    *g::csv() = false; // C main.c:52 `bool CSV = false`
    *g::awk_mb_cur_max() = 1; // C main.c:56 `size_t awk_mb_cur_max = 1`
    *g::compile_time() = CompileTime::ErrorPrinting;
    *g::errorflag() = 0;
    *g::winner() = None;

    // C main.c:119-120: setlocale(LC_CTYPE, "") — ctype classification
    // follows the environment locale from here on.  LC_NUMERIC needs no
    // Rust action: it is pinned to "C" by the process environment (plan
    // §10), so strtod/float formatting stay locale-independent.
    crate::types::cenv::setlocale_ctype();

    // C main.c:121: awk_mb_cur_max = MB_CUR_MAX — capture the live
    // locale's max multibyte char size ONCE at startup (the u8_* /
    // %c / nawk_convert gates read this global, never the macro).
    *g::awk_mb_cur_max() = crate::types::cenv::mb_cur_max();

    // C main.c:122: cmdname = argv[0] — the prefix of every error message.
    *g::cmdname() = argv[0].clone();

    // C main.c:123-128: no arguments at all → usage on stderr, exit(1).
    if argc == 1 {
        let msg = format_msg(
            b"usage: %s [-F fs | --csv] [-v var=value] [-f progfile | 'prog'] [file ...]\n",
            &[MsgArg::S(argv[0].clone())],
        );
        use std::io::Write;
        let mut err = std::io::stderr();
        let _ = err.write_all(&msg);
        return 1; // C main.c:127: exit(1)
    }

    // fpecatch (main.c:129-139) is not ported (plan §8): the SIGFPE handler
    // exists for exotic environments; default x86-64 glibc keeps FP
    // exceptions masked so no behavioral delta exists for any input.

    // C main.c:143-144: set and keep track of the random seed.
    *g::srand_seed() = 1.0;
    crate::types::cenv::srandom(1);

    // C main.c:146-147: yyin = NULL; symtab = makesymtab(NSYMTAB/NSYMTAB).
    // Reset the source-file state to C's process-entry values so repeated
    // in-process calls behave like fresh C main() runs; the symtab must
    // exist BEFORE the option loop (`-v` assignments insert into it).
    // (The C call passes the constant expression NSYMTAB/NSYMTAB = 1.)
    *yyin() = None;
    *curpfile() = 0;
    *g::lexprog() = None;
    *g::lexprog_pos() = 0;
    *g::symtab() = crate::tran::makesymtab(1);

    // C main.c:148-201: the option loop.  The `-F` separator text is only
    // remembered here (fs) and applied after yyparse (main.c:232-233);
    // `-v` assignments are applied NOW via setclvar, like C.
    let mut fs: Option<BStr> = None; // C: const char *fs = NULL
    while argc > 1 {
        let opt: &Vec<u8> = &argv[base + 1];
        // C: argv[1][0] == '-' && argv[1][1] != '\0'
        if opt.len() < 2 || opt[0] != b'-' {
            break;
        }
        if cstr_eq(opt, b"-version") || cstr_eq(opt, b"--version") {
            // C main.c:149-152
            print_version();
            return 0;
        }
        if cstr_eq(opt, b"--") {
            // C main.c:153-157: explicit end of options
            argc -= 1;
            base += 1;
            break;
        }
        if cstr_eq(opt, b"--csv") {
            // C main.c:158-162: turn on csv input processing.  Only the
            // exact "--csv" spelling matches here — "-csv" / "-c…" fall
            // through to the unknown-option path below, exactly like C.
            // Commit 08fa2b8 REMOVED the per-occurrence `if (fs)
            // WARNING(...)` (old C main.c:160-161, added in a964213): a
            // single post-loop check now covers -F/--csv/-v FS in any
            // order (see after the loop below).
            *g::csv() = true;
            argc -= 1;
            base += 1;
            continue;
        }
        match opt[1] {
            b's' => {
                // C main.c:165-168: only "-safe" (spelled out) sets safe;
                // a bare "-s" or any other -s… is silently ignored.
                if cstr_eq(opt, b"-safe") {
                    *g::safe() = true;
                }
            }
            b'f' => {
                // C main.c:169-178: next argument is a program filename.
                let fn_ = getarg(&argv, &mut base, &mut argc, b"no program filename");
                add_pfile(fn_);
            }
            b'F' => {
                // C main.c:179-181: set field separator (applied later).
                // Commit 08fa2b8 REMOVED the `if (CSV) WARNING(...)` that
                // a964213 added here (old C main.c:183-184): the single
                // post-loop check after the option loop covers it now.
                let sep = getarg(&argv, &mut base, &mut argc, b"no field separator");
                fs = Some(setfs(&sep));
            }
            b'v' => {
                // C main.c:182-188: -v a=1 — done NOW, one -v per variable.
                let vn = getarg(&argv, &mut base, &mut argc, b"no variable name");
                if crate::lib::isclvar(&vn) {
                    crate::lib::setclvar(&vn);
                } else {
                    crate::lib::FATAL(b"invalid -v option argument: %s", &[MsgArg::S(vn)]);
                }
            }
            b'd' => {
                // C main.c:189-194: dbg = atoi(&argv[1][2]); 0 → 1.
                *g::dbg() = c_atoi(&opt[2..]);
                if *g::dbg() == 0 {
                    *g::dbg() = 1;
                }
                print_version();
            }
            _ => {
                // C main.c:195-197
                crate::lib::WARNING(b"unknown option %s ignored", &[MsgArg::S(opt.clone())]);
            }
        }
        argc -= 1; // C main.c:199-200
        base += 1;
    }
    // C main.c:203-204 (commit 08fa2b8, "Fix inconsistent handling of
    // --csv and FS set via -v"): the per-arm WARNINGs are gone; one
    // post-loop check fires when CSV is in effect AND the field separator
    // was set — via -F (the local fs) or via `-v FS=...` (setclvar already
    // inserted "FS" into symtab; lookup is a pure existence test and does
    // not create the cell; syminit has not run yet).  compile_time is
    // still ErrorPrinting here, so the WARNING carries no record/source
    // context, exactly like the removed arms.
    if *g::csv() && (fs.is_some() || crate::tran::lookup(b"FS", &g::symtab()).is_some()) {
        crate::lib::WARNING(b"danger: don't set FS when --csv is in effect", &[]);
    }

    // C main.c:206: argv[1] (from the current base) is now the first
    // non-option argument.

    // C main.c:207-217: without -f, the first argument is the program.
    if *npfile() == 0 {
        if argc <= 1 {
            if *g::dbg() != 0 {
                return 0; // C main.c:209-210: if (dbg) exit(0)
            }
            crate::lib::FATAL(b"no program given", &[]); // C main.c:211
        }
        // C main.c:214-216: lexprog = argv[1]; argc--; argv++;
        // (lex.rs input() reads the bytes via the g::lexprog_pos cursor.)
        *g::lexprog() = Some(argv[base + 1].clone());
        *g::lexprog_pos() = 0;
        argc -= 1;
        base += 1;
    }

    // C main.c:218: recinit(recsize).  (recsize is g::recsize; recinit
    // re-pairs it.  The value must be copied out of the RefCell first —
    // recinit itself writes *g::recsize().)
    let recsize = *g::recsize();
    crate::lib::recinit(recsize);
    crate::tran::syminit();
    *g::compile_time() = CompileTime::Compiling;

    // C main.c:221-223: argv[0] = cmdname puts the program name at the
    // front of the arglist (C overwrites the argv[0] pointer, which may
    // hold a consumed option string; the cells argv[1..argc) — the data
    // files — are untouched).  Rebuild that vector: av[0] = cmdname,
    // av[1..] = argv[base+1 .. base+argc].
    let cmdname = g::cmdname().clone(); // RefMut guard ends here
    let mut av: Vec<Vec<u8>> = Vec::with_capacity(argc);
    av.push(cmdname);
    av.extend(argv[base + 1..base + argc].iter().cloned());
    crate::tran::arginit(argc, &av);

    // C main.c:224-225: if (!safe) envinit(environ)
    if !*g::safe() {
        crate::tran::envinit();
    }

    crate::awkgram::yyparse(); // C main.c:226

    // C main.c:232-233: if (fs) *FS = qstring(fs, '\0') — the -F field
    // separator, escape-processed, is applied only now so that a `-F`
    // before the program takes effect after parsing (the parse used the
    // default FS).
    if let Some(fs) = fs {
        let q = crate::tran::qstring(&fs, 0);
        g::set_fs(&q);
    }

    // C main.c:234-239
    let errorflag = *g::errorflag(); // value copy; guard ends here
    if errorflag == 0 {
        *g::compile_time() = CompileTime::Running;
        // C main.c:237: run(winner).  winner is a global Node* set by the
        // grammar's `program: pas` action whenever errorflag == 0 (even an
        // empty program reduces to a PROGRAM node), so it is Some here;
        // C's run(NULL) fallback (stdinit + execute(NULL) → True +
        // closeall) can therefore not be reached and is skipped.
        let w = g::winner().clone();
        if let Some(w) = w {
            crate::run::run(w);
        }
    } else {
        crate::lib::bracecheck(); // C main.c:239
    }
    *g::errorflag() // C main.c:240: return(errorflag)
}

// ---------------------------------------------------------------------------
// option helpers (main.c:92-112) — C statics
// ---------------------------------------------------------------------------

/// C `static const char *setfs(char *p)` (main.c:92-99): the `-F` wart —
/// a lone `t` means a tab (`p[0] == 't' && p[1] == '\0'` → `"\t"`).
fn setfs(p: &[u8]) -> BStr {
    if p == b"t" {
        b"\t".to_vec()
    } else {
        p.to_vec()
    }
}

/// C `static char *getarg(int *argc, char ***argv, const char *msg)`
/// (main.c:101-112): the argument of the option at `argv[base+1]` — the
/// attached form (`-fsomething` → bytes 2.. of the option cell) or the
/// separate form (`-f something` → the next cell, consumed; FATAL `msg`
/// when none remains).
///
/// Returns a byte copy: C hands out pointers into argv, and no caller can
/// observe later mutation of the original cells — consumed options never
/// re-enter the argument list (they sit before the current base, which
/// main.c:221 overwrites with cmdname).
fn getarg(argv: &[Vec<u8>], base: &mut usize, argc: &mut usize, msg: &[u8]) -> BStr {
    let opt = &argv[*base + 1]; // the option cell itself ("-f"/"-F"/"-v")
    if opt.len() > 2 {
        // C main.c:104-105: argv[1][2] != '\0' — arg is -fsomething
        opt[2..].to_vec()
    } else {
        // C main.c:106-111: arg is -f something
        *argc -= 1;
        *base += 1;
        if *argc <= 1 {
            crate::lib::FATAL(b"%s", &[MsgArg::S(msg.to_vec())]); // C: FATAL("%s", msg)
        }
        argv[*base + 1].clone()
    }
}

/// C `pfile[npfile++] = fn` with the growth rule (main.c:171-177).  The C
/// `realloc`-failure FATAL `"error allocating space for -f options"` is
/// unreachable: Vec growth aborts on allocation failure in Rust.
fn add_pfile(fn_: BStr) {
    let mut pf = pfile();
    if pf.len() >= *maxpfile() {
        *maxpfile() += 20; // C main.c:172
    }
    pf.push(fn_);
    *npfile() = pf.len();
}

/// C `printf("awk %s\n", version)` (main.c:150, 193) — written to the
/// canonical stdout [`AwkFile`] run.rs owns, so buffering and flush order
/// match glibc's stdout; [`awk_main`] flushes it on every exit path.
fn print_version() {
    let out = crate::run::stdout_stream();
    let mut b: BStr = b"awk ".to_vec();
    b.extend_from_slice(g::version);
    b.push(b'\n');
    out.borrow_mut().write(&b);
}

/// C `atoi(3)` over a byte string (only ever used for the `-d` debug
/// level, main.c:190: `atoi(&argv[1][2])`): optional whitespace, optional
/// sign, decimal digits; the scan stops at the first other byte.  Integer
/// overflow is out of contract in C too (UB); the accumulator saturates
/// at i64 before narrowing, so sane inputs (short digit runs) match glibc.
fn c_atoi(s: &[u8]) -> i32 {
    let mut i = 0usize;
    while i < s.len() && crate::types::cenv::isspace(s[i]) {
        i += 1;
    }
    let mut neg = false;
    if i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        neg = s[i] == b'-';
        i += 1;
    }
    let mut v: i64 = 0;
    while i < s.len() && s[i].is_ascii_digit() {
        v = v.saturating_mul(10).saturating_add(i64::from(s[i] - b'0'));
        i += 1;
    }
    (if neg { v.saturating_neg() } else { v }) as i32
}

/// The payload of a non-awk panic, rendered the way the default hook
/// prints it (`&str` / `String` payloads verbatim).
fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(s) = payload.downcast_ref::<&str>() {
        (*s).to_string()
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s.clone()
    } else {
        "Box<dyn Any>".to_string()
    }
}

// ---------------------------------------------------------------------------
// program-source input (main.c:243-272)
// ---------------------------------------------------------------------------

/// C `int pgetc(void)` (main.c:243-264): the next byte of the awk program
/// being compiled — reads the current `-f` file one byte at a time, opens
/// the next one at EOF, and returns -1 (EOF) once every `-f` file is
/// exhausted.  lex.rs `input()` maps that -1 to its own 0-at-EOF.
///
/// `-f -` binds the shared process-stdin stream (run.rs `stdin_stream`),
/// which is exactly C's `yyin = stdin`: the stdin FILE position consumed
/// here is the position the later data input continues from.
pub fn pgetc() -> i32 {
    loop {
        if yyin().is_none() {
            // C main.c:248-256: no open file — open the next one
            if *curpfile() >= *npfile() {
                return -1; // C main.c:250: EOF
            }
            let name: BStr = pfile()[*curpfile()].clone();
            let stream = if cstr_eq(&name, b"-") {
                crate::run::stdin_stream() // C main.c:251-252: yyin = stdin
            } else {
                match AwkFile::open_read(&name) {
                    Some(f) => f,
                    None => crate::lib::FATAL(b"can't open file %s", &[MsgArg::S(name)]),
                }
            };
            *yyin() = Some(stream);
            *g::lineno() = 1; // C main.c:255 — reset the source line count
        }
        let c = yyin().as_ref().unwrap().borrow_mut().getc();
        if c != -1 {
            return c; // C main.c:257-258
        }
        // C main.c:259-263: EOF on this file — close it (unless it is the
        // stdin stream, which C keeps open for later data input) and move
        // to the next -f file.  Dropping our Rc closes a regular file; the
        // canonical stdin AwkFile is owned by run.rs (like C's stdin FILE
        // outlives yyin), so the stdin case needs no special-casing.
        *yyin() = None;
        *curpfile() += 1;
    }
}

/// C `char *cursource(void)` (main.c:266-272): the name of the `-f` file
/// currently being read — the previous one once the last has hit EOF —
/// or None when the program did not come from `-f` files.  Read by lib.rs
/// SYNTAX/error while `compile_time == Compiling` (" source file %s").
pub fn cursource() -> Option<BStr> {
    let np = *npfile();
    if np == 0 {
        return None; // C main.c:271
    }
    let cp = *curpfile();
    let idx = if cp < np { cp } else { cp - 1 }; // C main.c:269
    Some(pfile()[idx].clone())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Return the module-private pfile state to C's process-entry values.
    fn reset_pfiles() {
        pfile().clear();
        *maxpfile() = 0;
        *npfile() = 0;
        *curpfile() = 0;
        *yyin() = None;
    }

    #[test]
    fn setfs_tab_wart() {
        // C main.c:92-99: setfs("t") = "\t", everything else verbatim.
        assert_eq!(setfs(b"t"), b"\t");
        assert_eq!(setfs(b"tab"), b"tab");
        assert_eq!(setfs(b":"), b":");
        assert_eq!(setfs(b""), b"");
        assert_eq!(setfs(b"t "), b"t ");
    }

    #[test]
    fn c_atoi_matches_glibc() {
        // main.c:190 atoi(&argv[1][2]) — decimal scan with ws/sign prefix.
        assert_eq!(c_atoi(b""), 0);
        assert_eq!(c_atoi(b"0"), 0);
        assert_eq!(c_atoi(b"3"), 3);
        assert_eq!(c_atoi(b"-2"), -2);
        assert_eq!(c_atoi(b"+7"), 7);
        assert_eq!(c_atoi(b" 12"), 12); // atoi skips leading whitespace
        assert_eq!(c_atoi(b"\t9"), 9);
        assert_eq!(c_atoi(b"x"), 0); // no digits → 0
        assert_eq!(c_atoi(b"3x"), 3); // scan stops at the first non-digit
        assert_eq!(c_atoi(b"007"), 7);
        assert_eq!(c_atoi(b"-d"), 0); // '-' then non-digit → 0
    }

    #[test]
    fn getarg_attached_and_separate() {
        // C main.c:104-105: "-fsomething" — bytes 2.. of the option cell.
        let argv = vec![b"awk".to_vec(), b"-fprog".to_vec()];
        let mut base = 0usize;
        let mut argc = 2usize;
        assert_eq!(
            getarg(&argv, &mut base, &mut argc, b"no program filename"),
            b"prog"
        );
        assert_eq!((base, argc), (0, 2), "attached form does not shift argv");

        // C main.c:106-111: "-f something" consumes the next cell.
        let argv = vec![b"awk".to_vec(), b"-f".to_vec(), b"prog".to_vec()];
        let mut base = 0usize;
        let mut argc = 3usize;
        assert_eq!(
            getarg(&argv, &mut base, &mut argc, b"no program filename"),
            b"prog"
        );
        assert_eq!((base, argc), (1, 2), "separate form consumes one cell");
    }

    #[test]
    fn getarg_without_argument_fatals() {
        // C main.c:108-109: argc <= 1 after the shift → FATAL(msg).
        let argv = vec![b"awk".to_vec(), b"-f".to_vec()];
        let mut base = 0usize;
        let mut argc = 2usize;
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            getarg(&argv, &mut base, &mut argc, b"no program filename")
        }));
        assert!(r.is_err());
        assert_eq!(
            r.unwrap_err().downcast_ref::<Awexit>(),
            Some(&Awexit::Fatal),
            "getarg's missing-argument path is a FATAL (panic Awexit::Fatal)"
        );
        assert_eq!((base, argc), (1, 1), "C shifts before the FATAL check");
    }

    #[test]
    fn pgetc_reads_files_then_eof() {
        reset_pfiles();
        let dir = std::env::temp_dir().join(format!("chorus-main-pgetc-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p1 = dir.join("p1.awk");
        let p2 = dir.join("p2.awk");
        std::fs::write(&p1, b"hello ").unwrap();
        std::fs::write(&p2, b"world\n").unwrap();
        let n1 = p1.as_os_str().as_encoded_bytes().to_vec();
        let n2 = p2.as_os_str().as_encoded_bytes().to_vec();

        pfile().extend([n1.clone(), n2.clone()]);
        *npfile() = 2;
        *curpfile() = 0;
        // C main.c:255: opening a -f file resets the source lineno.
        *g::lineno() = 99;
        let mut got: Vec<u8> = Vec::new();
        loop {
            let c = pgetc();
            if c == -1 {
                break;
            }
            got.push(c as u8);
        }
        assert_eq!(got, b"hello world\n");
        assert_eq!(*g::lineno(), 1, "lineno reset when the file opened");
        assert_eq!(*curpfile(), 2, "EOF advanced past the last file");
        assert_eq!(
            cursource().as_deref(),
            Some(n2.as_slice()),
            "after the last file hits EOF, cursource names it (main.c:269)"
        );
        // pgetc stays at EOF (C: curpfile >= npfile → EOF).
        assert_eq!(pgetc(), -1);
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn cursource_without_pfiles_is_none() {
        reset_pfiles();
        assert_eq!(cursource(), None); // C main.c:270-271: npfile == 0
    }

    #[test]
    fn pgetc_missing_file_fatals() {
        reset_pfiles();
        pfile().push(b"/nonexistent/chorus-no-such-program.awk".to_vec());
        *npfile() = 1;
        let r = std::panic::catch_unwind(pgetc);
        assert!(r.is_err());
        // C main.c:253-254: FATAL("can't open file %s", ...) → exit 2 payload.
        assert_eq!(
            r.unwrap_err().downcast_ref::<Awexit>(),
            Some(&Awexit::Fatal)
        );
    }

    #[test]
    fn add_pfile_grows_in_twenty_entry_steps() {
        reset_pfiles();
        for i in 0..25 {
            add_pfile(format!("f{}", i).into_bytes());
        }
        assert_eq!(*npfile(), 25);
        assert_eq!(pfile().len(), 25);
        // C main.c:171-172: maxpfile += 20 on demand (0 → 20 → 40).
        assert_eq!(*maxpfile(), 40);
    }

    #[test]
    fn awk_main_exit_codes_without_parsing() {
        // Paths that complete before yyparse (which needs awkgram.rs/run.rs):
        //   usage (main.c:127) → 1; --version (main.c:150) → 0;
        //   -d with no program (main.c:209-210) → 0;
        //   FATALs (Awexit::Fatal at the awk_main boundary) → 2.
        assert_eq!(awk_main(vec![b"awk".to_vec()]), 1);
        assert_eq!(
            awk_main(vec![b"awk".to_vec(), b"--version".to_vec()]),
            0
        );
        assert_eq!(awk_main(vec![b"awk".to_vec(), b"-version".to_vec()]), 0);
        assert_eq!(awk_main(vec![b"awk".to_vec(), b"-d".to_vec()]), 0);
        assert_eq!(awk_main(vec![b"awk".to_vec(), b"-d3".to_vec()]), 0);
        assert_eq!(awk_main(vec![b"awk".to_vec(), b"-x".to_vec()]), 2);
        // --csv is consumed like every other option (main.c:158-163):
        // alone it leaves no program → FATAL 2; before --version the
        // version still prints and exits 0.
        assert_eq!(awk_main(vec![b"awk".to_vec(), b"--csv".to_vec()]), 2);
        assert_eq!(
            awk_main(vec![
                b"awk".to_vec(),
                b"--csv".to_vec(),
                b"--version".to_vec()
            ]),
            0
        );
        // "-csv" (one dash) is NOT the --csv option: it hits the
        // unknown-option warning and then "no program given" → 2
        assert_eq!(awk_main(vec![b"awk".to_vec(), b"-csv".to_vec()]), 2);
        assert_eq!(
            awk_main(vec![
                b"awk".to_vec(),
                b"-v".to_vec(),
                b"nope".to_vec(),
                b"BEGIN{}".to_vec()
            ]),
            2
        );
        assert_eq!(awk_main(vec![b"awk".to_vec(), b"--".to_vec()]), 2);
        assert_eq!(awk_main(vec![b"awk".to_vec(), b"-f".to_vec()]), 2);
        assert_eq!(awk_main(vec![b"awk".to_vec(), b"-F".to_vec()]), 2);
    }
}
