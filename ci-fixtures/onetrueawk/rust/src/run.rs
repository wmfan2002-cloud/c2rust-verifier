//! run.rs — the interpreter: statement execution, function calls, builtins,
//! printf machinery, and the I/O file table of the One True AWK mirror
//! (C file `run.c`, 2635 lines, at commit 0a497bc5 "Merge branch 'csv' into
//! staging" — the utf-8/CSV merge), ported per the CHORUS plan
//! §2.3/§2.4/§4/§5/§8/§9/§12.1/§13/§14.1.
//!
//! Module map (C function → Rust item; names kept verbatim; C line numbers
//! anchor the 0a497bc5 run.c):
//!
//! | C (run.c:line) | Rust | notes |
//! |---|---|---|
//! | `adjbuf` (103) | `pub fn adjbuf` | §5 buffer grower, shared with lib/b/lex |
//! | `run` (137) | `pub fn run(a: Node)` | stdinit + execute + closeall |
//! | `execute` (145) | `pub fn execute(u: Option<Node>) -> Cell` | the dispatch loop |
//! | `program` (182) | `pub fn program(args: &[Slot], n: i32) -> Cell` | BEGIN/body/END + catch_unwind (§8) |
//! | `call` (229) / `copycell` (328) / `arg` (347) | `pub fn call` etc. | frames (plan §2.4) |
//! | `jump` (358) | `pub fn jump` | break/continue/next/nextfile/return/exit |
//! | `awkgetline` (402) | `pub fn awkgetline` | |
//! | `getnf` (467) | `pub fn getnf` | |
//! | `makearraystring` (474) | `fn makearraystring` | C static → private |
//! | `array` (511) / `awkdelete` (534) / `intest` (558) | `pub fn` same | |
//! | `u8_isutf` (602) / `u8_rune` (629) / `u8_nextlen` (662) / `u8_strlen` (673) | `pub fn` same | the utf-8 sequence core (run.c:602-724); tail-slice inputs — the empty tail is the C string's implicit NUL |
//! | `u8_char2byte` (695) / `u8_byte2char` (710) | `pub fn` same | utf-8 char ⇄ byte offsets |
//! | `runetochar` (758) | `pub fn runetochar(c: i32) -> Vec<u8>` | Plan-9-style utf-8 encode |
//! | `has_utf8` (1062) | `pub fn has_utf8(s: &[u8]) -> bool` | |
//! | `wide_char_to_byte_str` (2599) | `pub fn wide_char_to_byte_str(rune: i32) -> Option<(usize, [u8; 4])>` | C static → pub (the %c printf consumer needs (bytes, len)) |
//! | `matchop` (796) | `pub fn matchop` | MATCHFCN converts byte match offsets to utf-8 character offsets |
//! | `boolop` (850) / `relop` (882) | `pub fn` same | NaN-aware relop (raw-fval isnan flags) |
//! | `tfree` (923) / `gettemp` (935) | private + `pub fn tempfree` | temp pool (plan §1.4) |
//! | `indirect` (953) / `substr` (975) / `sindex` (1028) | `pub fn` same | utf-8 character addressing |
//! | `format` (1076) / `awksprintf` (1388) / `awkprintf` (1408) | `pub fn` same | §12.1 driver; manual utf-8 %s/%c render paths |
//! | `arith` (1442) / `ipow` (1498) / `incrdecr` (1511) / `assign` (1531) / `cat` (1596) | `pub fn` same | |
//! | `pastat` (1625) / `dopa2` (1641) / `split` (1664) | `pub fn` same | split: + --csv branch, per-utf-8-seq ""-FS |
//! | `condexpr` (1849) / `ifstat` (1864) / `whilestat` (1879) / `dostat` (1899) / `forstat` (1917) / `instat` (1940) | `pub fn` same | |
//! | `nawk_convert` (1972) / `nawk_toupper` (2045) / `nawk_tolower` (2050) | private fns (C statics) | wide-char case conversion |
//! | `bltin` (2057) | `pub fn bltin` | builtin dispatch by a[0] code |
//! | `printstat` (2177) / `nullproc` (2203) | `pub fn` same | |
//! | `redirect` / `stdinit` (2232) / `openfile` / `filename` | `pub fn` redirect/openfile/filename; `fn stdinit` (static) | §9.2 files[] table (redirect/openfile/filename are lib.c fns) |
//! | `closefile` (2319) / `closeall` (2360) / `flush_all` (2389) | `pub fn closefile` / `pub fn closeall` / `fn flush_all` (static) | **the Dec-2021 fix commit semantics** |
//! | `dosub` (2400) / `backsub` (2539) | `pub fn` same | §6.3 offset matching |
//!
//! Singletons per plan §4/§1.4: the C file-scope `truecell` … `tempcell`
//! templates (run.c:81-97) become lazily-built thread-local cells behind
//! functions named exactly like the exported C pointers:
//! `pub fn True() -> Cell`, `False()`, `jbreak()`, `jcont()`, `jnext()`,
//! `jnextfile()`, `jexit()`, `jret()` and the private `tempcell_template`.
//!
//! `g::winner`/`g::curnode` live in crate::g (plan §4); `tmps`, the frame
//! stack (`frame`/`nframe`/`frp`), and the `files[]`/`nfiles` table are
//! module-private thread-locals with accessor functions named after the C
//! variables.
//!
//! # Cross-module contracts honoured here
//!
//! * `crate::awkgram::{proctab, notlegal}` (parallel batch): `proctab` is an
//!   array `[ProcFn; 95]` of handler fns indexed by `nobj - FIRSTTOKEN`,
//!   `notlegal(nobj)` reproduces the awk.h macro.  All handlers below have
//!   signature `fn(&[Slot], i32) -> Cell` and are coercible to
//!   `awkgram::ProcFn`.
//! * `crate::lib::getrec(pbuf, pbufsize, isrecord)` / `readrec(pbuf,
//!   pbufsize, inf, newflag)` / `fieldadr` / `fldbld` / `recbld` / `nextfile`
//!   / `FATAL` / `WARNING` / `errcheck` / `is_number` — lib.rs module doc.
//! * `crate::b::{makedfa, pmatch, nematch, r#match}` — `g::patbeg`/`g::patlen`
//!   are **offsets into the string argument of the last match call** (plan
//!   §6.3); sub/gsub/matchop/split slice instead of poking NULs.
//! * `crate::printfmt::{render, Arg, cvttsd2si, cvttsd2si32, cvttsd2usi}` —
//!   glibc-exact single-directive rendering and x86-64 double→int casts.
//! * `crate::awfile::{AwkFile, StdioSlot}` — FILE* analogue (plan §9.1).
//! * `crate::types::cenv` — locale ctype + random/srandom + mb_cur_max.
//!
//! # CONTRACT-NOTEs (deliberate deltas, all with C-line evidence)
//!
//! * **panic model (plan §8)**: `jump()` EXIT evaluates its argument, stores
//!   `g::errorflag`, and `panic!(Awexit::ExitCode)`s instead of
//!   `longjmp(env,1)`; `program()` has the catch_unwind boundaries (C
//!   run.c:185/203); FATAL panics (`Awexit::Fatal`) propagate through
//!   program() exactly as C `exit(2)` skips END.
//! * **temp free list**: C `tfree` pushes on a singly-linked list whose head
//!   pointer identity is checked against the freed cell ("tempcell list is
//!   curdled", run.c:696).  A Vec free list cannot go cyclic, so the guard
//!   becomes "the cell is already on the list" (a superset of C's head-only
//!   check; only reachable on a double-free that C would silently corrupt).
//! * **closefile/closeall** implement the December-2021 fix commit
//!   (240201426090): flush-then-ferror with `FATAL("write error on %s")` for
//!   GT-non-stderr and '|' modes, `WARNING("i/o error occurred on %s")`
//!   otherwise, and `WARNING("i/o error occurred closing %s")` /
//!   `WARNING("i/o error occurred while closing %s")` for close failures
//!   (previously FATAL).  Quoted from the FIXES file: "The error handling in
//!   closefile and closeall was mangled."
//! * **OOM FATALs are unreachable**: Rust allocation aborts, and `adjbuf`
//!   with a `whatrtn` never fails (C would FATAL `"out of memory in %s"`
//!   first, run.c:124-126).  The C catalog texts are quoted in comments at
//!   their sites (b.rs/lib.rs precedent).
//! * **DPRINTF debug prints are dropped** (dbg output is not byte-compared,
//!   plan §4/§16.7).
//! * `%a` support probe (run.c:1096-1099) is a compile-time constant true
//!   (Linux/glibc target, plan §12.1).

use crate::awfile::{AwkFile, StdioSlot};
use crate::tables;
use crate::types::cmsg::MsgArg;
use crate::types::{
    ARR, Awkfloat, BStr, CCOPY, CFLD, CTEMP, Cell, DONTFREE, Dfa, FOPEN_MAX, Flags, JEXIT, NARGS,
    NUM, OBOOL, OCELL, OJUMP, RECSIZE, STR, Slot, Sval, cell_new, cstr_len, isarr, isfcn, isfld,
    isjump, isnext, isrec, isstr, istemp, istrue,
};
use std::cell::RefCell;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::process::ExitStatusExt;
use std::rc::Rc;

/// C `int MAXNUMSIZE` — run.c:1074 `#define MAXNUMSIZE 50`.
const MAXNUMSIZE: usize = 50;

/// C `struct files { FILE *fp; const char *fname; int mode; }` (run.c:2212)
/// — one open awk stream slot.  `mode` is the redirection code: GT/APPEND/
/// '|'(124)/LT/LE (APPEND slots are stored with m = GT after open, run.c:2276).
#[derive(Clone)]
struct FileEnt {
    fp: Option<Rc<RefCell<AwkFile>>>,
    fname: Option<BStr>,
    mode: i32,
}

/// Module-private global idiom: lazy per-thread `RefCell` state with an
/// accessor fn of the same name (b.rs `bglobal` / lib.rs `lglobal`
/// precedent).  C `foo` reads/writes become `*foo()`; a borrow must end
/// before the next call that could touch the same global.
macro_rules! rglobal {
    ($tls:ident, $name:ident : $ty:ty = $init:expr) => {
        ::std::thread_local! {
            static $tls: ::std::cell::RefCell<Option<&'static ::std::cell::RefCell<$ty>>> =
                ::std::cell::RefCell::new(None);
        }
        #[allow(non_snake_case)]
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

// C `Cell *tmps;` (run.c:79) — the free list of temporary cells.  A Vec
// stands in for the C singly-linked list; see the module-doc CONTRACT-NOTE.
rglobal!(TMPS_TLS, tmps: Vec<Cell> = Vec::new());

// C `struct Frame *frame; int nframe; struct Frame *frp;` (run.c:224-226)
// — the call stack, grown by Vec push instead of C's 100-frame chunks.
// `frp` is the index of the current (top) frame; -1 = none.  C keeps a
// bottom "unused" level (frp starts at frame, frp++ before use); here an
// empty stack plays that role.
rglobal!(FRAME_TLS, frame: Vec<Frame> = Vec::new());
rglobal!(FRP_TLS, frp: i32 = -1);

/// C `struct Frame` (run.c:215-220) — one awk function-call frame.
struct Frame {
    /// number of arguments this call supplies/defines (C `nargs` = ndef)
    nargs: usize,
    /// pointer to Cell for function
    fcncell: Cell,
    /// the argument cells after execute; length = ndef (C fixed NARGS array;
    /// slots beyond the supplied count hold null CCOPY args)
    args: Vec<Cell>,
    /// return value
    retval: Cell,
}

// C `struct files *files; size_t nfiles;` (run.c:2216-2218).  Initialized by
// stdinit() (run.c:2232); the empty default mirrors the pre-stdinit NULL.
rglobal!(FILES_TLS, files: Vec<FileEnt> = Vec::new());
rglobal!(NFILES_TLS, nfiles: usize = 0);

// C `static bool first` / `static bool do_posix` in backsub (run.c:2543-2544)
// — one-shot POSIXLY_CORRECT snapshot.
rglobal!(BACKSUB_FIRST_TLS, backsub_first: bool = true);
rglobal!(BACKSUB_DO_POSIX_TLS, backsub_do_posix: bool = false);

// C `static bool first` / `static bool have_a_format` in format
// (run.c:1093-1094).  The %a probe result is a compile-time true on the
// Linux/glibc target (see module doc).
const HAVE_A_FORMAT: bool = true;

// ---------------------------------------------------------------------------
// Process-standard streams (plan §9.2): files[0..2] in stdinit must hold
// exactly the same Rc instances lib.rs reaches through stdin_stream() (the
// shared stdin position between `-f -` and data input) and the awkprintf/
// printstat/fflush machinery reaches through stdout_stream().
// ---------------------------------------------------------------------------

/// One lazily created process-standard stream.  The accessor returns the
/// same Rc on every call (the C `stdin`/`stdout`/`stderr` FILE* identity).
macro_rules! stream_slot {
    ($tls:ident, $name:ident, $slot:expr) => {
        thread_local! {
            static $tls: RefCell<Option<&'static RefCell<Rc<RefCell<AwkFile>>>>> =
                const { RefCell::new(None) };
        }
        #[allow(non_snake_case)]
        pub fn $name() -> Rc<RefCell<AwkFile>> {
            let cell: &'static RefCell<Rc<RefCell<AwkFile>>> = $tls.with(|s| {
                *s.borrow_mut().get_or_insert_with(|| {
                    Box::leak(Box::new(RefCell::new(AwkFile::stdio_slot($slot))))
                })
            });
            cell.borrow().clone()
        }
    };
}

// The one process-stdin AwkFile (run.c files[] slot 0 backing).  lib.rs
// uses it for data input when argv says `-` or no files were given, and
// compares stream identity with `Rc::ptr_eq` exactly where C tests
// `infile == stdin`.  Same Rc on every call.
stream_slot!(STDIN_STREAM_TLS, stdin_stream, StdioSlot::Stdin);

// The one process-stdout AwkFile (files[] slot 1).  Every awk write to
// stdout (printstat/awkprintf without redirection) goes through this
// stream — never `std::io::stdout()` directly.
stream_slot!(STDOUT_STREAM_TLS, stdout_stream, StdioSlot::Stdout);

// The one process-stderr AwkFile (files[] slot 2).
stream_slot!(STDERR_STREAM_TLS, stderr_stream, StdioSlot::Stderr);

/// C `fflush(stdout)` at arbitrary points (lib.c FATAL/WARNING call this
/// before printing).  Flushes the stdout AwkFile if it has been created; a
/// no-op otherwise (nothing is buffered before stdinit, lib.rs module doc).
pub fn fflush_stdout_global() {
    stdout_stream().borrow_mut().fflush();
}

// ---------------------------------------------------------------------------
// §1.4 / plan §4: singleton jump/bool cells and the tempcell template.
// C templates (run.c:81-97) — the exported C pointers True/False/jbreak/...
// are functions here returning a clone of the lazily built thread-local Rc.
// ---------------------------------------------------------------------------

/// Lazily-built singleton holder: `fn name() -> Cell` cloning the one Rc.
macro_rules! singleton {
    ($tls:ident, $name:ident, $ctype:expr, $csub:expr, $fval:expr, $tval:expr) => {
        ::std::thread_local! {
            static $tls: ::std::cell::RefCell<Option<Cell>> = const { ::std::cell::RefCell::new(None) };
        }
        #[allow(non_snake_case)]
        pub fn $name() -> Cell {
            $tls.with(|slot| {
                let mut b = slot.borrow_mut();
                if b.is_none() {
                    let c = cell_new();
                    {
                        let mut inner = c.borrow_mut();
                        inner.ctype = $ctype;
                        inner.csub = $csub;
                        inner.fval = $fval;
                        inner.tval = Flags($tval);
                    }
                    *b = Some(c);
                }
                b.as_ref().expect("just set").clone()
            })
        }
    };
}

// C truecell/falsecell (run.c:81-84): {OBOOL, BTRUE/BFALSE, 0, 0, 1.0/0.0,
// NUM, NULL, NULL}
singleton!(TRUE_TLS, True, OBOOL, crate::types::BTRUE, 1.0, NUM);
singleton!(FALSE_TLS, False, OBOOL, crate::types::BFALSE, 0.0, NUM);
// C breakcell/contcell/nextcell/nextfilecell/exitcell/retcell (run.c:85-96):
// {OJUMP, JBREAK..JRET, 0, 0, 0.0, NUM, NULL, NULL}
singleton!(JBREAK_TLS, jbreak, OJUMP, crate::types::JBREAK, 0.0, NUM);
singleton!(JCONT_TLS, jcont, OJUMP, crate::types::JCONT, 0.0, NUM);
singleton!(JNEXT_TLS, jnext, OJUMP, crate::types::JNEXT, 0.0, NUM);
singleton!(
    JNEXTFILE_TLS,
    jnextfile,
    OJUMP,
    crate::types::JNEXTFILE,
    0.0,
    NUM
);
singleton!(JEXIT_TLS, jexit, OJUMP, JEXIT, 0.0, NUM);
singleton!(JRET_TLS, jret, OJUMP, crate::types::JRET, 0.0, NUM);

/// C `static Cell tempcell = {OCELL, CTEMP, 0, EMPTY, 0.0, NUM|STR|DONTFREE,
/// NULL, NULL}` (run.c:97) — the template gettemp() resets recycled cells
/// to; inlined into [`gettemp`].
fn gettemp() -> Cell {
    let x = match tmps().pop() {
        Some(c) => c,
        None => cell_new(),
    };
    // C: *x = tempcell;
    {
        let mut b = x.borrow_mut();
        b.ctype = OCELL;
        b.csub = CTEMP;
        b.nval = BStr::new();
        b.sval = Sval::Str(BStr::new());
        b.fval = 0.0;
        b.tval = Flags(NUM | STR | DONTFREE);
        b.fmt = None;
        b.cnext = None;
    }
    x
}

/// C `tfree(Cell *a)` (run.c:690-700): recycle a temporary.  C frees a
/// freeable sval (owned here — dropping is automatic) and FATALs when the
/// cell is already on the free list ("tempcell list is curdled", run.c:696);
/// see the module-doc CONTRACT-NOTE for the widened guard.
fn tfree(a: &Cell) {
    // C run.c:692-695: if (freeable(a)) xfree(a->sval); — the string bytes
    // are owned and dropped with the CellInner; recycling happens for every
    // temp regardless of freeability (freeable only decides the xfree).
    if tmps().iter().any(|c| Rc::ptr_eq(c, a)) {
        crate::lib::FATAL(b"tempcell list is curdled", &[]);
    }
    tmps().push(a.clone());
}

/// C macro `tempfree(x)` (run.c:47): recycle a temp cell; nothing for
/// non-temps (CVAR/CCON/bool/jump cells are owned elsewhere).
pub fn tempfree(x: &Cell) {
    if istemp(x) {
        tfree(x);
    }
}

/// C `Cell *newcopycell` — the static template inside call() (run.c:230):
/// `{OCELL, CCOPY, 0, EMPTY, 0.0, NUM|STR|DONTFREE, NULL, NULL}`.  Used for
/// unsupplied-function-argument cells.
fn newcopycell_into(c: &Cell) {
    let mut b = c.borrow_mut();
    b.ctype = OCELL;
    b.csub = CCOPY;
    b.nval = BStr::new();
    b.sval = Sval::Str(BStr::new());
    b.fval = 0.0;
    b.tval = Flags(NUM | STR | DONTFREE);
    b.fmt = None;
    b.cnext = None;
}

// ---------------------------------------------------------------------------
// Slot helpers (the C `Node **a` handler view is a `&[Slot]` here)
// ---------------------------------------------------------------------------

/// C `a[i]` read as `Node *` (NULL → None).  Only Node/Nil slots are ever
/// passed to execute from handlers.
fn node_of(s: &Slot) -> Option<Node> {
    match s {
        Slot::Node(n) => Some(n.clone()),
        _ => None,
    }
}

use crate::types::Node;

/// C `execute(u)` entry for a node slot: execute(NULL) → True (run.c:150).
fn execute_node(s: &Slot) -> Cell {
    match s {
        Slot::Node(n) => execute(Some(n.clone())),
        _ => execute(None),
    }
}

/// Next link of a chain node (C `a->nnext`).
fn next_of(a: &Node) -> Option<Node> {
    a.next.borrow().clone()
}

// ---------------------------------------------------------------------------
// adjbuf / run / execute (run.c:102-213)
// ---------------------------------------------------------------------------

/// C `adjbuf(char **pbuf, int *psiz, int minlen, int quantum, char **pbptr,
/// const char *whatrtn)` (run.c:102-134) — the shared buffer grower
/// (contract in lib.rs module doc).  `buf.len() == *psiz` on entry and exit;
/// when `minlen > *psiz` grow to minlen rounded up to a multiple of
/// `quantum` (no rounding for quantum 0).  Index offsets in `boff` stay
/// valid (Vec::resize may move the heap block; C's pointer fix-up is a
/// no-op here).  Allocation failure cannot occur; the C `FATAL("out of
/// memory in %s", whatrtn)` (run.c:124-126) path is unreachable.
pub fn adjbuf(
    buf: &mut Vec<u8>,
    psiz: &mut usize,
    minlen: usize,
    quantum: usize,
    _boff: Option<&mut usize>,
    whatrtn: Option<&str>,
) -> bool {
    if minlen > *psiz {
        let mut newlen = minlen;
        if quantum > 0 {
            let r = minlen % quantum;
            if r != 0 {
                newlen = minlen + (quantum - r);
            }
        }
        // C: tbuf = realloc(*pbuf, minlen); if (tbuf == NULL) { if (whatrtn)
        //     FATAL("out of memory in %s", whatrtn); return 0; }
        buf.resize(newlen, 0);
        *psiz = newlen;
        // boff is unchanged: byte offsets stay valid across the resize.
    }
    let _ = whatrtn; // unreachable failure text, kept for the catalog audit
    true
}

/// C `run(Node *a)` (run.c:136-142): execution of the parse tree starts
/// here.  main.rs calls it with `g::winner`.
pub fn run(a: Node) {
    stdinit();
    execute(Some(a));
    closeall();
}

/// C `execute(Node *u)` (run.c:144-178): walk the statement chain dispatching
/// each node through `awkgram::proctab`, keeping `g::curnode` updated and
/// performing the lazy field/record rebuilds.  A NULL node returns True
/// (run.c:150-151); a value node returns its cell; a jump cell propagates up.
pub fn execute(u: Option<Node>) -> Cell {
    let Some(head) = u else {
        return True();
    };
    let mut a = head;
    loop {
        *crate::g::curnode() = Some(a.clone());
        if crate::types::isvalue(&a) {
            // C run.c:154-161: x = (Cell *) a->narg[0]
            let x = match &a.args[0] {
                Slot::Cell(c) => c.clone(),
                // Value wrappers always hold a Cell (celltonode, parse.c);
                // anything else is a construction bug.
                _ => unreachable!("NVALUE node without a Cell"),
            };
            if isfld(&x) && !*crate::g::donefld() {
                crate::lib::fldbld();
            } else if isrec(&x) && !*crate::g::donerec() {
                crate::lib::recbld();
            }
            return x;
        }
        if crate::awkgram::notlegal(a.nobj) {
            // probably a Cell* but too risky to print (run.c:162-163)
            crate::lib::FATAL(b"illegal statement", &[]);
        }
        let proc = crate::awkgram::proctab[(a.nobj - tables::FIRSTTOKEN) as usize];
        let x = proc(&a.args, a.nobj);
        if isfld(&x) && !*crate::g::donefld() {
            crate::lib::fldbld();
        } else if isrec(&x) && !*crate::g::donerec() {
            crate::lib::recbld();
        }
        if crate::types::isexpr(&a) {
            return x;
        }
        if isjump(&x) {
            return x;
        }
        let next = next_of(&a);
        if next.is_none() {
            return x;
        }
        tempfree(&x);
        a = next.expect("checked above");
    }
}

/// What `program()`'s first region (BEGIN + body loop) decided.
enum Step {
    /// fall through to the END block (`ex:` label)
    Continue,
    /// C `return(True)` — only the (defensive) isexit-of-BEGIN path
    ReturnTrue,
}

/// C `program(Node **a, int n)` (run.c:181-213) — execute an awk program;
/// a[0] = BEGIN, a[1] = body, a[2] = END.  Ported with the plan §8 panic
/// boundaries in place of setjmp/longjmp:
///   * region 1 (BEGIN + body loop) under catch_unwind: an `Awexit::ExitCode`
///     panic (= C longjmp) falls through to `ex:`; any other panic (FATAL)
///     propagates (C exit(2) skips END),
///   * region 2 (END) under its own catch_unwind: ExitCode skips to `ex1:`
///     (C's second setjmp, run.c:203); other panics propagate.
pub fn program(args: &[Slot], _n: i32) -> Cell {
    let a0 = node_of(&args[0]);
    let a1 = node_of(&args[1]);
    let a2 = node_of(&args[2]);

    // C run.c:185: if (setjmp(env) != 0) goto ex;
    let region1 = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        if let Some(b) = a0.clone() {
            // C run.c:187-194
            let x = execute(Some(b));
            if crate::types::isexit(&x) {
                return Step::ReturnTrue;
            }
            if isjump(&x) {
                crate::lib::FATAL(b"illegal break, continue, next or nextfile from BEGIN", &[]);
            }
            tempfree(&x);
        }
        // C run.c:195-201
        if a1.is_some() || a2.is_some() {
            loop {
                let nrec =
                    crate::lib::getrec(&mut crate::g::record(), &mut crate::g::recsize(), true);
                if nrec <= 0 {
                    break;
                }
                let x = execute(a1.clone());
                if crate::types::isexit(&x) {
                    break;
                }
                tempfree(&x);
            }
        }
        Step::Continue
    }));
    match region1 {
        Ok(Step::ReturnTrue) => return True(),
        Ok(Step::Continue) => {}
        Err(payload) => {
            if let Some(crate::types::Awexit::ExitCode) = payload.downcast_ref() {
                // C: longjmp → ex:
            } else {
                std::panic::resume_unwind(payload); // FATAL etc. propagate
            }
        }
    }
    // ex:  (run.c:202)
    // C run.c:203: if (setjmp(env) != 0) goto ex1;
    let region2 = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        if let Some(e) = a2.clone() {
            // C run.c:205-210
            let x = execute(Some(e));
            if crate::types::isbreak(&x) || isnext(&x) || crate::types::iscont(&x) {
                crate::lib::FATAL(b"illegal break, continue, next or nextfile from END", &[]);
            }
            tempfree(&x);
        }
    }));
    match region2 {
        Ok(()) => {}
        Err(payload) => {
            if let Some(crate::types::Awexit::ExitCode) = payload.downcast_ref() {
                // C: longjmp → ex1:
            } else {
                std::panic::resume_unwind(payload);
            }
        }
    }
    // ex1: (run.c:211-212)
    True()
}

// ---------------------------------------------------------------------------
// call / copycell / arg (run.c:228-355)
// ---------------------------------------------------------------------------

/// C `call(Node **a, int n)` (run.c:228-325) — an awk function call.
/// `a[0]` is the function-cell wrapper, `a[1]` the chained argument list.
/// The C algorithm is mirrored exactly: argument evaluation, array-by-ref vs
/// copycell-by-value, unsupplied-argument CCOPY cells, frame push, body
/// execution, and the `t == y`/`freed` cleanup dance via `Rc::ptr_eq`.
pub fn call(args: &[Slot], _n: i32) -> Cell {
    // fcn = execute(a[0])
    let fcn = execute_node(&args[0]);
    let s = fcn.borrow().nval.clone();
    if !isfcn(&fcn) {
        crate::lib::FATAL(b"calling undefined function %s", &[MsgArg::S(s.clone())]);
    }
    // C run.c:242-246: first call allocates the frame base (Vec growth here)
    //   if (frame == NULL) FATAL("out of space for stack frames calling %s")
    let ncall = chain_count(node_of(&args[1]).as_ref());
    let ndef = fcn.borrow().fval as i32;
    if ncall > ndef as usize {
        crate::lib::WARNING(
            b"function %s called with %d args, uses only %d",
            &[
                MsgArg::S(s.clone()),
                MsgArg::D(ncall as i64),
                MsgArg::D(ndef as i64),
            ],
        );
    }
    if ncall + ndef as usize > NARGS {
        crate::lib::FATAL(
            b"function %s has %d arguments, limit %d",
            &[
                MsgArg::S(s.clone()),
                MsgArg::D((ncall + ndef as usize) as i64),
                MsgArg::D(NARGS as i64),
            ],
        );
    }
    let mut oargs: Vec<Cell> = Vec::with_capacity(ncall);
    let mut fargs: Vec<Cell> = Vec::with_capacity(ndef as usize);
    // C run.c:256-269: evaluate the call args
    let mut cur = node_of(&args[1]);
    for _ in 0..ncall {
        let x = cur.as_ref().expect("counted chain");
        let y = execute(Some(x.clone()));
        if isfcn(&y) {
            let yn = y.borrow().nval.clone();
            crate::lib::FATAL(
                b"can't use function %s as argument in %s",
                &[MsgArg::S(yn), MsgArg::S(s.clone())],
            );
        }
        if isarr(&y) {
            fargs.push(y.clone()); // arrays by reference
        } else {
            fargs.push(copycell(&y));
        }
        oargs.push(y.clone());
        tempfree(&y);
        cur = next_of(x);
    }
    // C run.c:270-273: add null (CCOPY) args for ones not provided
    while fargs.len() < ndef as usize {
        let t = gettemp();
        newcopycell_into(&t);
        fargs.push(t);
    }
    // C run.c:274-281: frp++ with growth (Vec push)
    let retval = gettemp();
    let fcncell = fcn.clone();
    push_frame(Frame {
        nargs: ndef as usize,
        fcncell,
        args: fargs,
        retval,
    });
    // C run.c:288: y = execute((Node *) fcn->sval) — the function body
    let body = match &fcn.borrow().sval {
        Sval::Body(b) => b.clone(),
        _ => unreachable!("isfcn checked: sval is Body"),
    };
    let y = execute(Some(body));
    // C run.c:291-314: argument cleanup
    let mut freed = false;
    let frp_args = {
        let fr = frame();
        let idx = *frp() as usize;
        fr[idx].args.clone()
    };
    let ncall_i = ncall as i32;
    for (i, t) in frp_args.iter().enumerate() {
        let i_i32 = i as i32;
        if isarr(t) {
            if t.borrow().csub == CCOPY {
                if i_i32 >= ncall_i {
                    // C: freesymtab(t); t->csub = CTEMP; tempfree(t);
                    crate::tran::freesymtab(t);
                    t.borrow_mut().csub = CTEMP;
                    tempfree(t);
                } else {
                    // C: oargs[i]->tval = t->tval; oargs[i]->tval &=
                    //    ~(STR|NUM|DONTFREE); oargs[i]->sval = t->sval;
                    //    tempfree(t);
                    let (tv, sv) = {
                        let tb = t.borrow();
                        (tb.tval, tb.sval.clone())
                    };
                    let oi = &oargs[i];
                    let mut ob = oi.borrow_mut();
                    ob.tval = Flags(tv.0 & !(STR | NUM | DONTFREE));
                    ob.sval = sv;
                    drop(ob);
                    tempfree(t);
                }
            }
        } else if !Rc::ptr_eq(t, &y) {
            // C: kludge to prevent freeing twice
            t.borrow_mut().csub = CTEMP;
            tempfree(t);
        } else if t.borrow().csub == CCOPY {
            t.borrow_mut().csub = CTEMP;
            tempfree(t);
            freed = true;
        }
    }
    tempfree(&fcn);
    if crate::types::isexit(&y) || isnext(&y) {
        pop_frame();
        return y;
    }
    if !freed {
        tempfree(&y); // don't free twice!
    }
    let z = {
        let fr = frame();
        let idx = *frp() as usize;
        fr[idx].retval.clone()
    };
    pop_frame();
    z
}

/// Count the nodes of a chained list (C `for (x = head; x; x = x->nnext)`).
fn chain_count(head: Option<&Node>) -> usize {
    let mut n = 0;
    let mut cur = head.cloned();
    while let Some(c) = cur {
        n += 1;
        cur = next_of(&c);
    }
    n
}

fn push_frame(f: Frame) {
    frame().push(f);
    *frp() = frame().len() as i32 - 1;
}

fn pop_frame() {
    frame().pop();
    *frp() = frame().len() as i32 - 1;
}

/// C `copycell(Cell *x)` (run.c:327-344): make a copy of a cell in a temp.
/// The copy is not constant or field; csub = CCOPY prevents freeing until
/// the call is over.
pub fn copycell(x: &Cell) -> Cell {
    let y = gettemp();
    {
        let xb = x.borrow();
        let mut yb = y.borrow_mut();
        yb.tval = Flags(xb.tval.0 & !(crate::types::CON | crate::types::FLD | crate::types::REC));
        yb.csub = CCOPY;
        yb.nval = xb.nval.clone();
        if isstr(x) {
            // C: y->sval = tostring(x->sval); y->tval &= ~DONTFREE;
            let sv = match &xb.sval {
                Sval::Str(s) => s.clone(),
                // only STR cells reach copycell (arrays go by reference)
                _ => BStr::new(),
            };
            yb.sval = Sval::Str(crate::tran::tostring(&sv));
            yb.tval = Flags(yb.tval.0 & !DONTFREE);
        } else {
            yb.tval = Flags(yb.tval.0 | DONTFREE);
        }
        yb.fval = xb.fval;
    }
    y
}

/// C `arg(Node **a, int n)` (run.c:346-355): nth argument of the current
/// function (ARG node; the grammar stores the argument index via itonp).
pub fn arg(args: &[Slot], _n: i32) -> Cell {
    let i = crate::parse::ptoi(&args[0]); // argument number, counting from 0
    let (fcnname, nargs) = {
        let fr = frame();
        let idx = *frp() as usize;
        let f = &fr[idx];
        (f.fcncell.borrow().nval.clone(), f.nargs)
    };
    if i + 1 > nargs as i32 {
        crate::lib::FATAL(
            b"argument #%d of function %s was not supplied",
            &[MsgArg::D((i + 1) as i64), MsgArg::S(fcnname)],
        );
    }
    let fr = frame();
    let idx = *frp() as usize;
    fr[idx].args[i as usize].clone()
}

// ---------------------------------------------------------------------------
// jump (run.c:357-399)
// ---------------------------------------------------------------------------

/// C `jump(Node **a, int n)` (run.c:357-399): break, continue, next,
/// nextfile, return — and exit, which longjmps (panics with
/// `Awexit::ExitCode`, plan §8) after recording `g::errorflag`.
pub fn jump(args: &[Slot], n: i32) -> Cell {
    match n {
        tables::EXIT => {
            if !args[0].is_nil() {
                let y = execute_node(&args[0]);
                // C: errorflag = (int) getfval(y);
                *crate::g::errorflag() = crate::printfmt::cvttsd2si32(crate::tran::getfval(&y));
                tempfree(&y);
            }
            crate::types::aw_exit_request()
        }
        tables::RETURN => {
            if !args[0].is_nil() {
                let y = execute_node(&args[0]);
                let (tval, isstr_y, isnum_y) = {
                    let yb = y.borrow();
                    (yb.tval, yb.tval.has(STR), yb.tval.has(NUM))
                };
                if (tval.0 & (STR | NUM)) == (STR | NUM) {
                    // C run.c:372-375
                    let rv = current_retval();
                    crate::tran::setsval(&rv, &crate::tran::getsval(&y));
                    rv.borrow_mut().fval = crate::tran::getfval(&y);
                    let mut rb = rv.borrow_mut();
                    rb.tval = Flags(rb.tval.0 | NUM);
                } else if isstr_y {
                    let rv = current_retval();
                    crate::tran::setsval(&rv, &crate::tran::getsval(&y));
                } else if isnum_y {
                    let rv = current_retval();
                    crate::tran::setfval(&rv, crate::tran::getfval(&y));
                } else {
                    // can't happen (run.c:381-382)
                    crate::lib::FATAL(
                        b"bad type variable %d",
                        &[MsgArg::D((tval.0 as i32) as i64)],
                    );
                }
                tempfree(&y);
            }
            jret()
        }
        tables::NEXT => jnext(),
        tables::NEXTFILE => {
            crate::lib::nextfile();
            jnextfile()
        }
        tables::BREAK => jbreak(),
        tables::CONTINUE => jcont(),
        _ => crate::lib::FATAL(b"illegal jump type %d", &[MsgArg::D(n as i64)]),
    }
}

/// The current frame's retval cell (C `frp->retval`).
fn current_retval() -> Cell {
    let fr = frame();
    let idx = *frp() as usize;
    fr[idx].retval.clone()
}

// ---------------------------------------------------------------------------
// awkgetline / getnf (run.c:402-471)
// ---------------------------------------------------------------------------

/// C `awkgetline(Node **a, int n)` (run.c:401-464) — get next line from a
/// specific input.  `a[0]` is the target variable node (Nil → $0),
/// `a[1]` the redirection int (Nil → current input), `a[2]` the file/pipe
/// expression.
pub fn awkgetline(args: &[Slot], _n: i32) -> Cell {
    // C run.c:407, 412-413: char *buf; int bufsize = recsize; malloc
    let mut bufsize = *crate::g::recsize();
    let mut buf: Vec<u8> = vec![0u8; bufsize];
    // C run.c:415: fflush(stdout) — in case someone is waiting for a prompt
    fflush_stdout_global();
    let r = gettemp();
    let result: i32;
    if !args[1].is_nil() {
        // getline < file / cmd | getline
        let x = execute_node(&args[2]); // filename
        let fname = crate::tran::getsval(&x);
        let mut mode = crate::parse::ptoi(&args[1]);
        if mode == b'|' as i32 {
            // C run.c:420-421: input pipe
            mode = tables::LE;
        }
        let mut newflag = false;
        let fp = openfile(mode, &fname[..cstr_len(&fname)], Some(&mut newflag));
        tempfree(&x);
        let n = match fp {
            None => -1,
            Some(f) => crate::lib::readrec(&mut buf, &mut bufsize, &mut f.borrow_mut(), newflag),
        };
        if n <= 0 {
            result = n;
        } else if !args[0].is_nil() {
            // getline var <file
            let x = execute_node(&args[0]);
            setvar_from_buffer(&x, &buf);
            tempfree(&x);
            result = n;
        } else {
            // getline <file  → $0
            let f0 = fldcell0();
            setvar_from_buffer(&f0, &buf);
            result = n;
        }
    } else if args[0].is_nil() {
        // bare getline; use current input ($0)
        result = crate::lib::getrec(&mut crate::g::record(), &mut crate::g::recsize(), true);
    } else {
        // getline var
        let n = crate::lib::getrec(&mut buf, &mut bufsize, false);
        if n > 0 {
            let x = execute_node(&args[0]);
            setvar_from_buffer(&x, &buf);
            tempfree(&x);
        }
        result = n;
    }
    crate::tran::setfval(&r, result as Awkfloat);
    r
}

/// C awkgetline's `setsval(x, buf); if (is_number(x->sval, &result)) {
/// x->fval = result; x->tval |= NUM; }` (run.c:432-436) — content is the
/// C-string prefix of the read buffer.
fn setvar_from_buffer(x: &Cell, buf: &[u8]) {
    let content = buf[..cstr_len(buf)].to_vec();
    crate::tran::setsval(x, &content);
    let mut num = 0.0;
    if crate::lib::is_number(&content, &mut num) {
        let mut b = x.borrow_mut();
        b.fval = num;
        b.tval = Flags(b.tval.0 | NUM);
    }
}

/// `fldtab[0]` — the $0 cell (cloned out of the global; no borrow escapes).
fn fldcell0() -> Cell {
    let t = crate::g::fldtab();
    t[0].clone()
}

/// C `getnf(Node **a, int n)` (run.c:466-471) — get NF (the VARNF op; the
/// grammar stores the raw NF cell in the slot, so this returns it directly).
pub fn getnf(args: &[Slot], _n: i32) -> Cell {
    if !*crate::g::donefld() {
        crate::lib::fldbld();
    }
    match &args[0] {
        Slot::Cell(c) => c.clone(),
        _ => unreachable!("VARNF slot holds the NF cell"),
    }
}

// ---------------------------------------------------------------------------
// makearraystring / array / awkdelete / intest (run.c:474-600)
// ---------------------------------------------------------------------------

/// C `static char *makearraystring(Node *p, const char *func)`
/// (run.c:473-508): execute the chained subscript expressions, joining their
/// string values with the *current* SUBSEP between elements.  C buffers in
/// a malloc'd area grown via adjbuf (the OOM FATALs `"%s: out of memory"` /
/// `"%s: out of memory %s[%s...]"`, run.c:481/496-497, are unreachable in
/// Rust); the returned Vec holds exactly the joined bytes.
fn makearraystring(p: &Node, func: &[u8]) -> BStr {
    let mut buf: Vec<u8> = Vec::with_capacity(RECSIZE);
    let mut cur: Option<Node> = Some(p.clone());
    let _ = func; // C uses func only in the unreachable OOM messages
    while let Some(pn) = cur {
        let x = execute(Some(pn.clone()));
        let s = crate::tran::getsval(&x);
        let slen = cstr_len(&s);
        let has_next = next_of(&pn).is_some();
        // C run.c:490-491: seplen = strlen(getsval(subseploc)) is computed
        // on every iteration (the getsval side effects included), and the
        // separator bytes are copied only between elements.
        let sp = crate::g::subseploc().clone();
        let subsep = crate::tran::getsval(&sp);
        let seplen = cstr_len(&subsep);
        buf.extend_from_slice(&s[..slen]);
        if has_next {
            buf.extend_from_slice(&subsep[..seplen]);
        }
        tempfree(&x);
        cur = next_of(&pn);
    }
    buf
}

/// C `array(Node **a, int n)` (run.c:510-531): `a[0]` is the array cell
/// (varname), `a[1]` the subscript list.  Returns the element cell
/// `arr[sub1 SUBSEP sub2 ...]`, creating the array on first use.
pub fn array(args: &[Slot], _n: i32) -> Cell {
    let x = execute_node(&args[0]); // Cell* for symbol table
    let subs = node_of(&args[1]).expect("ARRAY has a subscript list");
    let buf = makearraystring(&subs, b"array");
    if !isarr(&x) {
        // C run.c:518-524: if (freeable(x)) xfree(x->sval);
        //   x->tval &= ~(STR|NUM|DONTFREE); x->tval |= ARR;
        //   x->sval = (char *) makesymtab(NSYMTAB);
        let mut xb = x.borrow_mut();
        xb.tval = Flags((xb.tval.0 & !(STR | NUM | DONTFREE)) | ARR);
        xb.sval = Sval::Table(crate::tran::makesymtab(crate::types::NSYMTAB as usize));
    }
    let z = {
        let tbl = match &x.borrow().sval {
            Sval::Table(t) => t.clone(),
            _ => unreachable!("isarr after conversion"),
        };
        crate::tran::setsymtab(Some(&buf), Some(b""), 0.0, STR | NUM, &tbl)
    };
    {
        let mut zb = z.borrow_mut();
        zb.ctype = OCELL;
        zb.csub = crate::types::CVAR;
    }
    tempfree(&x);
    z
}

/// C `awkdelete(Node **a, int n)` (run.c:533-555): `delete arr` /
/// `delete arr[i]` (a[0] the array cell, a[1] the subscript list or Nil).
pub fn awkdelete(args: &[Slot], _n: i32) -> Cell {
    let x = execute_node(&args[0]); // Cell* for symbol table
    let symtab_cell = crate::g::symtabloc().clone();
    if Rc::ptr_eq(&x, &symtab_cell) {
        crate::lib::FATAL(b"cannot delete SYMTAB or its elements", &[]);
    }
    if !isarr(&x) {
        return True();
    }
    if args[1].is_nil() {
        // delete the elements, not the table (run.c:543-547)
        crate::tran::freesymtab(&x);
        let mut xb = x.borrow_mut();
        xb.tval = Flags((xb.tval.0 & !STR) | ARR);
        xb.sval = Sval::Table(crate::tran::makesymtab(crate::types::NSYMTAB as usize));
    } else {
        let subs = node_of(&args[1]).expect("DELETE has a subscript list");
        let buf = makearraystring(&subs, b"awkdelete");
        crate::tran::freeelem(&x, &buf);
    }
    tempfree(&x);
    True()
}

/// C `intest(Node **a, int n)` (run.c:557-579): `(a[0]) in a[1]` — a[0] is
/// the subscript list, a[1] the array cell.
pub fn intest(args: &[Slot], _n: i32) -> Cell {
    let ap = execute_node(&args[1]); // array name
    if !isarr(&ap) {
        // C run.c:563-570 (same conversion as array())
        let mut ab = ap.borrow_mut();
        ab.tval = Flags((ab.tval.0 & !(STR | NUM | DONTFREE)) | ARR);
        ab.sval = Sval::Table(crate::tran::makesymtab(crate::types::NSYMTAB as usize));
    }
    let subs = node_of(&args[0]).expect("INTEST has a subscript list");
    let buf = makearraystring(&subs, b"intest");
    let k = {
        let tbl = match &ap.borrow().sval {
            Sval::Table(t) => t.clone(),
            _ => unreachable!("isarr"),
        };
        crate::tran::lookup(&buf, &tbl)
    };
    tempfree(&ap);
    if k.is_none() { False() } else { True() }
}

// ---------------------------------------------------------------------------
// utf-8 sequence core (run.c:602-792) — u8_* helpers + runetochar
// ---------------------------------------------------------------------------

// Awk strings may hold plain ASCII, arbitrary 8-bit bytes, or utf-8.  The
// u8_* helpers below operate on TAIL SLICES `&[u8]`; the empty tail stands
// for the C string's implicit trailing NUL, so every length check of C
// (`strlen` gating) becomes a slice-length check on the bytes that are
// actually present.  For strings without embedded NULs the behavior is
// byte-identical to C's (the mirrors below otherwise bound themselves by
// the first NUL, exactly like C's `strlen`).
//
// Since the Oct-2023 locale fix (g::awk_mb_cur_max, set by awk_main from
// MB_CUR_MAX) every helper treats bytes as 1-byte "sequences" when the
// locale is single-byte (awk_mb_cur_max == 1), disabling utf-8
// interpretation for locales such as C or POSIX — see the run.c:608 /
// 635 / 682 gates below.

/// C `u8_isutf(const char *s)` (run.c:602-627): is `s` the beginning of a
/// valid utf-8 sequence?  Returns 1..4 if yes, 0 if not.  Note c < 128
/// returns 1 even for the NUL byte itself (C comment: "what if it's 0?").
/// Since the Oct-2023 locale fix the fast path also fires for every byte
/// under a single-byte locale (C run.c:607-608: `if (c < 128 ||
/// awk_mb_cur_max == 1) return 1`), so utf-8 interpretation is disabled
/// for locales such as C or POSIX.
pub fn u8_isutf(s: &[u8]) -> i32 {
    let c = s.first().copied().unwrap_or(0); // empty tail = the C NUL
    if c < 128 || *crate::g::awk_mb_cur_max() == 1 {
        // C run.c:608: return 1 (even for byte 0 — the NUL "sequence")
        return 1;
    }
    let n = s.len(); // C: n = strlen(s) — bytes past the slice read as absent
    if n >= 2 && ((c >> 5) & 0x7) == 0x6 && (s[1] & 0xC0) == 0x80 {
        2 // 110xxxxx 10xxxxxx
    } else if n >= 3 && ((c >> 4) & 0xF) == 0xE && (s[1] & 0xC0) == 0x80 && (s[2] & 0xC0) == 0x80 {
        3 // 1110xxxx 10xxxxxx 10xxxxxx
    } else if n >= 4
        && ((c >> 3) & 0x1F) == 0x1E
        && (s[1] & 0xC0) == 0x80
        && (s[2] & 0xC0) == 0x80
        && (s[3] & 0xC0) == 0x80
    {
        4 // 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx
    } else {
        0
    }
}

/// C `u8_rune(int *rune, const char *s)` (run.c:629-660): convert the
/// (prefix of the) utf-8 string `s` to a utf-32 rune; returns (rune value,
/// byte length).  "No error checking: watch out": a high byte that does
/// not start a valid sequence passes through as its own value with length
/// 1 (C: `*rune = c; ret = 1`), and the empty tail decodes as (0, 1).
/// Under a single-byte locale (awk_mb_cur_max == 1) every byte — even
/// c >= 128 — returns as a 1-byte rune (C run.c:634-635 gate).
pub fn u8_rune(s: &[u8]) -> (i32, usize) {
    let c = s.first().copied().unwrap_or(0); // empty tail = the C NUL
    if c < 128 || *crate::g::awk_mb_cur_max() == 1 {
        return (c as i32, 1);
    }
    let n = s.len(); // C: n = strlen(s)
    if n >= 2 && ((c >> 5) & 0x7) == 0x6 && (s[1] & 0xC0) == 0x80 {
        // 110xxxxx 10xxxxxx
        ((((c & 0x1F) as i32) << 6) | (s[1] & 0x3F) as i32, 2)
    } else if n >= 3 && ((c >> 4) & 0xF) == 0xE && (s[1] & 0xC0) == 0x80 && (s[2] & 0xC0) == 0x80 {
        // 1110xxxx 10xxxxxx 10xxxxxx
        (
            ((((c & 0xF) as i32) << 12) | ((s[1] & 0x3F) as i32) << 6) | (s[2] & 0x3F) as i32,
            3,
        )
    } else if n >= 4
        && ((c >> 3) & 0x1F) == 0x1E
        && (s[1] & 0xC0) == 0x80
        && (s[2] & 0xC0) == 0x80
        && (s[3] & 0xC0) == 0x80
    {
        // 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx
        let rune = (((c & 0x7) as i32) << 18)
            | (((s[1] & 0x3F) as i32) << 12)
            | (((s[2] & 0x3F) as i32) << 6)
            | (s[3] & 0x3F) as i32;
        (rune, 4)
    } else {
        // returns one byte if sequence doesn't look like utf
        (c as i32, 1)
    }
}

/// C `u8_nextlen(const char *s)` (run.c:662-671): length of the next
/// sequence: 1 for ascii or random high-bit bytes, 2..4 for valid utf-8.
pub fn u8_nextlen(s: &[u8]) -> usize {
    let len = u8_isutf(s);
    if len == 0 { 1 } else { len as usize }
}

/// C `u8_strlen(const char *s)` (run.c:673-692): number of utf-8 sequences
/// (or single non-utf bytes) in the string.  Under a single-byte locale
/// (awk_mb_cur_max == 1) every byte counts as one sequence (C run.c:681-682
/// gate).  C's `if (i > n) FATAL("bad utf count...")` (run.c:688-689) is
/// unreachable — every step stays within the first-NUL length, valid
/// sequences included — and is omitted.
pub fn u8_strlen(s: &[u8]) -> i32 {
    let n = cstr_len(s); // C: n = strlen(s) — stop at the first NUL
    let mut i = 0;
    let mut totlen = 0;
    while i < n {
        // C run.c:681-686: c = s[i]; if (c < 128 || awk_mb_cur_max == 1)
        // len = 1; else len = u8_nextlen(&s[i])
        let len = if s[i] < 128 || *crate::g::awk_mb_cur_max() == 1 {
            1
        } else {
            u8_nextlen(&s[i..])
        };
        i += len;
        totlen += 1;
    }
    totlen
}

/// C `u8_char2byte(const char *s, int charnum)` (run.c:695-707): byte
/// offset of utf-8 character number `charnum` (0 = start of string).
/// Past the string end C walks heap garbage; every caller clamps at the
/// string length, so the deterministic mirror steps one phantom 1-byte
/// sequence per extra character (the saturated tail slice reads as the
/// empty tail = NUL = a 1-byte sequence).
pub fn u8_char2byte(s: &[u8], charnum: i32) -> i32 {
    let mut bytenum: i32 = 0;
    let mut nchars = charnum;
    while nchars > 0 {
        let n = u8_nextlen(&s[bytenum.min(s.len() as i32) as usize..]);
        bytenum += n as i32;
        nchars -= 1;
    }
    bytenum
}

/// C `u8_byte2char(const char *s, int bytenum)` (run.c:710-725): utf-8
/// character number that starts at byte offset `bytenum`; -1 only when
/// `bytenum` is strictly beyond the terminating NUL (`bytenum > strlen(s)`,
/// this commit's fix: the guard was `>=` and mapped the NUL position to -1,
/// giving RSTART -1 for EOL `match(str, /$/)`).  When `bytenum == strlen(s)`
/// (the NUL position itself) the loop walks every sequence of `s` and then
/// ONE extra 1-byte step on the NUL (u8_nextlen yields 1 at byte 0), so the
/// result is (number of utf-8 sequences) + 1.  The loop bounds
/// (`i <= bytenum`, stepping by sequence length) and the -1 return mirror C
/// exactly.
pub fn u8_byte2char(s: &[u8], bytenum: i32) -> i32 {
    let b = cstr_len(s) as i32; // C: b = strlen(s)
    if bytenum > b {
        return -1; // C: /* ??? */
    }
    let mut i: i32 = 0;
    let mut charnum: i32 = 0;
    while i <= bytenum {
        // C: for (i = 0; i <= bytenum; i += len) — i may now reach b,
        // where `&s[i..]` is the NUL position: the Rust mirror reads the
        // empty tail (or the first NUL byte if the backing slice has one)
        // as the C NUL, and u8_nextlen yields 1 there (u8_isutf returns 1
        // for byte 0 / empty slice), so the index is safe and the +1 step
        // matches C exactly.
        let len = u8_nextlen(&s[i as usize..]) as i32;
        i += len;
        charnum += 1;
    }
    charnum
}

/// C `runetochar(char *str, int c)` (run.c:758-789), adapted from rune.c
/// in the Plan 9 distribution: encode rune `c` as utf-8 and return the
/// fresh 1..4 encoded bytes.  Constants of the C enum (run.c:729-756):
/// T2 = 0xC0, T3 = 0xE0, T4 = 0xF0, Tx = 0x80, Maskx = 0x3F, Rune1 =
/// 0x7F, Rune2 = 0x7FF, Rune3 = 0xFFFF, Runemax = 0x10FFFF, Runeerror =
/// 128.  C oddities mirrored exactly: values > Runemax are clamped to
/// Runeerror (= 128) *inside* the 3-byte branch, producing the overlong
/// encoding E0 82 80; values ≤ Rune1 (incl. negatives) store as the low
/// byte (C `str[0] = c` char truncation).
pub fn runetochar(c: i32) -> Vec<u8> {
    let mut out = Vec::with_capacity(4);
    if c <= 0x7F {
        // one character sequence 00000-0007F => 00-7F
        out.push(c as u8);
    } else if c <= 0x7FF {
        // two character sequence 00080-007FF => T2 Tx
        out.push((0xC0 | (c >> 6)) as u8);
        out.push((0x80 | (c & 0x3F)) as u8);
    } else {
        // three character sequence 00800-0FFFF => T3 Tx Tx
        let c = if c > 0x10FFFF {
            128 /* Runeerror */
        } else {
            c
        };
        if c <= 0xFFFF {
            out.push((0xE0 | (c >> 12)) as u8);
            out.push((0x80 | ((c >> 6) & 0x3F)) as u8);
            out.push((0x80 | (c & 0x3F)) as u8);
        } else {
            // four character sequence 010000-1FFFFF => T4 Tx Tx Tx
            out.push((0xF0 | (c >> 18)) as u8);
            out.push((0x80 | ((c >> 12) & 0x3F)) as u8);
            out.push((0x80 | ((c >> 6) & 0x3F)) as u8);
            out.push((0x80 | (c & 0x3F)) as u8);
        }
    }
    out
}

/// C `has_utf8(char *s)` (run.c:1062-1072): true when the string contains
/// any utf-8 sequence of 2 bytes or more.
pub fn has_utf8(s: &[u8]) -> bool {
    let n = cstr_len(s);
    let mut i = 0;
    while i < n {
        let len = u8_nextlen(&s[i..]);
        if len > 1 {
            return true;
        }
        i += len;
    }
    false
}

/// C static `wide_char_to_byte_str(int rune, size_t *outlen)`
/// (run.c:2599-2648): encode `rune` as utf-8.  Returns None for runes
/// outside 0..=0x10FFFF (C returns NULL); otherwise Some((len, bytes))
/// with the 1..4 encoded bytes in `bytes[..len]` and the rest zeroed (C
/// memsets its static buf).  C static → pub: the %c printf consumer in
/// `format` needs (bytes, len) and arrives in a later phase.
pub fn wide_char_to_byte_str(rune: i32) -> Option<(usize, [u8; 4])> {
    // C run.c:2604-2605: if (rune < 0 || rune > 0x10FFFF) return NULL
    if !(0..=0x10FFFF).contains(&rune) {
        return None;
    }
    let mut out = [0u8; 4];
    let len;
    if rune <= 0x0000_007F {
        out[0] = rune as u8;
        len = 1;
    } else if rune <= 0x0000_07FF {
        // 110xxxxx 10xxxxxx
        out[0] = (0xC0 | (rune >> 6)) as u8;
        out[1] = (0x80 | (rune & 0x3F)) as u8;
        len = 2;
    } else if rune <= 0x0000_FFFF {
        // 1110xxxx 10xxxxxx 10xxxxxx
        out[0] = (0xE0 | (rune >> 12)) as u8;
        out[1] = (0x80 | ((rune >> 6) & 0x3F)) as u8;
        out[2] = (0x80 | (rune & 0x3F)) as u8;
        len = 3;
    } else {
        // 0x00010000 - 0x10FFFF: 11110xxx 10xxxxxx 10xxxxxx 10xxxxxx
        out[0] = (0xF0 | (rune >> 18)) as u8;
        out[1] = (0x80 | ((rune >> 12) & 0x3F)) as u8;
        out[2] = (0x80 | ((rune >> 6) & 0x3F)) as u8;
        out[3] = (0x80 | (rune & 0x3F)) as u8;
        len = 4;
    }
    Some((len, out))
}

// ---------------------------------------------------------------------------
// matchop / boolop / relop (run.c:796-921)
// ---------------------------------------------------------------------------

/// C `matchop(Node **a, int n)` (run.c:796-849) — `~`, `!~` and `match()`.
/// For MATCH/NOTMATCH the node is op3(op, NIL-or-Int(1), target, Dfa-or-
/// dynamic-expr); for MATCHFCN the same shape with pmatch + anchor = 1.
///
/// MATCHFCN (run.c:821-835) converts the byte match offsets to utf-8
/// character offsets: RSTART = origin-1 character number of the byte at
/// which the match starts (via u8_byte2char), RLENGTH = the
/// number of utf-8 sequences starting inside the matched byte range (the
/// C loop `for (i = 0; i < patlen; i += len)` counts a sequence even when
/// it straddles the byte-range end).  This commit's fix in u8_byte2char
/// (guard `>=` → `>`) means an empty match at the very end of the string
/// (patbeg == string end == the NUL position) now yields RSTART = number
/// of utf-8 chars + 1 instead of -1, e.g. `match("abc", /$/)` → RSTART 4 /
/// RLENGTH 0, verified vs the C reference at this commit.
///
/// Commit 908be9c ("fix for matchop dereferencing a pointer x->sval after
/// freeing x") moved the target-text-cell recycle from directly after the
/// match dispatch to the very end of the function (`z = x;` then a single
/// tail `tempfree(z); return x;`): the old order freed x (and thereby
/// x->sval) BEFORE the MATCHFCN utf-8 conversion read s / patbeg / patlen,
/// a use-after-free that made `match(substr($0, 1), "b")` print -1.  The
/// Rust mirror now holds the original target cell until all conversion
/// reads are done and recycles it exactly once, after the result cell has
/// been determined on every path (the owned `s` copy — BStr = Vec<u8> —
/// made the old ordering memory-safe, but it mirrored the buggy C and is
/// now corrected).
pub fn matchop(args: &[Slot], n: i32) -> Cell {
    let is_matchfcn = n == tables::MATCHFCN;
    let x = execute_node(&args[1]); // a[1] = target text
    let s = crate::tran::getsval(&x);
    let s = &s[..cstr_len(&s)];
    let found: i32;
    if args[0].is_nil() {
        // a[0] == 0: already-compiled reg expr
        let pfa = match &args[2] {
            Slot::Dfa(d) => d.clone(),
            _ => unreachable!("compiled MATCH holds a Dfa"),
        };
        found = if is_matchfcn {
            crate::b::pmatch(&pfa, s)
        } else {
            crate::b::r#match(&pfa, s)
        };
    } else {
        // dynamic regexp: a[2] is an expression
        let y = execute_node(&args[2]);
        let t = crate::tran::getsval(&y);
        let t = t[..cstr_len(&t)].to_vec();
        let pfa = crate::b::makedfa(&t, is_matchfcn);
        found = if is_matchfcn {
            crate::b::pmatch(&pfa, s)
        } else {
            crate::b::r#match(&pfa, s)
        };
        tempfree(&y);
    }
    // C (fixed commit 908be9c): `z = x;` — the target-text cell is NOT
    // recycled here.  It must stay live because the MATCHFCN branch below
    // reads s (== z->sval in C) via the patbeg/patlen offsets; the pre-fix
    // C tempfree'd x first and dereferenced x->sval after freeing it.
    let result: Cell;
    if is_matchfcn {
        // C run.c:822-835 — the utf-8 character-offset conversion of the
        // byte offsets patbeg (g::patbeg) / patlen (g::patlen).
        let pb = *crate::g::patbeg(); // C: patbeg - s (byte offset)
        let pl0 = *crate::g::patlen(); // C: patlen (byte length)
        // C: int start = patbeg - s + 1; /* origin 1 */ — the byte-origin
        // start is only a stepping stone to the character conversion below.
        let start: i32;
        let rlength: i32;
        if pl0 < 0 {
            start = 0; // C: /* not found */ — RLENGTH stays -1
            rlength = pl0;
        } else {
            // C: cstart = u8_byte2char(s, start-1); — start-1 == patbeg's
            // byte offset; an end-of-string empty match maps pb == strlen(s)
            // to chars + 1 (not -1, since the guard is now `bytenum > b`).
            start = u8_byte2char(s, pb);
            // C: cpatlen = 0; for (i = 0; i < patlen; i += len) {
            //        len = u8_nextlen(patbeg+i); cpatlen++; }
            let mut cpatlen: i32 = 0;
            let mut i: i32 = 0;
            while i < pl0 {
                let len = u8_nextlen(&s[(pb + i) as usize..]) as i32;
                cpatlen += 1;
                i += len;
            }
            rlength = cpatlen;
        }
        {
            let rl = crate::g::rstartloc().clone();
            crate::tran::setfval(&rl, start as Awkfloat);
        }
        {
            let rl = crate::g::rlengthloc().clone();
            crate::tran::setfval(&rl, rlength as Awkfloat);
        }
        // C run.c:839-841: x = gettemp(); x->tval = NUM; x->fval = start;
        // — the result cell is taken from the temp pool while z (= the
        // original target cell) is still live, so it is never the recycled
        // target cell.
        let res = gettemp();
        res.borrow_mut().tval = Flags(NUM);
        res.borrow_mut().fval = start as Awkfloat;
        result = res;
    } else if (n == tables::MATCH && found == 1) || (n == tables::NOTMATCH && found == 0) {
        result = True(); // C: x = True
    } else {
        result = False(); // C: x = False
    }
    // C tail (run.c:847-848): tempfree(z); return x; — the recycle of the
    // original target-text cell happens exactly once per call, after the
    // result has been fully determined on EVERY path.
    tempfree(&x);
    result
}

/// C `boolop(Node **a, int n)` (run.c:623-653) — `||`, `&&`, `!`.
pub fn boolop(args: &[Slot], n: i32) -> Cell {
    let x = execute_node(&args[0]);
    let i = istrue(&x);
    tempfree(&x);
    match n {
        tables::BOR => {
            if i {
                return True();
            }
            let y = execute_node(&args[1]);
            let i = istrue(&y);
            tempfree(&y);
            if i { True() } else { False() }
        }
        tables::AND => {
            if !i {
                return False();
            }
            let y = execute_node(&args[1]);
            let i = istrue(&y);
            tempfree(&y);
            if i { True() } else { False() }
        }
        tables::NOT => {
            if i {
                False()
            } else {
                True()
            }
        }
        _ => crate::lib::FATAL(b"unknown boolean operator %d", &[MsgArg::D(n as i64)]),
    }
}

/// C `relop(Node **a, int n)` (run.c:882-921) — numeric comparison when
/// both operands carry NUM; otherwise C-string strcmp of the converted
/// values.  The NaN flags (run.c:891-892) are read from the raw `fval`
/// fields BEFORE any getsval conversion of x/y; the C decision order is
/// mirrored exactly: both-NUM with a NaN and n != NE returns False right
/// away (the C leaks the x/y temps there — Rust drops them, same pool
/// effect), and NE is True when both values are NaN, else on strcmp/cmp
/// inequality.  Verified vs the reference: x="+nan"+0 → x<1 = 0, x==1 = 0,
/// x!=1 = 0, x==x = 0, x!=x = 1, and x<"a" = 1 (string path: strcmp of
/// "+nan" vs "a").
pub fn relop(args: &[Slot], n: i32) -> Cell {
    let x = execute_node(&args[0]);
    let y = execute_node(&args[1]);
    // C run.c:891-893: x_is_nan = isnan(x->fval); y_is_nan = isnan(y->fval);
    // — raw fval reads, before any getsval conversion.
    let (xnum, ynum, x_is_nan, y_is_nan) = {
        let xb = x.borrow();
        let yb = y.borrow();
        (
            xb.tval.has(NUM),
            yb.tval.has(NUM),
            xb.fval.is_nan(),
            yb.fval.is_nan(),
        )
    };
    let cmp: i32 = if xnum && ynum {
        // C run.c:894-895: if ((x_is_nan || y_is_nan) && n != NE)
        //     return(False); — the C returns before tempfree(x)/tempfree(y)
        // (the temps leak there); dropping x/y here has the same pool
        // effect, so mirror the early return.
        if (x_is_nan || y_is_nan) && n != tables::NE {
            return False();
        }
        // C run.c:896-897: j = x->fval - y->fval;
        //     i = j<0? -1: (j>0? 1: 0);
        let j = {
            let xb = x.borrow();
            let yb = y.borrow();
            xb.fval - yb.fval
        };
        if j < 0.0 {
            -1
        } else if j > 0.0 {
            1
        } else {
            0
        }
    } else {
        // C run.c:898-899: i = strcmp(getsval(x), getsval(y));
        let xs = crate::tran::getsval(&x);
        let ys = crate::tran::getsval(&y);
        crate::types::cstr_cmp(&xs, &ys)
    };
    tempfree(&x);
    tempfree(&y);
    // C run.c:903-919: the switch — NE first tests both-NaN, then i != 0.
    let res = match n {
        tables::LT => cmp < 0,
        tables::LE => cmp <= 0,
        tables::NE => {
            if x_is_nan && y_is_nan {
                true
            } else {
                cmp != 0
            }
        }
        tables::EQ => cmp == 0,
        tables::GE => cmp >= 0,
        tables::GT => cmp > 0,
        _ => crate::lib::FATAL(b"unknown relational operator %d", &[MsgArg::D(n as i64)]),
    };
    if res { True() } else { False() }
}

// ---------------------------------------------------------------------------
// indirect / substr / sindex (run.c:953-1060)
// ---------------------------------------------------------------------------

/// C `indirect(Node **a, int n)` (run.c:956-972) — `$( a[0] )`.
///
/// Note: the pre-2025 "illegal field $(non-numeric)" check was removed
/// (C commit f494dcaba37b), so a non-numeric string field spec is not
/// illegal and now behaves as field 0 (`m = (int) getfval = 0` → `$0`).
pub fn indirect(args: &[Slot], _n: i32) -> Cell {
    let x = execute_node(&args[0]);
    let val = crate::tran::getfval(&x);
    // C run.c:963-965: getfval then the freebsd super-large-field guard
    if val > i32::MAX as Awkfloat {
        let nm = x.borrow().nval.clone();
        crate::lib::FATAL(b"trying to access out of range field %s", &[MsgArg::S(nm)]);
    }
    let m = crate::printfmt::cvttsd2si32(val);
    tempfree(&x);
    let x = crate::lib::fieldadr(m);
    {
        let mut xb = x.borrow_mut();
        xb.ctype = OCELL; // BUG? why are these needed? (run.c:969)
        xb.csub = CFLD;
    }
    x
}

/// C `substr(Node **a, int nnn)` (run.c:975-1026) — `substr(a[0], a[1],
/// a[2])` with the C quirks: negative/clamped start, NUL-position bounds,
/// empty-string result for an empty source, and utf-8 character
/// addressing: since the Oct-2023 fix k = u8_strlen(s) + 1 (run.c:988) is
/// a CHARACTER count, so m and n clamp in the character domain, and then
/// mb = u8_char2byte(s, m-1) and nb = u8_char2byte(s, m-1+n) turn the
/// character range into byte offsets (u8_char2byte steps one phantom
/// 1-byte sequence per character past the string end, deterministically
/// mirroring the C walk; C's s[nb] NUL poke with a C-string read from mb
/// equals the byte slice s[mb .. min(nb, len)]).  When mb lands past the
/// string end the result is "" — probe-verified vs the C reference, e.g.
/// substr("aβγ",10)="", ("aβγ",4)="", ("aβγ",2,10)="βγ",
/// ("aβγ",2,1)="β", substr("αβγδ",2,3)="βγδ".
pub fn substr(args: &[Slot], _nnn: i32) -> Cell {
    let x = execute_node(&args[0]);
    let y = execute_node(&args[1]);
    let z = if !args[2].is_nil() {
        Some(execute_node(&args[2]))
    } else {
        None
    };
    let s = crate::tran::getsval(&x);
    let s_trunc = s[..cstr_len(&s)].to_vec();
    // C run.c:988: k = u8_strlen(s) + 1 — CHARACTER count (the utf-8
    // buffer-overflow fix); the +1 indexes the NUL position.
    let k = u8_strlen(&s_trunc) + 1;
    if k <= 1 {
        // C run.c:989-998: empty source → ""
        tempfree(&x);
        tempfree(&y);
        if let Some(zc) = z {
            tempfree(&zc);
        }
        let x = gettemp();
        crate::tran::setsval(&x, b"");
        return x;
    }
    let mut m = crate::printfmt::cvttsd2si32(crate::tran::getfval(&y));
    if m <= 0 {
        m = 1;
    } else if m > k {
        m = k;
    }
    tempfree(&y);
    let n: i32 = match &z {
        None => {
            // C: n = k - 1 (length to the NUL)
            k - 1
        }
        Some(zc) => {
            let nn = crate::printfmt::cvttsd2si32(crate::tran::getfval(zc));
            tempfree(zc);
            nn
        }
    };
    let n = if n < 0 {
        0
    } else if n > k - m {
        k - m
    } else {
        n
    };
    // C run.c:1014-1025: m is start, n is length from there.  Convert the
    // character range to byte offsets over the byte string (phantom steps
    // past the end); result = s[mb .. min(nb, len)] — C pokes a NUL at nb
    // and reads the C string from mb, which is exactly that slice (s holds
    // no inner NULs before len).
    let yy = gettemp();
    let mb = u8_char2byte(&s_trunc, m - 1); // byte offset of start char in s
    let nb = u8_char2byte(&s_trunc, m - 1 + n); // byte offset of end+1 char in s
    let result: &[u8] = if mb as usize <= s_trunc.len() {
        &s_trunc[mb as usize..(nb as usize).min(s_trunc.len())]
    } else {
        b"" // mb past the end: the C read from s+mb hits garbage/NUL → ""
    };
    crate::tran::setsval(&yy, result);
    tempfree(&x);
    yy
}

/// C `sindex(Node **a, int nnn)` (run.c:1028-1060) — `index(a[0], a[1])`, a
/// naive C-string byte search returning origin-1, 0 when not found.  The
/// byte offset of a found match is converted to a utf-8 character count
/// (run.c:1046-1052: `v = 0; for (i = 0; i < p1-s1+1; i += len) { len =
/// u8_nextlen(s1+i); v++; }` — the number of sequences whose start byte is
/// ≤ the match byte).  Verified vs the reference: index("aβγ","β") = 2,
/// index("abc","") = 1 (empty needle matches at byte 0 → one sequence →
/// v=1), index("aβγ","γ") = 3.
pub fn sindex(args: &[Slot], _nnn: i32) -> Cell {
    let x = execute_node(&args[0]);
    let s1 = crate::tran::getsval(&x);
    let y = execute_node(&args[1]);
    let s2 = crate::tran::getsval(&y);
    let n1 = cstr_len(&s1);
    let n2 = cstr_len(&s2);
    let z = gettemp();
    let mut v = 0.0;
    // C run.c:1040-1045: for (p1 = s1; *p1 != 0; p1++) { for (q = p1, p2 =
    // s2; *p2 != 0 && *q == *p2; q++, p2++); if (*p2 == 0) { ... break; } }
    'outer: for p1 in 0..n1 {
        let mut q = p1;
        let mut p2 = 0usize;
        while p2 < n2 {
            let c1 = if q < n1 { s1[q] } else { 0 }; // C *q reads the NUL
            if c1 == s2[p2] {
                q += 1;
                p2 += 1;
            } else {
                break;
            }
        }
        if p2 == n2 {
            // C run.c:1046-1052: character count up to and including the
            // byte p1 (a "should be a function" copy of match()'s helper).
            let mut i = 0usize;
            let mut cnt = 0.0;
            while (i as i32) < p1 as i32 + 1 {
                let len = u8_nextlen(&s1[i..]);
                cnt += 1.0;
                i += len;
            }
            v = cnt; // origin 1
            break 'outer;
        }
    }
    tempfree(&x);
    tempfree(&y);
    crate::tran::setfval(&z, v);
    z
}

// ---------------------------------------------------------------------------
// format / awksprintf / awkprintf (run.c:1076-1440)
// ---------------------------------------------------------------------------

/// C `atoi` on a byte slice (used only on the digit run after '%'): skip
/// nothing but an optional sign, parse decimal digits, saturate like glibc
/// strtol (then narrow to int like C's atoi — only absurd widths reach the
/// saturation, and they only size preallocations).
fn c_atoi_int(s: &[u8]) -> i32 {
    let mut i = 0usize;
    let mut neg = false;
    if i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        neg = s[i] == b'-';
        i += 1;
    }
    let mut v: u64 = 0;
    while i < s.len() && s[i].is_ascii_digit() {
        v = v.saturating_mul(10).saturating_add((s[i] - b'0') as u64);
        i += 1;
    }
    let v = v.min(i64::MAX as u64 + 1);
    if neg {
        (if v > i64::MAX as u64 {
            i64::MIN
        } else {
            -(v as i64)
        }) as i32
    } else {
        v.min(i32::MAX as u64) as i32
    }
}

/// Ensure `p + need` bytes are writable in `buf`; mirrors C `adjbuf` growth
/// with the given `whatrtn` text (unreachable OOM), keeping `buf.len() ==
/// *pbufsize` (the §5 invariant).
fn buf_need(buf: &mut Vec<u8>, pbufsize: &mut usize, need: usize, p: usize, whatrtn: &str) {
    if need > buf.len() {
        adjbuf(buf, pbufsize, need, RECSIZE, None, Some(whatrtn));
        debug_assert!(need <= buf.len());
    }
    let _ = p;
}

/// C `int format(char **pbuf, int *pbufsize, const char *s, Node *a)`
/// (run.c:818-979) — awk's printf driver (plan §12.1).  Scans the format
/// string `s` (a C string; scanning stops at the first NUL — and, like the
/// observed C behavior, at the byte past it, modeled as 0), executing
/// arguments from the chained node list `a` for every directive, and writes
/// the rendered bytes into `*pbuf` (length `buf.len() == *pbufsize` on
/// entry; grown through adjbuf semantics).  Returns the output length (the
/// C `p - buf`; -1 never occurs — the C `format() == -1` caller checks are
/// unreachable, matching the C where format only returns -1 via the OOM
/// FATALs).
///
/// `*` widths execute the next argument and splice its decimal value into
/// the directive text (a negative width prints "-N", giving glibc's
/// left-justify); `%d/%i/%o/%x/%X/%u` get the C `%jd/%ju` rewrite; the
/// conversion dispatch and the `%c`-zero explicit-NUL quirk follow the C
/// verbatim; unknown conversions WARNING `"weird printf conversion %s"`
/// and dump the directive text plus the value.
pub fn format(pbuf: &mut Vec<u8>, pbufsize: &mut usize, s: &[u8], a: Option<Node>) -> i32 {
    let os = s[..cstr_len(s)].to_vec(); // C: const char *os = s (messages)
    let content = os.clone();
    let mut p: usize = 0; // C: char *p = buf
    let mut fmt: Vec<u8> = Vec::new();
    let mut cur: Option<Node> = a;
    let mut si: usize = 0;
    while si < content.len() {
        // C: adjbuf(MAXNUMSIZE+1+p-buf, "format1") — keep at least
        // MAXNUMSIZE bytes ahead for the numeric renders below.
        buf_need(pbuf, pbufsize, p + MAXNUMSIZE + 1, p, "format1");
        let c = content[si];
        if c != b'%' {
            pbuf[p] = c; // *p++ = *s++;
            p += 1;
            si += 1;
            continue;
        }
        if si + 1 < content.len() && content[si + 1] == b'%' {
            pbuf[p] = b'%'; // *p++ = '%'; s += 2
            p += 1;
            si += 2;
            continue;
        }
        // C run.c:858-862: have to be real careful in case this is a huge
        // number, eg %100000d
        let mut fmtwd = c_atoi_int(&content[si + 1..]);
        if fmtwd < 0 {
            fmtwd = -fmtwd;
        }
        buf_need(pbuf, pbufsize, p + fmtwd as usize + 1, p, "format2");
        // C run.c:863-890: copy the directive into fmt, ignoring size
        // specifiers (hjLlqtz), stopping at an alpha conversion char; '$'
        // is fatal; '*' executes an argument and splices its value.
        fmt.clear();
        loop {
            let ch = if si < content.len() { content[si] } else { 0 };
            fmt.push(ch); // (*t++ = *s)
            if ch == 0 {
                break; // copied the terminating NUL; si stays
            }
            if matches!(ch, b'h' | b'j' | b'L' | b'l' | b'q' | b't' | b'z') {
                // C: t--; continue; — char not kept
                fmt.pop();
                si += 1;
                continue;
            }
            if crate::types::cenv::isalpha(ch) {
                break; // conversion char found; si stays on it
            }
            if ch == b'$' {
                crate::lib::FATAL(b"'$' not permitted in awk formats", &[]);
            }
            if ch == b'*' {
                // C run.c:876-889
                if cur.is_none() {
                    crate::lib::FATAL(b"not enough args in printf(%s)", &[MsgArg::S(os.clone())]);
                }
                let x = execute(cur.clone());
                let cur_node = cur.clone();
                cur = cur_node.and_then(|nd| next_of(&nd));
                // C: snprintf(t - 1, FMTSZ(t - 1), "%d", fmtwd=(int)getfval(x));
                let w = crate::printfmt::cvttsd2si32(crate::tran::getfval(&x));
                fmtwd = w;
                fmt.pop(); // overwrite the stored '*'
                fmt.extend_from_slice(w.to_string().as_bytes());
                if fmtwd < 0 {
                    fmtwd = -fmtwd;
                }
                buf_need(pbuf, pbufsize, p + fmtwd as usize + 1, p, "format");
                tempfree(&x);
            }
            si += 1;
        }
        // C run.c:891: *t = '\0'; (fmt content is complete; the Vec needs no
        // terminator) and 892-894: if (fmtwd < 0) fmtwd = -fmtwd;
        if fmtwd < 0 {
            fmtwd = -fmtwd;
        }
        buf_need(pbuf, pbufsize, p + fmtwd as usize + 1, p, "format4");
        // C run.c:895-921: classify the conversion
        let conv = if si < content.len() { content[si] } else { 0 };
        let flag: u8;
        match conv {
            b'a' | b'A' => flag = if HAVE_A_FORMAT { conv } else { b'f' },
            b'f' | b'e' | b'g' | b'E' | b'G' => flag = b'f',
            b'd' | b'i' | b'o' | b'x' | b'X' | b'u' => {
                flag = if conv == b'd' || conv == b'i' {
                    b'd'
                } else {
                    b'u'
                };
                // C run.c:907-909: *(t-1) = 'j'; *t = *s; *++t = '\0';
                let tl = fmt.len();
                fmt[tl - 1] = b'j';
                fmt.push(conv);
            }
            b's' => flag = b's',
            b'c' => flag = b'c',
            _ => {
                crate::lib::WARNING(b"weird printf conversion %s", &[MsgArg::S(fmt.clone())]);
                flag = b'?';
            }
        }
        // C run.c:922-925: not enough args check + execute the argument
        if cur.is_none() {
            crate::lib::FATAL(b"not enough args in printf(%s)", &[MsgArg::S(os.clone())]);
        }
        let x = execute(cur.clone());
        let cur_node = cur.clone();
        cur = cur_node.and_then(|nd| next_of(&nd));
        let mut n = MAXNUMSIZE;
        if fmtwd as usize > n {
            n = fmtwd as usize;
        }
        buf_need(pbuf, pbufsize, p + 1 + n, p, "format5");
        // C run.c:930-967: render the directive into the output buffer
        match flag {
            b'?' => {
                // C run.c:931-938: dump the directive text, then the value
                let dump = fmt.clone();
                copy_into(pbuf, &mut p, &dump);
                let t = crate::tran::getsval(&x);
                let tn = cstr_len(&t);
                let mut nn = tn;
                if fmtwd as usize > nn {
                    nn = fmtwd as usize;
                }
                buf_need(pbuf, pbufsize, p + 1 + nn, p, "format6");
                copy_into(pbuf, &mut p, &t[..tn]);
            }
            b'a' | b'A' | b'f' => {
                // C: snprintf(p, BUFSZ(p), fmt, getfval(x)) — fmt keeps its
                // original conversion character (e/E/g/G/a/A) for render.
                let v = crate::tran::getfval(&x);
                render_into(
                    pbuf,
                    pbufsize,
                    &mut p,
                    &fmt,
                    &crate::printfmt::Arg::F(v),
                    MAXNUMSIZE,
                );
            }
            b'd' => {
                let v = crate::tran::getfval(&x);
                render_into(
                    pbuf,
                    pbufsize,
                    &mut p,
                    &fmt,
                    &crate::printfmt::Arg::I(crate::printfmt::cvttsd2si(v)),
                    MAXNUMSIZE,
                );
            }
            b'u' => {
                let v = crate::tran::getfval(&x);
                render_into(
                    pbuf,
                    pbufsize,
                    &mut p,
                    &fmt,
                    &crate::printfmt::Arg::U(crate::printfmt::cvttsd2usi(v)),
                    MAXNUMSIZE,
                );
            }
            b's' => {
                let t = crate::tran::getsval(&x);
                let tn = cstr_len(&t); // C: n = strlen(t)
                // C run.c:1205-1208: if simple format or no utf-8 in the
                // string, sprintf works (glibc byte semantics)
                if !has_utf8(&t[..tn]) || fmt == b"%s" {
                    let mut nn = tn;
                    if fmtwd as usize > nn {
                        nn = fmtwd as usize;
                    }
                    // C: if (!adjbuf(..., "format7")) FATAL("huge
                    // string/format (%d chars) in printf %.30s... ran
                    // format() out of memory") — unreachable (adjbuf with
                    // whatrtn FATALs first).
                    render_into(
                        pbuf,
                        pbufsize,
                        &mut p,
                        &fmt,
                        &crate::printfmt::Arg::S(t[..tn].to_vec()),
                        nn,
                    );
                } else {
                    // C run.c:1218-1272: manual utf-8 render — the string
                    // has utf-8 chars and fmt is not plain %s.
                    // "%-w.ps", where -, w and .p are all optional
                    render_manual_utf8(
                        pbuf,
                        pbufsize,
                        &mut p,
                        &fmt,
                        &t[..tn],
                        tn as i32, // C: prec = n default
                        u8_strlen(&t[..tn]), // C: if (prec > u8_strlen(t)) ...
                        false,
                    );
                }
            }
            b'c' => {
                // C run.c:1288-1367: %c.  A numeric value is turned into a
                // character; in a multibyte locale (awk_mb_cur_max > 1)
                // values >= 128 that represent a valid Unicode code point
                // are re-encoded as utf-8 (invalid ones as the 0xFFFD
                // "invalid character" encoding); under a single-byte
                // locale every value takes the glibc %c byte path
                // (run.c:1292 gate).  String values use their first utf-8
                // sequence.
                if crate::types::isnum(&x) {
                    let charval = crate::printfmt::cvttsd2si32(crate::tran::getfval(&x));
                    if charval != 0 {
                        if charval < 128 || *crate::g::awk_mb_cur_max() == 1 {
                            // C run.c:1292-1293: snprintf(p, BUFSZ(p), fmt,
                            // charval) — glibc %c byte semantics (negative
                            // charval lands here: unsigned char cast).  The
                            // awk_mb_cur_max == 1 half of the gate (added
                            // Oct-2023) keeps single-byte locales on this
                            // path even for charval >= 128.
                            render_into(
                                pbuf,
                                pbufsize,
                                &mut p,
                                &fmt,
                                &crate::printfmt::Arg::C(charval as u8),
                                MAXNUMSIZE,
                            );
                        } else {
                            // C run.c:1294-1307: possible unicode character
                            // (or the invalid-character encoding).
                            let (count, bs) = wide_char_to_byte_str(charval)
                                .unwrap_or((3, [0xEF, 0xBF, 0xBD, 0])); // "\357\277\275"
                            let t = &bs[..count];
                            let n = count as i32; // C: n = count
                            // C: goto format_percent_c (n >= 2 always here)
                            render_manual_utf8(
                                pbuf,
                                pbufsize,
                                &mut p,
                                &fmt,
                                t,
                                n, // C: prec = n default
                                1, // C: if (prec > 1) prec = 1
                                true,
                            );
                        }
                    } else {
                        // C run.c:1308-1311: explicit null byte
                        pbuf[p] = 0; // *p++ = '\0';
                        p += 1;
                        pbuf[p] = 0; // *p = '\0'; next output starts here
                    }
                } else {
                    let t = crate::tran::getsval(&x);
                    let tn = cstr_len(&t);
                    let n = u8_nextlen(&t[..tn]) as i32; // C: n = u8_nextlen(t)
                    if n < 2 {
                        // C run.c:1317-1319 (format_percent_c): not utf8 —
                        // snprintf(p, BUFSZ(p), fmt, getsval(x)[0])
                        let b0 = t.first().copied().unwrap_or(0);
                        render_into(
                            pbuf,
                            pbufsize,
                            &mut p,
                            &fmt,
                            &crate::printfmt::Arg::C(b0),
                            MAXNUMSIZE,
                        );
                    } else {
                        // C run.c:1322-1367: utf-8 char — same song and
                        // dance as for %s
                        render_manual_utf8(
                            pbuf,
                            pbufsize,
                            &mut p,
                            &fmt,
                            &t[..n as usize],
                            n, // C: prec = n default
                            1, // C: if (prec > 1) prec = 1
                            true,
                        );
                    }
                }
            }
            _ => crate::lib::FATAL(
                b"can't happen: bad conversion %c in format()",
                &[MsgArg::C(flag)],
            ),
        }
        tempfree(&x);
        // C run.c:969-970: p += strlen(p); s++ — the bytes were appended by
        // copy_into/render_into (equivalent to strlen advances); move past
        // the conversion character, or (end-of-format directive) stop.
        if conv == 0 {
            break;
        }
        si += 1;
    }
    // C run.c:972: *p = '\0';
    if p < pbuf.len() {
        pbuf[p] = 0;
    }
    // C run.c:974-977 (commit 821c502): for ( ; a; a = a->nnext) {
    //   x = execute(a); tempfree(x); } — evaluate any remaining args.  The
    // extra execute() results are recycled like the bltin surplus-arg fix of
    // 4da7f69 (see the nextarg loop in bltin above): cells are Rc-owned, and
    // dropping without tempfree would silently deallocate, so tempfree keeps
    // the tmps() pool recycling identical to C.  Non-temp results (CVAR etc.)
    // pass through tempfree untouched (istemp check), exactly like C's macro.
    while let Some(nd) = cur.clone() {
        let x = execute(Some(nd.clone()));
        tempfree(&x);
        cur = next_of(&nd);
    }
    p as i32
}

/// Copy `bytes` into the output buffer at `p` and advance (C `memcpy` +
/// `p += n`).
fn copy_into(pbuf: &mut [u8], p: &mut usize, bytes: &[u8]) {
    pbuf[*p..*p + bytes.len()].copy_from_slice(bytes);
    *p += bytes.len();
}

/// Render one directive with `arg` and append the bytes (C `snprintf` +
/// `p += strlen(p)`).  snprintf output is NUL-terminated; when the rendered
/// bytes contain an interior NUL (only `%c` of a NUL byte can — the awk
/// format driver leaves such NULs in the buffer for the next output to
/// overwrite), strlen stops at it, so the C advance is the C-string length
/// of the rendered output, not its full byte length (verified vs the
/// reference: `sprintf(" %c %c", "", "")` yields two spaces, run.c:969).
fn render_into(
    pbuf: &mut Vec<u8>,
    pbufsize: &mut usize,
    p: &mut usize,
    dir: &[u8],
    arg: &crate::printfmt::Arg,
    reserve: usize,
) {
    let rendered = crate::printfmt::render(dir, arg);
    let rl = cstr_len(&rendered);
    let need = *p + rl + 1;
    if need > pbuf.len() {
        adjbuf(pbuf, pbufsize, need, RECSIZE, None, Some("format"));
    }
    pbuf[*p..*p + rl].copy_from_slice(&rendered[..rl]);
    *p += rl;
    let _ = reserve;
}

/// C `strtol(p, &p, 10)` over a byte slice (optional sign, then decimal
/// digits): returns the (value, bytes consumed).  Mirrors glibc strtol for
/// the format-manual parse: a run with no digits converts nothing (value 0,
/// consumed 0); the value saturates instead of overflowing.
fn c_strtol_run(s: &[u8]) -> (i32, usize) {
    let mut i = 0usize;
    let mut neg = false;
    if i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        neg = s[i] == b'-';
        i += 1;
    }
    let start = i;
    let mut v: u64 = 0;
    while i < s.len() && s[i].is_ascii_digit() {
        v = v.saturating_mul(10).saturating_add((s[i] - b'0') as u64);
        i += 1;
    }
    if i == start {
        return (0, 0); // strtol: no conversion — endptr == nptr
    }
    let val = if neg {
        if v > i64::MAX as u64 {
            i64::MIN
        } else {
            -(v as i64)
        }
    } else {
        v.min(i64::MAX as u64) as i64
    };
    (val as i32, i)
}

/// C run.c:1218-1272 (%s) / 1322-1367 (%c) — the manual utf-8 render block
/// awk uses when the value contains utf-8 sequences and the directive is
/// not plain `%s` (%c reaches it with a numeric rune >= 128 or with a
/// string whose first character is a utf-8 sequence).  The C declares its
/// `int ljust, wid, prec, pad; char *f = fmt+1;` locals inside the case
/// block; the parse over the directive bytes is mirrored index-for-index:
/// optional '-', the flags '0' and '+' in either order (recognized but
/// skipped), an optional width digit run, an optional ".digits" precision
/// (default `def_prec` = the C `n`); then the precision is clamped to
/// `prec_max` (u8_strlen(t) for %s, 1 for %c) and `pad = wid > prec ?
/// wid - prec : 0` spaces plus the character block are emitted
/// left-justified or right-justified in the exact C order.  For %s the
/// character block is the first `prec` characters, i.e. u8_char2byte(val,
/// prec) bytes; for %c (`c_mode`) it is ALL of `val` — the full utf-8
/// character — regardless of prec (so "%5.0c" pads `wid` spaces, verified
/// vs the reference).  The C's trailing `*p = 0` NUL poke corresponds to
/// no Rust write: the byte accounting already advanced past the emitted
/// bytes and the buffer needs no terminator.
#[allow(clippy::too_many_arguments)]
fn render_manual_utf8(
    pbuf: &mut Vec<u8>,
    pbufsize: &mut usize,
    p: &mut usize,
    fmt: &[u8],
    val: &[u8],
    def_prec: i32,
    prec_max: i32,
    c_mode: bool,
) {
    let mut ljust = false;
    let mut fi = 1; // C: char *f = fmt+1
    if fmt.get(fi) == Some(&b'-') {
        ljust = true;
        fi += 1;
    }
    // C: flags '0' and '+' are recognized but skipped
    if fmt.get(fi) == Some(&b'0') {
        fi += 1;
        if fmt.get(fi) == Some(&b'+') {
            fi += 1;
        }
    }
    if fmt.get(fi) == Some(&b'+') {
        fi += 1;
        if fmt.get(fi) == Some(&b'0') {
            fi += 1;
        }
    }
    let mut wid: i32 = 0;
    if fmt.get(fi).is_some_and(|c| crate::types::cenv::isdigit(*c)) {
        // C: if (isdigit(f[0])) wid = strtol(f, &f, 10);
        let (w, adv) = c_strtol_run(&fmt[fi..]);
        wid = w;
        fi += adv;
    }
    let mut prec = def_prec;
    if fmt.get(fi) == Some(&b'.') {
        // C: if (f[0] == '.') prec = strtol(++f, &f, 10);
        let (pv, adv) = c_strtol_run(&fmt[fi + 1..]);
        prec = pv;
        fi += 1 + adv;
    }
    let _ = fi;
    // C: if (prec > u8_strlen(t)) prec = u8_strlen(t);  (%c: if (prec > 1)
    // prec = 1; — a parsed 0 precision stays 0)
    if prec > prec_max {
        prec = prec_max;
    }
    // C: pad = wid>prec ? wid - prec : 0;  // has to be >= 0
    let pad: usize = if wid > prec {
        (wid as i64 - prec as i64) as usize
    } else {
        0
    };
    // C: %s — n = u8_char2byte(t, prec) bytes of the first prec chars;
    // %c — the whole utf-8 character (all of `val`).
    let cb: usize = if c_mode {
        val.len()
    } else {
        u8_char2byte(val, prec) as usize
    };
    let total = pad + cb;
    buf_need(pbuf, pbufsize, *p + total, *p, "format");
    if ljust {
        // C: print the chars from t, then pad blanks
        pbuf[*p..*p + cb].copy_from_slice(&val[..cb]);
        *p += cb;
        pbuf[*p..*p + pad].fill(b' ');
        *p += pad;
    } else {
        // C: print pad blanks, then the chars from t
        pbuf[*p..*p + pad].fill(b' ');
        *p += pad;
        pbuf[*p..*p + cb].copy_from_slice(&val[..cb]);
        *p += cb;
    }
}

/// C `awksprintf(Node **a, int n)` (run.c:1388-1406) — sprintf(a[0]); the
/// chained args follow the format node.
pub fn awksprintf(args: &[Slot], _n: i32) -> Cell {
    let a0 = node_of(&args[0]).expect("SPRINTF format node");
    let y = next_of(&a0); // C: y = a[0]->nnext
    let x = execute(Some(a0));
    let fstr = crate::tran::getsval(&x);
    let mut buf: Vec<u8> = vec![0u8; 3 * RECSIZE];
    let mut bufsz = 3 * RECSIZE;
    let len = format(&mut buf, &mut bufsz, &fstr, y);
    if len == -1 {
        // unreachable in C too (format returns -1 only via OOM FATAL)
        crate::lib::FATAL(
            b"sprintf string %.30s... too long.  can't happen.",
            &[MsgArg::S(buf[..cstr_len(&buf)].to_vec())],
        );
    }
    tempfree(&x);
    let x = gettemp();
    {
        let mut xb = x.borrow_mut();
        xb.sval = Sval::Str(buf[..len as usize].to_vec());
        xb.tval = Flags(STR);
    }
    x
}

/// C `awkprintf(Node **a, int n)` (run.c:1408-1440) — printf.  a[0] is the
/// format node (args chained after it), a[1] the redirection operator int or
/// Nil, a[2] the redirection file expression.
pub fn awkprintf(args: &[Slot], _n: i32) -> Cell {
    let a0 = node_of(&args[0]).expect("PRINTF format node");
    let y = next_of(&a0); // C: y = a[0]->nnext
    let x = execute(Some(a0));
    let fstr = crate::tran::getsval(&x);
    let mut buf: Vec<u8> = vec![0u8; 3 * RECSIZE];
    let mut bufsz = 3 * RECSIZE;
    let len = format(&mut buf, &mut bufsz, &fstr, y);
    if len == -1 {
        crate::lib::FATAL(
            b"printf string %.30s... too long.  can't happen.",
            &[MsgArg::S(buf[..cstr_len(&buf)].to_vec())],
        );
    }
    tempfree(&x);
    let out = &buf[..len as usize];
    if args[1].is_nil() {
        // C run.c:1018-1022: fwrite(buf, len, 1, stdout); ferror → FATAL
        let so = stdout_stream();
        so.borrow_mut().write(out);
        if so.borrow().ferror() {
            crate::lib::FATAL(b"write error on stdout", &[]);
        }
    } else {
        let mode = crate::parse::ptoi(&args[1]);
        let tgt = node_of(&args[2]).expect("PRINTF redirection target");
        let fp = redirect(mode, &tgt);
        // C run.c:1025-1029: fwrite + fflush + ferror → FATAL
        fp.borrow_mut().write(out);
        fp.borrow_mut().fflush();
        if fp.borrow().ferror() {
            let nm = filename(&fp);
            crate::lib::FATAL(b"write error on %s", &[MsgArg::S(nm)]);
        }
    }
    True()
}

// ---------------------------------------------------------------------------
// arith / ipow / incrdecr / assign / cat (run.c:1442-1623)
// ---------------------------------------------------------------------------

/// C `arith(Node **a, int n)` (run.c:1035-1089): binary/unary arithmetic.
/// Division by zero FATALs; MOD computes `i - j*trunc(i/j)` like C's
/// modf-based code; POWER with a nonnegative integral exponent uses ipow.
pub fn arith(args: &[Slot], n: i32) -> Cell {
    let x = execute_node(&args[0]);
    let mut i = crate::tran::getfval(&x);
    tempfree(&x);
    let mut j = 0.0;
    if n != tables::UMINUS && n != tables::UPLUS {
        let y = execute_node(&args[1]);
        j = crate::tran::getfval(&y);
        tempfree(&y);
    }
    let z = gettemp();
    match n {
        tables::ADD => i += j,
        tables::MINUS => i -= j,
        tables::MULT => i *= j,
        tables::DIVIDE => {
            if j == 0.0 {
                crate::lib::FATAL(b"division by zero", &[]);
            }
            i /= j;
        }
        tables::MOD => {
            if j == 0.0 {
                crate::lib::FATAL(b"division by zero in mod", &[]);
            }
            // C run.c:1068-1069: modf(i/j, &v); i = i - j*v;  (v = trunc)
            let v = (i / j).trunc();
            i -= j * v;
        }
        tables::UMINUS => i = -i,
        tables::UPLUS => { /* handled by getfval(), above */ }
        tables::POWER => {
            // C run.c:1077-1082
            let frac = j.trunc();
            if j >= 0.0 && frac == j {
                // pos integer exponent (modf(j,&v) == 0.0); C: (int) j —
                // x86-64 cvttsd2si semantics, incl. i32::MIN for huge
                // exponents, which ipow turns into 1 (verified vs the
                // reference: 2 ** 1e20 == 1).
                i = ipow(i, crate::printfmt::cvttsd2si32(j));
            } else {
                crate::types::cenv::errno_clear();
                i = crate::lib::errcheck(crate::types::cenv::math_pow(i, j), b"pow");
            }
        }
        _ => crate::lib::FATAL(b"illegal arithmetic operator %d", &[MsgArg::D(n as i64)]),
    }
    crate::tran::setfval(&z, i);
    z
}

/// C `double ipow(double x, int n)` (run.c:1091-1102) — x**n for nonnegative
/// integral n (ought to be done by pow, but isn't always).  n <= 0 → 1.
pub fn ipow(x: f64, n: i32) -> f64 {
    if n <= 0 {
        return 1.0;
    }
    let v = ipow(x, n / 2);
    if n % 2 == 0 { v * v } else { x * v * v }
}

/// C `incrdecr(Node **a, int n)` (run.c:1104-1122) — ++/-- (pre and post).
pub fn incrdecr(args: &[Slot], n: i32) -> Cell {
    let x = execute_node(&args[0]);
    let xf = crate::tran::getfval(&x);
    let k: f64 = if n == tables::PREINCR || n == tables::POSTINCR {
        1.0
    } else {
        -1.0
    };
    if n == tables::PREINCR || n == tables::PREDECR {
        crate::tran::setfval(&x, xf + k);
        return x;
    }
    let z = gettemp();
    crate::tran::setfval(&z, xf);
    crate::tran::setfval(&x, xf + k);
    tempfree(&x);
    z
}

/// C `assign(Node **a, int n)` (run.c:1531-1596) — a[0] = a[1] and the
/// compound assignments (this is subtle; don't muck with it).
pub fn assign(args: &[Slot], n: i32) -> Cell {
    let y = execute_node(&args[1]);
    let x = execute_node(&args[0]);
    if n == tables::ASSIGN {
        // ordinary assignment (run.c:1539-1556)
        let (same, isfldrec, is_nfloc) = {
            let nf = crate::g::nfloc().clone();
            let xb = x.borrow();
            (
                Rc::ptr_eq(&x, &y),
                xb.tval.has(crate::types::FLD | crate::types::REC),
                Rc::ptr_eq(&x, &nf),
            )
        };
        if same && !isfldrec && !is_nfloc {
            // self-assignment: leave alone unless it's a field or NF
        } else {
            let yt = y.borrow().tval;
            if (yt.0 & (STR | NUM)) == (STR | NUM) {
                // C run.c:1542-1547 (Issue #147, Nov 23 2023): yf is read
                // BEFORE setsval — setsval(x, ...) can mutate shared
                // record/field state when x is a field or $0 (marks the
                // record stale / may rebuild fields / may call newfld),
                // so reading getfval(y) afterwards could observe y (when
                // y is itself a field depending on the record) already
                // changed.  Keep the C read order of y: getfval(y) first,
                // then getsval(y).
                let yf = crate::tran::getfval(&y);
                let ys = crate::tran::getsval(&y);
                crate::tran::setsval(&x, &ys);
                x.borrow_mut().fval = yf;
                let mut xb = x.borrow_mut();
                xb.tval = Flags(xb.tval.0 | NUM);
            } else if isstr(&y) {
                let ys = crate::tran::getsval(&y);
                crate::tran::setsval(&x, &ys);
            } else if crate::types::isnum(&y) {
                let yf = crate::tran::getfval(&y);
                crate::tran::setfval(&x, yf);
            } else {
                crate::tran::funnyvar(&y, b"read value of");
            }
        }
        tempfree(&y);
        return x;
    }
    let mut xf = crate::tran::getfval(&x);
    let yf = crate::tran::getfval(&y);
    match n {
        tables::ADDEQ => xf += yf,
        tables::SUBEQ => xf -= yf,
        tables::MULTEQ => xf *= yf,
        tables::DIVEQ => {
            // C run.c:1570-1571 (commit 5b97860 "Fix 46 /= 7 bugaboo."):
            // a constant (CON) left operand is a fatal error — `46 /= 7`
            // must not silently store the quotient into the interned
            // constant cell.  Checked BEFORE the div-by-zero test, like C.
            if x.borrow().tval.has(crate::types::CON) {
                crate::lib::FATAL(b"non-constant required for left side of /=", &[]);
            }
            if yf == 0.0 {
                crate::lib::FATAL(b"division by zero in /=", &[]);
            }
            xf /= yf;
        }
        tables::MODEQ => {
            if yf == 0.0 {
                crate::lib::FATAL(b"division by zero in %=", &[]);
            }
            let v = (xf / yf).trunc();
            xf -= yf * v;
        }
        tables::POWEQ => {
            let frac = yf.trunc();
            if yf >= 0.0 && frac == yf {
                xf = ipow(xf, crate::printfmt::cvttsd2si32(yf));
            } else {
                crate::types::cenv::errno_clear();
                xf = crate::lib::errcheck(crate::types::cenv::math_pow(xf, yf), b"pow");
            }
        }
        _ => crate::lib::FATAL(b"illegal assignment operator %d", &[MsgArg::D(n as i64)]),
    }
    tempfree(&y);
    crate::tran::setfval(&x, xf);
    x
}

/// C `cat(Node **a, int q)` (run.c:1191-1218) — a[0] cat a[1].
///
/// Mirrors commit 994f5f0: the first `adjbuf` minlen is `n1 + 1` (the buffer
/// must never stay NULL for the terminator write when n2 == 0), and
/// `tempfree(x)` happens right after x's sval is copied, BEFORE `execute(a[1])`
/// runs (a use-after-free fix: a[1]'s evaluation can recycle x's temp cell).
pub fn cat(args: &[Slot], _q: i32) -> Cell {
    let x = execute_node(&args[0]);
    let xv = crate::tran::getsval(&x);
    let n1 = cstr_len(&xv);
    // C: adjbuf(&s, &ssz, n1 + 1, recsize, 0, "cat1"); memcpy(s, x->sval, n1)
    let mut s: Vec<u8> = Vec::with_capacity(n1 + 1);
    s.extend_from_slice(&xv[..n1]);
    // C: tempfree(x) — released BEFORE a[1] executes (commit 994f5f0's
    // use-after-free fix); xv is an owned snapshot so this is safe here.
    tempfree(&x);
    let y = execute_node(&args[1]);
    let yv = crate::tran::getsval(&y);
    let n2 = cstr_len(&yv);
    // C: adjbuf(&s, &ssz, n1 + n2 + 1, recsize, 0, "cat2"); memcpy(s + n1,
    // y->sval, n2) — s already holds n1 bytes; reserve room for n2 + the
    // terminator slot (the '\0' itself is implicit in the port's model).
    s.reserve(n2 + 1);
    s.extend_from_slice(&yv[..n2]);
    tempfree(&y);
    let z = gettemp();
    {
        let mut zb = z.borrow_mut();
        zb.sval = Sval::Str(s);
        zb.tval = Flags(STR);
    }
    z
}

// ---------------------------------------------------------------------------
// pastat / dopa2 / split (run.c:1625-1847)
// ---------------------------------------------------------------------------

/// C `pastat(Node **a, int n)` (run.c:1217-1231) — `a[0] { a[1] }`.
pub fn pastat(args: &[Slot], _n: i32) -> Cell {
    let x;
    if args[0].is_nil() {
        x = execute_node(&args[1]);
    } else {
        x = execute_node(&args[0]);
        if istrue(&x) {
            tempfree(&x);
            return execute_node(&args[1]);
        }
    }
    x
}

/// C `dopa2(Node **a, int n)` (run.c:1233-1254) — `a[0], a[1] { a[2] }`
/// (pat, pat statements); a[3] is the pair index into `g::pairstack`.
pub fn dopa2(args: &[Slot], _n: i32) -> Cell {
    let pair = crate::parse::ptoi(&args[3]);
    if crate::g::pairstack()[pair as usize] == 0 {
        let x = execute_node(&args[0]);
        if istrue(&x) {
            crate::g::pairstack()[pair as usize] = 1;
        }
        tempfree(&x);
    }
    if crate::g::pairstack()[pair as usize] == 1 {
        let x = execute_node(&args[1]);
        if istrue(&x) {
            crate::g::pairstack()[pair as usize] = 0;
        }
        tempfree(&x);
        return execute_node(&args[2]);
    }
    False()
}

/// C `split(Node **a, int nnn)` (run.c:1668-1851) — split(a[0], a[1],
/// a[2]); a[3] is the STRING/REGEXPR tag.  The full C logic incl. the
/// `//` (empty-regex) special case, the --csv branch (a[2] == NULL && CSV,
/// run.c:1752-1783: quoted/unquoted comma fields with doubled-quote
/// unescaping — a source with no separators still yields ONE field, e.g.
/// split("", a) → 1 empty element, verified vs the reference), the
/// whitespace FS (gated `!CSV`, so under --csv an explicit " " separator
/// falls through to the single-char branch), single-char FS (C commit
/// 11332a42: a literal '\n' in the source is ordinary field content — only
/// the separator ends a field), the per-utf-8-sequence empty FS (elements
/// are whole utf-8 sequences, not bytes; a leading ASCII digit element is
/// stored STR|NUM with atof's value) and the regular-expression path with
/// its trailing-empty-element rule.
pub fn split(args: &[Slot], _nnn: i32) -> Cell {
    let arg3type = crate::parse::ptoi(&args[3]);
    let y = execute_node(&args[0]); // source string
    // C strdup's the getsval result and scans the copy; here `content` is
    // that copy (C-string prefix) and `soff` the moving offset.
    let origs = crate::tran::getsval(&y);
    let content: Vec<u8> = origs[..cstr_len(&origs)].to_vec();
    let src_len = content.len();
    // C run.c (commit e8fd02a "Fix use-after-free in split") releases y right
    // after the strdup, because freesymtab(ap) below may wipe the very array
    // whose element cell y is (repro `BEGIN { a[1]="a b"; print split(a[1],a),
    // a[1],a[2] }`); `content` is that strdup copy, so y is dead from here on.
    // tempfree only recycles istemp cells (CVAR array-element cells are
    // untouched, mirroring C's tempfree macro).
    tempfree(&y);
    let mut soff: usize = 0;
    // separator selection (C run.c:1680-1691)
    let mut fs: Vec<u8> = if args[2].is_nil() {
        // C: fs = getsval(fsloc)
        let fsl = crate::g::fsloc().clone();
        let v = crate::tran::getsval(&fsl);
        v[..cstr_len(&v)].to_vec()
    } else if arg3type == tables::STRING {
        // split(str, arr, "string")
        let xc = execute_node(&args[2]);
        let xv = crate::tran::getsval(&xc);
        let v = xv[..cstr_len(&xv)].to_vec();
        tempfree(&xc);
        v
    } else if arg3type == tables::REGEXPR {
        // split(str, arr, /regexpr/); the separator text is a marker, the
        // Dfa lives in the slot
        b"(regexpr)".to_vec()
    } else {
        crate::lib::FATAL(b"illegal type of split", &[]);
    };
    let mut fs_is_regex = arg3type == tables::REGEXPR;
    let mut sep: u8 = fs.first().copied().unwrap_or(0);
    // C run.c:1692-1698: ap = execute(a[1]); freesymtab(ap); fresh table
    let ap = execute_node(&args[1]); // array name
    crate::tran::freesymtab(&ap);
    {
        let mut ab = ap.borrow_mut();
        ab.tval = Flags((ab.tval.0 & !STR) | ARR);
        ab.sval = Sval::Table(crate::tran::makesymtab(crate::types::NSYMTAB as usize));
    }
    let mut n: i32 = 0;
    // C run.c:1701-1706: split(s, a, //); arrange that it looks like an
    // empty separator
    if fs_is_regex
        && let Slot::Dfa(d) = &args[2]
        && cstr_len(&d.borrow().restr) == 0
    {
        // C: arg3type = 0 (read back only by the branch test below, which
        // uses fs_is_regex here); fs = ""; sep = 0
        fs.clear();
        fs_is_regex = false;
        sep = 0;
    }
    let tbl = split_table(&ap);
    // C: setsymtab(num, s/…, is_number ? result : 0.0, STR|NUM or STR, ap)
    let put_elem = |name: &[u8], val: &[u8]| {
        let mut result = 0.0;
        if crate::lib::is_number(val, &mut result) {
            crate::tran::setsymtab(Some(name), Some(val), result, STR | NUM, &tbl);
        } else {
            crate::tran::setsymtab(Some(name), Some(val), 0.0, STR, &tbl);
        }
    };
    let mut spdone = false;
    if soff < src_len && (cstr_len(&fs) > 1 || fs_is_regex) {
        // C run.c:1707-1745: regular-expression separator
        let pfa: Dfa = if fs_is_regex {
            match &args[2] {
                Slot::Dfa(d) => d.clone(),
                _ => unreachable!("REGEXPR split holds a Dfa"),
            }
        } else {
            let fsv = fs[..cstr_len(&fs)].to_vec();
            crate::b::makedfa(&fsv, true)
        };
        let tempstat = pfa.borrow().initstat;
        if crate::b::nematch(&pfa, &content[soff..]) != 0 {
            pfa.borrow_mut().initstat = 2;
            // C do { ... } while (nematch(pfa, s));
            loop {
                n += 1;
                let num = itoa_c(n);
                let pb = *crate::g::patbeg() as usize;
                let pl = *crate::g::patlen() as usize;
                put_elem(&num, &content[soff..soff + pb]);
                soff += pb + pl;
                // C run.c:1728-1734: if (*(patbeg+patlen-1) == '\0' ||
                // *s == '\0') { n++; store ""; reset initstat; goto spdone; }
                // (a match never counts the trailing NUL here — nematch
                // requires patlen > 0 real chars — so the first test is
                // reachable only for the impossible NUL-counting match;
                // both are written literally with offsets.)
                let last_is_nul = soff > src_len;
                let s_at_nul = soff >= src_len;
                if last_is_nul || s_at_nul {
                    n += 1;
                    let num = itoa_c(n);
                    put_elem(&num, b"");
                    pfa.borrow_mut().initstat = tempstat;
                    spdone = true;
                    break;
                }
                if crate::b::nematch(&pfa, &content[soff..]) == 0 {
                    break;
                }
            }
            if !spdone {
                // C run.c:1736-1737: bwk: has to be here to reset
                // (cf gsub and refldbld)
                pfa.borrow_mut().initstat = tempstat;
            }
        }
        if !spdone {
            n += 1;
            let num = itoa_c(n);
            put_elem(&num, &content[soff..]);
        }
    } else if args[2].is_nil() && *crate::g::csv() {
        // C run.c:1748-1779: CSV only if no explicit separator.  Reused
        // scratch buffer for building each field (C: malloc(strlen(s)); a
        // quoted field's doubled quotes only shrink the text, so the built
        // field never exceeds the consumed source bytes).
        let mut newt: Vec<u8> = Vec::with_capacity(src_len + 1);
        loop {
            newt.clear();
            n += 1; // C: n++ before the field parse — even for "" (1 field)
            if soff < src_len && content[soff] == b'"' {
                // C run.c:1753-1765: start of "..." — the inner loop runs
                // while *s != '\0'
                soff += 1; // s++ past the opening quote
                loop {
                    if soff >= src_len {
                        break; // C: *s == '\0' ends the inner loop
                    }
                    let c0 = content[soff];
                    if c0 == b'"' && soff + 1 < src_len && content[soff + 1] == b'"' {
                        soff += 2; // doubled quote
                        newt.push(b'"');
                    } else if c0 == b'"' && (soff + 1 >= src_len || content[soff + 1] == b',') {
                        soff += 1; // skip the closing quote
                        break;
                    } else {
                        newt.push(c0);
                        soff += 1;
                    }
                }
            } else {
                // C run.c:1766-1770: unquoted field
                while soff < src_len && content[soff] != b',' {
                    newt.push(content[soff]);
                    soff += 1;
                }
            }
            let num = itoa_c(n);
            put_elem(&num, &newt);
            // C run.c:1776-1777: if (*s++ == '\0') break; — s is at the
            // field's ',' or NUL terminator
            if soff >= src_len {
                break;
            }
            soff += 1; // consume the ','
        }
    } else if !*crate::g::csv() && sep == b' ' {
        // C run.c:1781-1803: default whitespace splitting (not under --csv)
        loop {
            // #define ISWS(c) ((c)==' ' || (c)=='\t' || (c)=='\n')
            while soff < src_len && matches!(content[soff], b' ' | b'\t' | b'\n') {
                soff += 1;
            }
            if soff >= src_len {
                break;
            }
            n += 1;
            let start = soff;
            while soff < src_len && !matches!(content[soff], b' ' | b'\t' | b'\n') {
                soff += 1;
            }
            let num = itoa_c(n);
            put_elem(&num, &content[start..soff]);
        }
    } else if sep == 0 {
        // C run.c:1805-1820: split(s, a, "") => 1 utf-8 seq/element (each
        // element is a whole sequence — C: s += u8_nextlen(s)); a leading
        // ASCII digit makes the element numeric with atof's value.
        while soff < src_len {
            let seq = u8_nextlen(&content[soff..]);
            n += 1;
            let num = itoa_c(n);
            let buf = &content[soff..soff + seq];
            if crate::types::cenv::isdigit(buf[0]) {
                // C: if (isdigit((uschar)buf[0])) setsymtab(num, buf,
                // atof(buf), STR|NUM, ...) — a digit is a 1-byte
                // sequence, so atof parses it as its own value.
                let mut result = 0.0;
                crate::lib::is_number(buf, &mut result); // atof semantics
                crate::tran::setsymtab(Some(&num), Some(buf), result, STR | NUM, &tbl);
            } else {
                crate::tran::setsymtab(Some(&num), Some(buf), 0.0, STR, &tbl);
            }
            soff += seq;
        }
    } else if soff < src_len {
        // C run.c:1826-1843: single-char FS. C commit 11332a42 "scan bug
        // [newline] in split in the case the separator is a single
        // character": a '\n' is ordinary field content — the scan stops
        // only at sep (NUL is modeled by the `soff < src_len` guard).
        loop {
            n += 1;
            let start = soff;
            while soff < src_len && content[soff] != sep {
                soff += 1;
            }
            let num = itoa_c(n);
            put_elem(&num, &content[start..soff]);
            if soff >= src_len {
                break; // C: if (*s++ == '\0') break;
            }
            soff += 1; // consume the separator
        }
    }
    tempfree(&ap);
    let x = gettemp();
    x.borrow_mut().tval = Flags(NUM);
    x.borrow_mut().fval = n as Awkfloat;
    x
}

/// The array cell's table Rc (split's `(Array *) ap->sval`).
fn split_table(ap: &Cell) -> crate::types::Array {
    match &ap.borrow().sval {
        Sval::Table(t) => t.clone(),
        _ => unreachable!("split array is ARR"),
    }
}

/// C `snprintf(num, sizeof(num), "%d", n)` — decimal field/element names.
fn itoa_c(n: i32) -> BStr {
    n.to_string().into_bytes()
}

// ---------------------------------------------------------------------------
// condexpr / ifstat / whilestat / dostat / forstat / instat (run.c:1849-1970)
// ---------------------------------------------------------------------------

/// C `condexpr(Node **a, int n)` (run.c:1398-1411) — a[0] ? a[1] : a[2].
pub fn condexpr(args: &[Slot], _n: i32) -> Cell {
    let x = execute_node(&args[0]);
    if istrue(&x) {
        tempfree(&x);
        execute_node(&args[1])
    } else {
        tempfree(&x);
        execute_node(&args[2])
    }
}

/// C `ifstat(Node **a, int n)` (run.c:1413-1426) — if (a[0]) a[1]; else
/// a[2].
pub fn ifstat(args: &[Slot], _n: i32) -> Cell {
    let x = execute_node(&args[0]);
    if istrue(&x) {
        tempfree(&x);
        execute_node(&args[1])
    } else if !args[2].is_nil() {
        tempfree(&x);
        execute_node(&args[2])
    } else {
        x
    }
}

/// C `whilestat(Node **a, int n)` (run.c:1428-1446) — while (a[0]) a[1].
pub fn whilestat(args: &[Slot], _n: i32) -> Cell {
    loop {
        let x = execute_node(&args[0]);
        if !istrue(&x) {
            return x;
        }
        tempfree(&x);
        let x = execute_node(&args[1]);
        if crate::types::isbreak(&x) {
            return True();
        }
        if isnext(&x) || crate::types::isexit(&x) || crate::types::isret(&x) {
            return x;
        }
        tempfree(&x);
    }
}

/// C `dostat(Node **a, int n)` (run.c:1448-1464) — do a[0]; while (a[1]).
pub fn dostat(args: &[Slot], _n: i32) -> Cell {
    loop {
        let x = execute_node(&args[0]);
        if crate::types::isbreak(&x) {
            return True();
        }
        if isnext(&x) || crate::types::isexit(&x) || crate::types::isret(&x) {
            return x;
        }
        tempfree(&x);
        let x = execute_node(&args[1]);
        if !istrue(&x) {
            return x;
        }
        tempfree(&x);
    }
}

/// C `forstat(Node **a, int n)` (run.c:1466-1487) — for (a[0]; a[1]; a[2])
/// a[3].
pub fn forstat(args: &[Slot], _n: i32) -> Cell {
    let x = execute_node(&args[0]);
    tempfree(&x);
    loop {
        if !args[1].is_nil() {
            let x = execute_node(&args[1]);
            if !istrue(&x) {
                return x;
            }
            tempfree(&x);
        }
        let x = execute_node(&args[3]);
        if crate::types::isbreak(&x) {
            // turn off break
            return True();
        }
        if isnext(&x) || crate::types::isexit(&x) || crate::types::isret(&x) {
            return x;
        }
        tempfree(&x);
        let x = execute_node(&args[2]);
        tempfree(&x);
    }
}

/// C `instat(Node **a, int n)` (run.c:1489-1519) — `for (a[0] in a[1])
/// a[2]`: walk the array's hash buckets in table order (this routine knows
/// too much), assigning each element name to the loop variable.  The table
/// Rc is re-read per access so body-induced rehash behaves exactly like C's
/// live `tp->size`/`tp->tab` reads.
pub fn instat(args: &[Slot], _n: i32) -> Cell {
    let vp = execute_node(&args[0]);
    let arrayp = execute_node(&args[1]);
    if !isarr(&arrayp) {
        return True();
    }
    let tp: crate::types::Array = match &arrayp.borrow().sval {
        Sval::Table(t) => t.clone(),
        _ => unreachable!("isarr"),
    };
    tempfree(&arrayp);
    let mut i: usize = 0;
    loop {
        let size = tp.borrow().size;
        if i >= size {
            break;
        }
        let head = tp.borrow().tab[i].clone();
        let mut cp = head;
        while let Some(c) = cp {
            crate::tran::setsval(&vp, &c.borrow().nval);
            let ncp = c.borrow().cnext.clone();
            let x = execute_node(&args[2]);
            if crate::types::isbreak(&x) {
                tempfree(&vp);
                return True();
            }
            if isnext(&x) || crate::types::isexit(&x) || crate::types::isret(&x) {
                tempfree(&vp);
                return x;
            }
            tempfree(&x);
            cp = ncp;
        }
        i += 1;
    }
    True()
}

// ---------------------------------------------------------------------------
// case conversion (run.c:1972-2053) — nawk_convert and its C-static
// wrappers; the wide-character path is segmented with the locale's mblen
// and decoded as the locale's multibyte encoding (UTF-8 on the supported
// locales; see the module-doc CONTRACT-NOTE).
// ---------------------------------------------------------------------------

/// C `static char *nawk_convert(const char *s, int (*fun_c)(int), wint_t
/// (*fun_wc)(wint_t))` (run.c:1972-2024) — toupper/tolower builtin bodies.
/// Returns a fresh byte string (the C caller frees it after setsval).
/// Since the Oct-2023 fix the multibyte-window size is the startup-
/// captured global (C run.c:1980 `const size_t sz = awk_mb_cur_max;`),
/// not the live-locale MB_CUR_MAX macro.
fn nawk_convert(s: &[u8], fun_c: fn(u8) -> u8, fun_wc: fn(u32) -> u32) -> BStr {
    let s = &s[..cstr_len(s)];
    if *crate::g::awk_mb_cur_max() == 1 {
        // C run.c:1983-1989: single-byte locale → per-byte conversion
        let mut buf: Vec<u8> = Vec::with_capacity(s.len());
        for &b in s {
            buf.push(fun_c(b));
        }
        return buf;
    }
    // C run.c:1990-2023: multibyte path.  Upper/lower characters may be
    // shorter/longer: worst case sz bytes per input char.
    let sz = *crate::g::awk_mb_cur_max();
    let mut buf: Vec<u8> = Vec::with_capacity(s.len() * sz + 1);
    let mut rest = s;
    loop {
        // The C loop stops when mbtowc's window reaches the string's
        // terminating NUL (mbtowc then returns 0); here the content has no
        // NUL, so an exhausted `rest` is the same clean end.  (mblen on an
        // empty slice returns -1, unlike mbtowc's 0 — the C never makes
        // that call.)
        if rest.is_empty() {
            break;
        }
        // C: n = mbtowc(&wc, ps, sz); n > 0 && n != -1 && n != -2
        let n = crate::types::cenv::mblen(rest);
        if n <= 0 {
            // C: *pbuf = '\0'; if (n) FATAL("illegal byte sequence %s", s)
            crate::lib::FATAL(b"illegal byte sequence %s", &[MsgArg::S(s.to_vec())]);
        }
        let nb = n as usize;
        let wc = decode_mb_char(&rest[..nb]);
        // C: n = wctomb(pbuf, fun_wc(wc)); if (n == -1) FATAL("illegal
        // wide character %s", s)
        let up = fun_wc(wc);
        match encode_mb_char(up) {
            Some(bytes) => buf.extend_from_slice(&bytes),
            None => crate::lib::FATAL(b"illegal wide character %s", &[MsgArg::S(s.to_vec())]),
        }
        rest = &rest[nb..];
    }
    buf
}

/// Decode one multibyte character (UTF-8 on the multibyte locales this
/// port supports; see the module doc).  Unrecoverable sequences were
/// rejected by mblen already.
fn decode_mb_char(bytes: &[u8]) -> u32 {
    match std::str::from_utf8(bytes) {
        Ok(t) => match t.chars().next() {
            Some(c) => c as u32,
            None => 0,
        },
        Err(_) => 0,
    }
}

/// Encode one wide character back to UTF-8 (the wctomb counterpart).
fn encode_mb_char(wc: u32) -> Option<Vec<u8>> {
    char::from_u32(wc).map(|c| {
        let mut b = [0u8; 4];
        c.encode_utf8(&mut b).as_bytes().to_vec()
    })
}

/// C `static char *nawk_toupper(const char *s)` (run.c:2045-2048).
fn nawk_toupper(s: &[u8]) -> BStr {
    nawk_convert(s, crate::types::cenv::toupper, crate::types::cenv::towupper)
}

/// C `static char *nawk_tolower(const char *s)` (run.c:2050-2053).
fn nawk_tolower(s: &[u8]) -> BStr {
    nawk_convert(s, crate::types::cenv::tolower, crate::types::cenv::towlower)
}

// ---------------------------------------------------------------------------
// bltin (run.c:2057-2175)
// ---------------------------------------------------------------------------

/// C `bltin(Node **a, int n)` (run.c:2057-2175) — builtin functions; a[0]
/// is the FLENGTH..FFLUSH code, a[1] the chained argument list (a bare
/// rectonode for no-argument builtins).  Head C (run.c:2064, commit
/// d11704b3) writes `Awkfloat u = 0;` to silence a g++
/// maybe-uninitialized warning — behaviorally void: every arm that
/// reaches the tail `setfval(x, u)` assigns u (FTOUPPER/FTOLOWER return
/// early and the default arm FATALs noreturn), so the mirror's
/// `let u: Awkfloat;` (run.rs:3076) with definite assignment in every
/// arm is equivalent.
pub fn bltin(args: &[Slot], _n: i32) -> Cell {
    let t = crate::parse::ptoi(&args[0]);
    let arg1 = node_of(&args[1]).expect("BLTIN argument list");
    let x = execute(Some(arg1.clone()));
    let mut nextarg = next_of(&arg1);
    let u: Awkfloat;
    match t {
        crate::types::FLENGTH => {
            if isarr(&x) {
                // C run.c:2073-2075: GROT. should be a function
                let tbl = match &x.borrow().sval {
                    Sval::Table(tb) => tb.clone(),
                    _ => unreachable!("isarr"),
                };
                u = tbl.borrow().nelem as Awkfloat;
            } else {
                // C run.c:2076: u = u8_strlen(getsval(x)) — utf-8
                // sequences, not bytes (the CSV-merge change)
                let sv = crate::tran::getsval(&x);
                u = u8_strlen(&sv) as Awkfloat;
            }
        }
        crate::types::FLOG => {
            crate::types::cenv::errno_clear();
            u = crate::lib::errcheck(
                crate::types::cenv::math_log(crate::tran::getfval(&x)),
                b"log",
            );
        }
        crate::types::FINT => {
            // C: modf(getfval(x), &u) — the integer part
            u = crate::tran::getfval(&x).trunc();
        }
        crate::types::FEXP => {
            crate::types::cenv::errno_clear();
            u = crate::lib::errcheck(
                crate::types::cenv::math_exp(crate::tran::getfval(&x)),
                b"exp",
            );
        }
        crate::types::FSQRT => {
            crate::types::cenv::errno_clear();
            u = crate::lib::errcheck(
                crate::types::cenv::math_sqrt(crate::tran::getfval(&x)),
                b"sqrt",
            );
        }
        crate::types::FSIN => u = crate::tran::getfval(&x).sin(),
        crate::types::FCOS => u = crate::tran::getfval(&x).cos(),
        crate::types::FATAN => {
            if nextarg.is_none() {
                crate::lib::WARNING(b"atan2 requires two arguments; returning 1.0", &[]);
                u = 1.0;
            } else {
                let y = execute(nextarg.clone());
                u = crate::tran::getfval(&x).atan2(crate::tran::getfval(&y));
                tempfree(&y);
                let na = nextarg.clone();
                nextarg = na.and_then(|nd| next_of(&nd));
            }
        }
        crate::types::FSYSTEM => {
            // C run.c:2109-2126: fflush(stdout); estatus = status = system(getsval(x));
            // decode into estatus when status != -1; system() == -1 → estatus == -1
            // → u = -1 (commit 0096fa6 "Fix after review comment.").
            fflush_stdout_global();
            let cmd = crate::tran::getsval(&x);
            let cmd = cmd[..cstr_len(&cmd)].to_vec();
            u = awk_system_status(&cmd);
        }
        crate::types::FRAND => {
            // C run.c:2126-2135 (FRAND arm of bltin): random() returns
            // numbers in [0..2^31-1]; to get a number in [0, 1), divide it
            // by 2^31 — 0x80000000, exact if Awkfloat is wide enough — and
            // re-draw while u >= 1.0 in case Awkfloat is narrow (do-while).
            // Commit 2648395d restored this divisor after 04b13ebe's RAND_MAX
            // (2^31-1 == 2147483647) change was reverted.
            u = loop {
                let d = crate::types::cenv::random() as Awkfloat / 2147483648.0;
                if d < 1.0 {
                    break d;
                }
            };
        }
        crate::types::FSRAND => {
            // C run.c:1676-1685
            let u0: Awkfloat = if crate::types::isrec(&x) {
                // no argument provided → time
                let now = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_secs())
                    .unwrap_or(0);
                now as Awkfloat
            } else {
                crate::tran::getfval(&x)
            };
            let tmp = u0;
            crate::types::cenv::srandom(crate::printfmt::cvttsd2usi(u0) as u32);
            u = *crate::g::srand_seed();
            *crate::g::srand_seed() = tmp;
        }
        crate::types::FTOUPPER | crate::types::FTOLOWER => {
            let sv = crate::tran::getsval(&x);
            let buf = if t == crate::types::FTOUPPER {
                nawk_toupper(&sv)
            } else {
                nawk_tolower(&sv)
            };
            tempfree(&x);
            let x = gettemp();
            crate::tran::setsval(&x, &buf);
            return x;
        }
        crate::types::FFLUSH => {
            // C run.c:1697-1704
            let sv = crate::tran::getsval(&x);
            if crate::types::isrec(&x) || sv.is_empty() {
                flush_all(); // fflush() or fflush("") → all
                u = 0.0;
            } else if let Some(fp) = openfile(crate::types::FFLUSH, &sv[..cstr_len(&sv)], None) {
                u = fp.borrow_mut().fflush() as Awkfloat;
            } else {
                u = -1.0; // C: EOF
            }
        }
        _ => crate::lib::FATAL(b"illegal function type %d", &[MsgArg::D(t as i64)]),
    }
    tempfree(&x);
    let x = gettemp();
    crate::tran::setfval(&x, u);
    if nextarg.is_some() {
        crate::lib::WARNING(b"warning: function has too many arguments", &[]);
        while let Some(nd) = nextarg.clone() {
            let y = execute(Some(nd.clone()));
            tempfree(&y);
            nextarg = next_of(&nd);
        }
    }
    x
}

/// C `system(getsval(x))` semantics (run.c:2109-2126): run `sh -c cmd`, wait,
/// and decode the wait status exactly like awk does: WIFEXITED → the exit
/// code, WIFSIGNALED → signal + 256 (+256 more when core dumped), anything
/// else → 0; a failed spawn/wait reports -1 (estatus = status = system(): when
/// system() returns -1, estatus = -1 and u = -1, per commit 0096fa6 "Fix after
/// review comment."; unit 230a480's behaviour was estatus-stays-0).
fn awk_system_status(cmd: &[u8]) -> Awkfloat {
    // C run.c's FSYSTEM arm (run.c:2111, commit 0096fa6) calls libc system(),
    // whose contract (glibc and Darwin alike) is: fork, then the child
    // execs `/bin/sh` by ABSOLUTE path with argv[0] = "sh" (execl("/bin/sh",
    // "sh", "-c", cmd)).  The mirror must therefore not resolve "sh" through
    // PATH: under a stripped PATH (env -i PATH="") the C reference still
    // runs /bin/sh (e.g. prints 42 for `exit 42`), and resolving PATH's
    // first sh could run a different shell than C and diverge stderr
    // diagnostics.  argv[0] stays the literal "sh" — dash's not-found
    // diagnostics print that argv0 ("sh: 1: <cmd>: not found", pinned
    // byte-for-byte by tests/tester_system.rs sy07).
    let mut command = std::process::Command::new("/bin/sh");
    #[cfg(unix)]
    {
        // glibc/Darwin system() execs /bin/sh with argv[0] = "sh".
        use std::os::unix::process::CommandExt;
        command.arg0("sh");
    }
    let mut child = match command
        .arg("-c")
        .arg(std::ffi::OsStr::from_bytes(cmd))
        .stdin(std::process::Stdio::inherit())
        .stdout(std::process::Stdio::inherit())
        .stderr(std::process::Stdio::inherit())
        .spawn()
    {
        Ok(c) => c,
        // C run.c:2111-2124: spawn failure → system() returns -1 → the
        // `status != -1` guard skips the decode and estatus keeps the -1 from
        // `estatus = status = system()`, so `u = estatus` = -1 (commit 0096fa6
        // "Fix after review comment."; unit 230a480's behaviour was
        // estatus-stays-0).
        Err(_) => return -1.0,
    };
    match child.wait() {
        // C run.c:2111-2124: waitpid failure → system() returns -1 → the
        // `status != -1` guard skips the decode and `u = estatus` = -1
        // (commit 0096fa6 "Fix after review comment."; unit 230a480's
        // behaviour was estatus-stays-0).
        Err(_) => -1.0,
        Ok(st) => {
            if let Some(code) = st.code() {
                code as Awkfloat // WIFEXITED → WEXITSTATUS
            } else if let Some(sig) = st.signal() {
                // WIFSIGNALED → WTERMSIG + 256 (+ 256 if core dumped)
                let mut u = (sig + 256) as Awkfloat;
                #[cfg(unix)]
                {
                    use std::os::unix::process::ExitStatusExt;
                    if st.core_dumped() {
                        u += 256.0;
                    }
                }
                u
            } else {
                0.0 // something else?!?
            }
        }
    }
}

// ---------------------------------------------------------------------------
// printstat / nullproc (run.c:2177-2202)
// ---------------------------------------------------------------------------

/// C `printstat(Node **a, int n)` (run.c:1721-1745) — `print a[0]` (the
/// chained prarg), with a[1] the redirection operator int and a[2] the file
/// expression.  Values are written with print-string semantics (OFMT),
/// separated by OFS and terminated by ORS; redirected output is flushed;
/// any stream error is a FATAL.
pub fn printstat(args: &[Slot], _n: i32) -> Cell {
    let fp: Rc<RefCell<AwkFile>> = if args[1].is_nil() {
        stdout_stream() // C: fp = stdout
    } else {
        let mode = crate::parse::ptoi(&args[1]);
        let tgt = node_of(&args[2]).expect("PRINT redirection target");
        redirect(mode, &tgt)
    };
    let mut cur = node_of(&args[0]);
    while let Some(xn) = cur.clone() {
        let y = execute(Some(xn.clone()));
        let ps = crate::tran::getpssval(&y);
        fp.borrow_mut().write(&ps[..cstr_len(&ps)]);
        tempfree(&y);
        let has_next = next_of(&xn).is_some();
        let sep = if has_next {
            // C: fputs(getsval(ofsloc), fp)
            let c = crate::g::ofsloc().clone();
            crate::tran::getsval(&c)
        } else {
            // C: fputs(getsval(orsloc), fp)
            let c = crate::g::orsloc().clone();
            crate::tran::getsval(&c)
        };
        fp.borrow_mut().write(&sep[..cstr_len(&sep)]);
        cur = next_of(&xn);
    }
    if !args[1].is_nil() {
        fp.borrow_mut().fflush();
    }
    if fp.borrow().ferror() {
        let nm = filename(&fp);
        crate::lib::FATAL(b"write error on %s", &[MsgArg::S(nm)]);
    }
    True()
}

/// C `nullproc(Node **a, int n)` (run.c:1747-1750) — the proctab filler for
/// non-executable tokens.  C returns NULL (0); execute() never dispatches
/// to it (notlegal catches those tokens first, run.c:162-163), and the
/// Rust port models C's NULL Cell as [`True`] — the same value C's
/// `execute(NULL)` would produce if such a node were ever reached
/// (run.c:150-151).
pub fn nullproc(_args: &[Slot], _n: i32) -> Cell {
    True()
}

// ---------------------------------------------------------------------------
// files[] table: stdinit / openfile / filename / redirect (run.c:1753-1861)
// ---------------------------------------------------------------------------

/// C `redirect(int a, Node *b)` (run.c:1753-1766) — resolve the redirection
/// target expression and open the stream; a failed open is a FATAL.
pub fn redirect(a: i32, b: &Node) -> Rc<RefCell<AwkFile>> {
    let x = execute(Some(b.clone()));
    let fname = crate::tran::getsval(&x);
    let fname = fname[..cstr_len(&fname)].to_vec();
    let fp = openfile(a, &fname, None);
    if fp.is_none() {
        crate::lib::FATAL(b"can't open file %s", &[MsgArg::S(fname)]);
    }
    tempfree(&x);
    fp.expect("checked above")
}

/// C `static void stdinit(void)` (run.c:2232-2247): build the files table
/// (FOPEN_MAX entries) and bind slots 0-2 to the process standard streams
/// ("/dev/stdin" LT, "/dev/stdout" GT, "/dev/stderr" GT).  C callocs the
/// table (FATAL `"can't allocate file memory for %zu files"` on failure —
/// unreachable); run() calls this before executing.
fn stdinit() {
    let mut tbl: Vec<FileEnt> = (0..FOPEN_MAX)
        .map(|_| FileEnt {
            fp: None,
            fname: None,
            mode: 0,
        })
        .collect();
    tbl[0] = FileEnt {
        fp: Some(stdin_stream()),
        fname: Some(b"/dev/stdin".to_vec()),
        mode: tables::LT,
    };
    tbl[1] = FileEnt {
        fp: Some(stdout_stream()),
        fname: Some(b"/dev/stdout".to_vec()),
        mode: tables::GT,
    };
    tbl[2] = FileEnt {
        fp: Some(stderr_stream()),
        fname: Some(b"/dev/stderr".to_vec()),
        mode: tables::GT,
    };
    *files() = tbl;
    *nfiles() = FOPEN_MAX;
}

/// C `openfile(int a, const char *us, bool *pnewflag)` (run.c:2256-2322) —
/// find or create the stream for file name `us` under redirection mode `a`
/// (GT/APPEND/'|'/LE/LT, or FFLUSH = flush-by-name).  Returns None when the
/// open fails or when FFLUSH finds no matching slot (C's NULL).
///
/// Commit ed43b8f6 ("fix issue #249 don't try to read or write a directory")
/// made openfile refuse to open streams on *existing directories* for the
/// three direct-file modes (LT/GT/APPEND): C now stats the name and returns
/// NULL without calling fopen when `stat == 0 && S_ISDIR`.  (Previously
/// `fopen(dir, "r")` succeeded on Linux and the first read latched EISDIR on
/// the stream — the pre-fix emulation that error-latched on first read is
/// gone; the directory is now rejected before any stream exists, so `getline
/// < dir` yields -1 with no slot and no later "i/o error occurred" WARNING.)
pub fn openfile(a: i32, us: &[u8], pnewflag: Option<&mut bool>) -> Option<Rc<RefCell<AwkFile>>> {
    let s: &[u8] = &us[..cstr_len(us)];
    if s.is_empty() {
        crate::lib::FATAL(b"null file name in print or getline", &[]);
    }
    // C run.c:2267-2274: reuse an existing slot with the same name opened in
    // a compatible mode (FFLUSH matches any mode).
    let nf = *nfiles();
    for i in 0..nf {
        let (fname, mode, fp) = {
            let f = files();
            let e = &f[i];
            (e.fname.clone(), e.mode, e.fp.clone())
        };
        let Some(fname) = fname else { continue };
        if !crate::types::cstr_eq(&fname, s) {
            continue;
        }
        if a == mode || (a == tables::APPEND && mode == tables::GT) || a == crate::types::FFLUSH {
            if let Some(pn) = pnewflag {
                *pn = false;
            }
            return fp;
        }
    }
    if a == crate::types::FFLUSH {
        // didn't find it, so don't create it!
        return None;
    }
    // find a free slot, growing the table by FOPEN_MAX when needed
    // (C run.c:2277-2289; the realloc-failure FATAL "cannot grow files for
    // %s and %zu files" is unreachable with Vec growth).
    let mut slot: usize = nf;
    for i in 0..nf {
        let fp = files()[i].fp.clone();
        if fp.is_none() {
            slot = i;
            break;
        }
    }
    if slot >= nf {
        let nnf = nf + FOPEN_MAX;
        files().resize(
            nnf,
            FileEnt {
                fp: None,
                fname: None,
                mode: 0,
            },
        );
        *nfiles() = nnf;
    }
    // C run.c:2291: fflush(stdout) — force a semblance of order
    fflush_stdout_global();
    // C run.c:2293-2296 (fix commit ed43b8f6, issue #249): don't try to read
    // or write a directory — for LT/GT/APPEND, if stat(s) == 0 and the file
    // is a directory (S_ISDIR), return NULL (None) without creating a
    // stream.  std::fs::metadata is the stat(2) analogue (follows symlinks);
    // any stat failure (e.g. ENOENT) falls through to the fopen attempt.
    if (a == tables::LT || a == tables::GT || a == tables::APPEND)
        && std::fs::metadata(std::ffi::OsStr::from_bytes(s))
            .map(|m| m.is_dir())
            .unwrap_or(false)
    {
        return None;
    }
    let mut m = a;
    let fp: Option<Rc<RefCell<AwkFile>>> = if a == tables::GT {
        AwkFile::open_write(s) // fopen(s, "w")
    } else if a == tables::APPEND {
        m = tables::GT; // so can mix > and >>
        AwkFile::open_append(s) // fopen(s, "a")
    } else if a == b'|' as i32 {
        AwkFile::popen_write(s) // output pipe
    } else if a == tables::LE {
        AwkFile::popen_read(s) // input pipe
    } else if a == tables::LT {
        // "-" is stdin
        if crate::types::cstr_eq(s, b"-") {
            Some(stdin_stream())
        } else {
            AwkFile::open_read(s) // fopen(s, "r")
        }
    } else {
        crate::lib::FATAL(b"illegal redirection %d", &[MsgArg::D(a as i64)]);
    };
    if let Some(f) = &fp {
        // C run.c:2312-2321: fill the slot (fname copy, mode, pnewflag).
        files()[slot].fname = Some(s.to_vec());
        files()[slot].fp = Some(f.clone());
        files()[slot].mode = m;
        if let Some(pn) = pnewflag {
            *pn = true;
        }
    }
    fp
}

/// C `filename(FILE *fp)` (run.c:2324-2332): the registered name of the
/// stream, "???" when it is not in the files table.
pub fn filename(fp: &Rc<RefCell<AwkFile>>) -> BStr {
    let nf = *nfiles();
    for i in 0..nf {
        let (e_fp, e_fname) = {
            let f = files();
            let e = &f[i];
            (e.fp.clone(), e.fname.clone())
        };
        if let Some(e) = e_fp
            && Rc::ptr_eq(&e, fp)
        {
            return e_fname.unwrap_or_default();
        }
    }
    b"???".to_vec()
}

// ---------------------------------------------------------------------------
// closefile / closeall / flush_all (run.c:2319-2396)
// ---------------------------------------------------------------------------

/// The error-report half shared by closefile/closeall (the December-2021
/// fix commit): flush output streams first, then classify a latched error:
/// FATAL `"write error on %s"` when a GT non-stderr or '|' stream failed,
/// WARNING `"i/o error occurred on %s"` otherwise.
///
/// Returns whether the flush/ferror inspection FATALed (never — FATAL does
/// not return), i.e. the caller continues normally when no error was
/// latched.  C run.c:1875-1883 / 1913-1921.
fn flush_and_check_error(fp: &Rc<RefCell<AwkFile>>, mode: i32, fname: &[u8]) {
    if mode == tables::GT || mode == b'|' as i32 {
        fp.borrow_mut().fflush();
    }
    if fp.borrow().ferror() {
        let is_stderr = fp.borrow().stdio == Some(StdioSlot::Stderr);
        if (mode == tables::GT && !is_stderr) || mode == b'|' as i32 {
            crate::lib::FATAL(b"write error on %s", &[MsgArg::S(fname.to_vec())]);
        } else {
            crate::lib::WARNING(b"i/o error occurred on %s", &[MsgArg::S(fname.to_vec())]);
        }
    }
}

/// C `closefile(Node **a, int n)` (run.c:1863-1903) — the awk `close(x)`
/// builtin, with the December-2021 semantics: flush + ferror classification
/// (see [`flush_and_check_error`]), freopen("/dev/null") for the standard
/// streams, pclose/fclose otherwise, and WARNING (not FATAL) when the close
/// itself fails.  Returns a temp cell holding `stat ? -1.0 : 0.0`.
pub fn closefile(args: &[Slot], _n: i32) -> Cell {
    let x = execute_node(&args[0]);
    let name = crate::tran::getsval(&x);
    let name = name[..cstr_len(&name)].to_vec();
    let mut stat = true;
    let nf = *nfiles();
    for i in 0..nf {
        let (fname, fp, mode) = {
            let f = files();
            let e = &f[i];
            (e.fname.clone(), e.fp.clone(), e.mode)
        };
        let Some(fname) = fname else { continue };
        if !crate::types::cstr_eq(&name, &fname) {
            continue;
        }
        let Some(fpfp) = fp else { continue };
        // C run.c:1875-1883 (the Dec-2021 fix)
        flush_and_check_error(&fpfp, mode, &fname);
        // C run.c:1884-1890
        if fpfp.borrow().stdio.is_some() {
            // freopen("/dev/null", "r+", fp) == NULL → stat
            stat = fpfp.borrow_mut().freopen_devnull();
        } else if mode == b'|' as i32 || mode == tables::LE {
            stat = fpfp.borrow_mut().pclose();
        } else {
            stat = fpfp.borrow_mut().fclose();
        }
        if stat {
            crate::lib::WARNING(
                b"i/o error occurred closing %s",
                &[MsgArg::S(fname.clone())],
            );
        }
        // C run.c:1893-1895 (Mar-2022 fix, commit 240201426090): closefile
        // now unconditionally xfree(files[i].fname) for every matched slot —
        // stdinit heap-allocates the stdio slots' fnames via tostring — then
        // NULLs fname and fp.  Rust drops the owned Vec when clearing the
        // slot: same semantics, memory handled by ownership.
        {
            let mut f = files();
            f[i].fname = None;
            f[i].fp = None;
        }
        break;
    }
    tempfree(&x);
    let x = gettemp();
    crate::tran::setfval(&x, if stat { -1.0 } else { 0.0 });
    x
}

/// C `closeall(void)` (run.c:1905-1932): flush + ferror-classify every open
/// slot (skipping the standard streams after the check, which C's
/// `continue` does before any pclose/fclose), pclose pipes and fclose
/// files, WARNING `"i/o error occurred while closing %s"` on failure (the
/// Dec-2021 fix — this was FATAL before).  Does not clear the table.
pub fn closeall() {
    let nf = *nfiles();
    for i in 0..nf {
        let (fname, fp, mode) = {
            let f = files();
            let e = &f[i];
            (e.fname.clone(), e.fp.clone(), e.mode)
        };
        let Some(fpfp) = fp else { continue };
        let fname = fname.unwrap_or_default();
        flush_and_check_error(&fpfp, mode, &fname);
        if fpfp.borrow().stdio.is_some() {
            // C run.c:1922-1924: stdin/stdout/stderr → continue
            continue;
        }
        let stat = if mode == b'|' as i32 || mode == tables::LE {
            fpfp.borrow_mut().pclose()
        } else {
            fpfp.borrow_mut().fclose()
        };
        if stat {
            crate::lib::WARNING(b"i/o error occurred while closing %s", &[MsgArg::S(fname)]);
        }
    }
}

/// C `static void flush_all(void)` (run.c:1934-1941): fflush every open
/// slot (the `flush()`/`flush("")` builtin body).
fn flush_all() {
    let nf = *nfiles();
    for i in 0..nf {
        let fp = files()[i].fp.clone();
        if let Some(f) = fp {
            f.borrow_mut().fflush();
        }
    }
}

// ---------------------------------------------------------------------------
// dosub / backsub (run.c:2400-2576)
// ---------------------------------------------------------------------------

#[allow(clippy::too_many_arguments)]
/// C `void backsub(char **pb_ptr, const char **sptr_ptr)` (run.c:2539-2574)
/// — handle `\\&` variations in a replacement string.  `sptr[0] == '\\'`
/// on entry; writes to `buf[*pb]` and advances both cursors.  The
/// POSIXLY_CORRECT environment snapshot is taken once, like C (run.c:2546-
/// 2549).  The byte at `sptr + i` reads 0 past the end (the implicit NUL).
fn backsub(buf: &mut [u8], pb: &mut usize, s: &[u8], sptr: &mut usize) {
    if *backsub_first() {
        *backsub_first() = false;
        *backsub_do_posix() = std::env::var_os("POSIXLY_CORRECT").is_some();
    }
    let do_posix = *backsub_do_posix();
    let at = |i: usize| -> u8 {
        let p = *sptr + i;
        if p < s.len() { s[p] } else { 0 }
    };
    if at(1) == b'\\' {
        if at(2) == b'\\' && at(3) == b'&' {
            // \\\& -> \&  (run.c:2552-2555)
            buf[*pb] = b'\\';
            buf[*pb + 1] = b'&';
            *pb += 2;
            *sptr += 4;
        } else if at(2) == b'&' {
            // \\& -> \ + matched: leave the '&' for the caller's loop
            // (run.c:2556-2558)
            buf[*pb] = b'\\';
            *pb += 1;
            *sptr += 2;
        } else if do_posix {
            // \\x -> \x  (run.c:2559-2561)
            buf[*pb] = at(1);
            *pb += 1;
            *sptr += 2;
        } else {
            // \\x -> \\x  (run.c:2562-2565)
            buf[*pb] = at(0);
            buf[*pb + 1] = at(1);
            *pb += 2;
            *sptr += 2;
        }
    } else if at(1) == b'&' {
        // \& -> literal &  (run.c:2566-2568)
        buf[*pb] = at(1);
        *pb += 1;
        *sptr += 2;
    } else {
        // literal backslash  (run.c:2569-2570)
        buf[*pb] = at(0);
        *pb += 1;
        *sptr += 1;
    }
}

/// C's per-char `adjbuf(5+pb-buf, recsize, &pb, "dosub")` growth sites in
/// dosub: ensure `need` writable bytes.  The caller's `bufsz` mirrors the
/// C `int bufsz` capacity variable (invariant: `buf.len() == bufsz`).
fn dosub_grow(buf: &mut Vec<u8>, bufsz: &mut usize, need: usize) {
    if need > buf.len() {
        adjbuf(buf, bufsz, need, RECSIZE, None, Some("dosub"));
        debug_assert!(need <= buf.len());
    }
}

#[allow(clippy::too_many_arguments)]
/// Expand the replacement text `rptr` (a NUL-free prefix view) from `rp`,
/// writing into `buf` at `pb`: `\x` escapes through [`backsub`], `&` copies
/// the matched text `content[mstart..mstart+mlen]`.  Mirrors the C while
/// loop of dosub (run.c:2479-2493).
fn expand_replacement(
    buf: &mut Vec<u8>,
    bufsz: &mut usize,
    pb: &mut usize,
    rptr: &[u8],
    rp: &mut usize,
    content: &[u8],
    mstart: usize,
    mlen: usize,
) {
    while *rp < rptr.len() && rptr[*rp] != 0 {
        // C: adjbuf(5+pb-buf, recsize, &pb, ...) before each char — the 5
        // spare bytes cover backsub's two writes.
        dosub_grow(buf, bufsz, *pb + 2);
        let c = rptr[*rp];
        if c == b'\\' {
            backsub(buf, pb, rptr, rp);
        } else if c == b'&' {
            *rp += 1;
            dosub_grow(buf, bufsz, *pb + mlen);
            // C: for (s = patbeg; s < patbeg+patlen;) *pb++ = *s++;
            buf[*pb..*pb + mlen].copy_from_slice(&content[mstart..mstart + mlen]);
            *pb += mlen;
        } else {
            buf[*pb] = c;
            *pb += 1;
            *rp += 1;
        }
    }
}

/// The compiled-or-dynamic regexp of dosub (a[0] Nil → a[1] is the Dfa;
/// otherwise a[1] is an expression evaluated to a regexp compiled anchored).
fn sub_pfa(args: &[Slot]) -> Dfa {
    if args[0].is_nil() {
        // 0 => a[1] is already-compiled regexpr
        match &args[1] {
            Slot::Dfa(d) => d.clone(),
            _ => unreachable!("compiled SUB/GSUB holds a Dfa"),
        }
    } else {
        let y = execute_node(&args[1]);
        let re = crate::tran::getsval(&y);
        let re = re[..cstr_len(&re)].to_vec();
        let f = crate::b::makedfa(&re, true);
        tempfree(&y);
        f
    }
}
/// C `Cell *dosub(Node **a, int subop)` (run.c:2400-2537): the sub and gsub
/// commands consolidated into one routine (Nov-15-2023 merge 12793c04 —
/// "consolidation of sub and gsub into dosub, removing duplicate code").
/// `subop` is the executed node's token: `tables::SUB` (whichm = 1: only the
/// first counted match is replaced) or `tables::GSUB` (whichm = 0: every
/// counted match is replaced).  The output buffer stays NULL until the first
/// successful pmatch — only then is the DFA's initstat set to 2 (allowing an
/// empty match at the current scan position on the next call) and only then
/// is `setsval(x, ...)` performed and initstat restored.  Returns a temp NUM
/// cell whose fval is m, the number of *counted* matches (for sub: 1 iff the
/// substitution happened, else 0).  Head C (run.c:2421, commit d11704b3)
/// writes `size_t whichm = 0;` to silence a g++ maybe-uninitialized
/// warning — behaviorally void: every reachable path assigns whichm (the
/// SUB arm = 1, the GSUB arm = 0, the default arm FATALs noreturn), so
/// the mirror's per-arm assignment in the match below is equivalent.
pub fn dosub(args: &[Slot], subop: i32) -> Cell {
    // C run.c:2418-2424: pfa — the compiled a[1] or makedfa(getsval(execute(a[1])))
    let pfa = sub_pfa(args);

    // C run.c:2426-2428: replacement string — tostring(getsval(execute(a[2])))
    let y = execute_node(&args[2]);
    let r_full = crate::tran::getsval(&y);
    let repl: Vec<u8> = r_full[..cstr_len(&r_full)].to_vec();
    tempfree(&y);

    // C run.c:2430-2441: which match to select
    let whichm: usize = match subop {
        tables::SUB => 1,
        tables::GSUB => 0,
        _ => crate::lib::FATAL(
            b"dosub: unrecognized subop: %d",
            &[MsgArg::D(subop as i64)],
        ),
    };

    // C run.c:2433-2437: x = execute(a[3]) — the source string
    let x = execute_node(&args[3]);
    let t_full = crate::tran::getsval(&x);
    let content: Vec<u8> = t_full[..cstr_len(&t_full)].to_vec();
    let clen = content.len();

    // C run.c:2407-2416: output buffer (NULL until the first match) and
    // scan state.  patbeg/patlen are offsets relative to the tail slice
    // given to pmatch; abs_pb is the absolute offset into content (the C
    // pointers all live in the very same getsval(x) string).
    let mut buf: Option<Vec<u8>> = None; // C: char *buf = NULL
    let mut bufsz = RECSIZE; // C: int bufsz = recsize
    let mut p: usize = 0; // C: char *pb — bytes written into buf
    let mut start: usize = 0; // C: const char *start — scan cursor
    let mut noempty: Option<usize> = None; // C: empty match disallowed here
    let mut m: usize = 0; // C: size_t m — match count
    let mut tempstat = 0; // C: int tempstat — pfa->initstat saved at 1st match
    // C run.c:2452-2455: match types
    const MT_IGNORE: u8 = 0; // unselected or invalid
    const MT_INSERT: u8 = 1; // selected, empty
    const MT_REPLACE: u8 = 2; // selected, not empty

    while crate::b::pmatch(&pfa, &content[start..]) != 0 {
        let abs_pb = start + *crate::g::patbeg() as usize; // C: patbeg
        let mut plen = *crate::g::patlen() as usize; // C: patlen (>= 0 on success)
        if buf.is_none() {
            // C run.c:2444-2450: first match — allocate, then force the
            // restart-state scans of the later pmatch calls.
            buf = Some(vec![0u8; bufsz]);
            p = 0;
            tempstat = pfa.borrow().initstat;
            pfa.borrow_mut().initstat = 2;
        }
        // C run.c:2459-2465: classify the match.  m counts valid matches
        // and unselected ones; an empty match exactly at the position where
        // the previous non-empty replacement ended (noempty) is invalid.
        let mtype: u8;
        if noempty == Some(abs_pb) && plen == 0 {
            mtype = MT_IGNORE; // invalid: not counted
        } else {
            m += 1;
            if whichm == m || whichm == 0 {
                mtype = if plen != 0 { MT_REPLACE } else { MT_INSERT };
            } else {
                mtype = MT_IGNORE; // unselected, but counted
            }
        }
        // C run.c:2467-2474: leading text
        if abs_pb > start {
            let b = buf.as_mut().unwrap();
            dosub_grow(b, &mut bufsz, p + (abs_pb - start));
            b[p..p + (abs_pb - start)].copy_from_slice(&content[start..abs_pb]);
            p += abs_pb - start;
        }
        if mtype != MT_IGNORE {
            // C run.c:2476-2493: expand the replacement text
            let b = buf.as_mut().unwrap();
            let mut rp = 0usize;
            expand_replacement(b, &mut bufsz, &mut p, &repl, &mut rp, &content, abs_pb, plen);
        }
        // matching_text (C run.c:2495-2504): an un-replaced empty match
        // (selected insertion or ignored) advances one utf-8 sequence past
        // patbeg so multi-byte characters are never clobbered; MT_REPLACE
        // and matches at the terminating NUL jump straight to next_search.
        if mtype != MT_REPLACE && abs_pb < clen {
            if plen == 0 {
                plen = u8_nextlen(&content[abs_pb..]);
            }
            let b = buf.as_mut().unwrap();
            dosub_grow(b, &mut bufsz, p + plen);
            b[p..p + plen].copy_from_slice(&content[abs_pb..abs_pb + plen]);
            p += plen;
        }
        // next_search (C run.c:2506-2511)
        start = abs_pb + plen;
        if m == whichm || abs_pb == clen {
            break;
        }
        if mtype == MT_REPLACE {
            noempty = Some(start);
        }
    }

    // C run.c:2518: xfree(repl) — repl is dropped here.
    if let Some(mut b) = buf {
        // C run.c:2520-2526: restore the DFA start state, append the
        // trailing text from the last scan position (quantum-0 exact fit
        // incl. the terminating NUL that Rust need not store).
        pfa.borrow_mut().initstat = tempstat;
        adjbuf(
            &mut b,
            &mut bufsz,
            p + 1 + (clen - start),
            0,
            None,
            Some("dosub"),
        );
        b[p..p + (clen - start)].copy_from_slice(&content[start..clen]);
        p += clen - start;
        // C run.c:2528: setsval(x, buf)
        crate::tran::setsval(&x, &b[..p]);
    }
    tempfree(&x);
    let x = gettemp();
    x.borrow_mut().tval = Flags(NUM);
    x.borrow_mut().fval = m as Awkfloat;
    x
}

// ---------------------------------------------------------------------------
// unit tests — decidable run.rs behaviors (temp pool, singletons, ipow,
// format driver, closefile return semantics)
// ---------------------------------------------------------------------------
#[cfg(test)]
mod tests {
    use super::sval_ext::SvalStrExt;
    use super::*;
    use crate::types::{BFALSE, BTRUE, CTEMP, JBREAK, JCONT, JEXIT, JNEXT, JNEXTFILE, JRET};

    /// A numeric constant cell ready to sit in a parse-tree wrapper.
    fn num_const(v: f64) -> Node {
        let c = cell_new();
        {
            let mut b = c.borrow_mut();
            b.ctype = OCELL;
            b.csub = crate::types::CCON;
            b.fval = v;
            b.tval = Flags(NUM);
        }
        crate::parse::celltonode(&c, crate::types::CCON)
    }

    /// A string constant cell (name text+" ", sval text).
    fn str_const(s: &[u8]) -> Node {
        let c = cell_new();
        {
            let mut b = c.borrow_mut();
            b.ctype = OCELL;
            b.csub = crate::types::CCON;
            b.sval = Sval::Str(s.to_vec());
            b.tval = Flags(STR | DONTFREE);
        }
        crate::parse::celltonode(&c, crate::types::CCON)
    }

    fn slot_of(n: Node) -> Slot {
        Slot::Node(n)
    }

    /// Chain the nodes as an awkgram arg/pat list (C linkum).
    fn chain_of(nodes: Vec<Node>) -> Option<Node> {
        let mut acc: Option<Node> = None;
        for n in nodes {
            acc = crate::parse::linkum(acc, Some(n));
        }
        acc
    }

    /// Arm the process-global multibyte gate the way C main does
    /// (setlocale(LC_CTYPE,"") then `awk_mb_cur_max = MB_CUR_MAX`,
    /// main.c:119-121): in the C.UTF-8 test process this yields > 1, so
    /// the u8_* helpers, substr/format character addressing and the
    /// other locale-gated paths behave multibyte-aware — what these
    /// tests' C-verified expectations assume.  Direct unit tests bypass
    /// awk_main, so without the arm awk_mb_cur_max stays at its C
    /// file-scope initializer 1 (single-byte-locale semantics).
    fn arm_utf8() {
        crate::types::cenv::setlocale_ctype();
        *crate::g::awk_mb_cur_max() = crate::types::cenv::mb_cur_max();
    }

    #[test]
    fn gettemp_template_and_recycle() {
        // C run.c:97 tempcell template + gettemp/tfree round trip
        let t = gettemp();
        {
            let b = t.borrow();
            assert_eq!(b.ctype, OCELL);
            assert_eq!(b.csub, CTEMP);
            assert!(b.nval.is_empty());
            assert!(matches!(&b.sval, Sval::Str(s) if s.is_empty()));
            assert_eq!(b.fval, 0.0);
            assert_eq!(b.tval.0, NUM | STR | DONTFREE);
            assert!(b.fmt.is_none());
            assert!(b.cnext.is_none());
        }
        tempfree(&t);
        // now on the free list; a fresh gettemp hands back the same cell
        // with the template restored
        let t2 = gettemp();
        assert!(Rc::ptr_eq(&t, &t2));
        let b = t2.borrow();
        assert_eq!(b.csub, CTEMP);
        assert_eq!(b.tval.0, NUM | STR | DONTFREE);
        assert!(matches!(&b.sval, Sval::Str(s) if s.is_empty()));
    }

    #[test]
    fn tempfree_ignores_non_temps() {
        // tempfree of a CVAR/const cell is a no-op (istemp guard, run.c:47)
        let c = num_const(3.0);
        let cell = match &c.args[0] {
            Slot::Cell(c) => c.clone(),
            _ => unreachable!(),
        };
        let before = tmps().len();
        tempfree(&cell);
        assert_eq!(tmps().len(), before);
    }

    #[test]
    fn double_tfree_curdles() {
        // C run.c:696-697: freeing a cell already on the free list FATALs
        // "tempcell list is curdled" (widened to any list member — see the
        // module-doc CONTRACT-NOTE).
        let t = gettemp();
        tfree(&t);
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            tfree(&t);
        }));
        assert!(r.is_err());
        let payload = r.unwrap_err();
        assert!(matches!(
            payload.downcast_ref::<crate::types::Awexit>(),
            Some(crate::types::Awexit::Fatal)
        ));
        // drain the list so other tests on this thread start clean
        let _ = tmps().pop();
    }

    #[test]
    fn singleton_cells_have_c_values() {
        // run.c:81-96 templates
        let check = |c: &Cell, ctype: u8, csub: u8, fval: f64| {
            let b = c.borrow();
            assert_eq!(b.ctype, ctype);
            assert_eq!(b.csub, csub);
            assert_eq!(b.fval, fval);
            assert_eq!(b.tval.0, NUM);
            assert!(b.nval.is_empty());
        };
        check(&True(), OBOOL, BTRUE, 1.0);
        check(&False(), OBOOL, BFALSE, 0.0);
        check(&jbreak(), OJUMP, JBREAK, 0.0);
        check(&jcont(), OJUMP, JCONT, 0.0);
        check(&jnext(), OJUMP, JNEXT, 0.0);
        check(&jnextfile(), OJUMP, JNEXTFILE, 0.0);
        check(&jexit(), OJUMP, JEXIT, 0.0);
        check(&jret(), OJUMP, JRET, 0.0);
        // identity: same singleton on every call, distinct per kind
        assert!(Rc::ptr_eq(&True(), &True()));
        assert!(Rc::ptr_eq(&jnext(), &jnext()));
        assert!(!Rc::ptr_eq(&True(), &False()));
        assert!(!Rc::ptr_eq(&jbreak(), &jcont()));
    }

    #[test]
    fn ipow_values() {
        // C run.c:1091-1102 semantics: n <= 0 → 1 (so 0**0 == 1, x**-3 == 1)
        assert_eq!(ipow(2.0, 10), 1024.0);
        assert_eq!(ipow(3.0, 5), 243.0);
        assert_eq!(ipow(2.0, 0), 1.0);
        assert_eq!(ipow(2.0, -3), 1.0);
        assert_eq!(ipow(-2.0, 3), -8.0);
        assert_eq!(ipow(-2.0, 4), 16.0);
        assert_eq!(ipow(1.5, 2), 2.25);
        assert_eq!(ipow(10.0, 1), 10.0);
        // the huge-exponent overflow path: cvttsd2si32 of ≥2^31 is
        // i32::MIN, and ipow(x, n<=0) == 1 (verified vs the reference:
        // awk 2 ** 1e20 → 1)
        assert_eq!(ipow(2.0, crate::printfmt::cvttsd2si32(2147483648.0)), 1.0);
    }

    #[test]
    fn arith_mod_zero_fatals() {
        // C run.c:1065-1067 FATAL "division by zero in mod"
        let args = [slot_of(num_const(10.0)), slot_of(num_const(0.0))];
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = arith(&args, tables::MOD);
        }));
        assert!(r.is_err());
        assert!(matches!(
            r.unwrap_err().downcast_ref::<crate::types::Awexit>(),
            Some(crate::types::Awexit::Fatal)
        ));
    }

    #[test]
    fn arith_mod_and_power() {
        // MOD: i - j*trunc(i/j) with the sign of the dividend
        let args = |a: f64, b: f64| [slot_of(num_const(a)), slot_of(num_const(b))];
        let cell = arith(&args(7.0, 3.0), tables::MOD);
        assert_eq!(cell.borrow().fval, 1.0);
        let cell = arith(&args(-7.0, 3.0), tables::MOD);
        assert_eq!(cell.borrow().fval, -1.0);
        let cell = arith(&args(7.5, 2.0), tables::MOD);
        assert_eq!(cell.borrow().fval, 1.5);
        let cell = arith(&args(2.0, 10.0), tables::POWER);
        assert_eq!(cell.borrow().fval, 1024.0);
        let cell = arith(&args(4.0, 0.5), tables::POWER);
        assert_eq!(cell.borrow().fval, 2.0);
        let cell = arith(&[slot_of(num_const(-3.0))], tables::UMINUS);
        assert_eq!(cell.borrow().fval, 3.0);
    }

    #[test]
    fn substr_semantics() {
        // substr("hello", 2, 3) == "ell"; clamped start/length rules of
        // run.c:742-788
        let args = [
            slot_of(str_const(b"hello")),
            slot_of(num_const(2.0)),
            slot_of(num_const(3.0)),
        ];
        let r = substr(&args, 0);
        assert_eq!(r.borrow().sval_str(), b"ell");
        let args = [
            slot_of(str_const(b"hello")),
            slot_of(num_const(0.0)),
            slot_of(num_const(2.0)),
        ];
        let r = substr(&args, 0);
        assert_eq!(r.borrow().sval_str(), b"he");
        // negative length → ""
        let args = [
            slot_of(str_const(b"hello")),
            slot_of(num_const(2.0)),
            slot_of(num_const(-1.0)),
        ];
        let r = substr(&args, 0);
        assert_eq!(r.borrow().sval_str(), b"");
        // length beyond the string end is clamped
        let args = [
            slot_of(str_const(b"hello")),
            slot_of(num_const(4.0)),
            slot_of(num_const(99.0)),
        ];
        let r = substr(&args, 0);
        assert_eq!(r.borrow().sval_str(), b"lo");
        // 2-arg form runs to the end of the string (third slot Nil, as
        // the SUBSTR op3 node carries it)
        let args = [
            slot_of(str_const(b"hello")),
            slot_of(num_const(3.0)),
            Slot::Nil,
        ];
        let r = substr(&args, 0);
        assert_eq!(r.borrow().sval_str(), b"llo");
        // empty source → ""
        let args = [
            slot_of(str_const(b"")),
            slot_of(num_const(1.0)),
            slot_of(num_const(5.0)),
        ];
        let r = substr(&args, 0);
        assert_eq!(r.borrow().sval_str(), b"");
    }

    #[test]
    fn u8_sequence_lengths_and_runes() {
        // run.c:602-671 — ascii/utf-8 classification on tail slices.
        // Multibyte expectations (utf-8 sequences decode as 2..4-byte
        // runes): arm the awk_mb_cur_max gate like C main does.
        arm_utf8();
        assert_eq!(u8_isutf(b"a"), 1);
        assert_eq!(u8_isutf(b""), 1, "the implicit NUL counts as 1-byte");
        assert_eq!(u8_isutf(b"\x00"), 1);
        assert_eq!(u8_isutf(b"\xce"), 0, "lead byte without continuation");
        assert_eq!(u8_isutf(b"\xce\xb3"), 2);
        assert_eq!(u8_isutf("\u{03b3}".as_bytes()), 2); // γ
        assert_eq!(u8_isutf("\u{4e2d}".as_bytes()), 3); // 中
        assert_eq!(u8_isutf("\u{1d166}".as_bytes()), 4);
        assert_eq!(u8_isutf(b"\xce\x28"), 0, "bad continuation");
        assert_eq!(u8_nextlen(b"a"), 1);
        assert_eq!(u8_nextlen(b"\xce\xb3"), 2);
        assert_eq!(u8_nextlen(b"\xce"), 1, "invalid high byte steps 1");
        // run.c:629-660 — rune values
        assert_eq!(u8_rune(b"a"), (0x61, 1));
        assert_eq!(u8_rune(b""), (0, 1));
        assert_eq!(u8_rune(b"\x00"), (0, 1));
        assert_eq!(u8_rune("\u{03b3}".as_bytes()), (0x3b3, 2));
        assert_eq!(u8_rune("\u{4e2d}".as_bytes()), (0x4e2d, 3));
        assert_eq!(u8_rune("\u{1d166}".as_bytes()), (0x1d166, 4));
        assert_eq!(u8_rune(b"\xce"), (0xce, 1), "pass-through of bad lead");
        assert_eq!(u8_rune(b"\xce\x28"), (0xce, 1));
    }

    #[test]
    fn u8_length_and_offset_helpers() {
        // run.c:673-725 — multibyte expectations, so arm the gate first
        arm_utf8();
        assert_eq!(u8_strlen(b""), 0);
        assert_eq!(u8_strlen(b"abc"), 3);
        assert_eq!(u8_strlen("aβγz".as_bytes()), 4); // 3 ascii + 2 utf-8
        assert_eq!(u8_strlen(b"\xce"), 1, "bad byte counts as one char");
        assert_eq!(u8_strlen(b"a\x00b\xce\xb3"), 1, "stops at the NUL");
        // char2byte: byte offset of char n
        assert_eq!(u8_char2byte(b"abc", 0), 0);
        assert_eq!(u8_char2byte(b"abc", 3), 3);
        assert_eq!(u8_char2byte("aβγz".as_bytes(), 0), 0);
        assert_eq!(u8_char2byte("aβγz".as_bytes(), 1), 1);
        assert_eq!(u8_char2byte("aβγz".as_bytes(), 2), 3);
        assert_eq!(u8_char2byte("aβγz".as_bytes(), 3), 5);
        assert_eq!(u8_char2byte("aβγz".as_bytes(), 4), 6);
        // past the end: phantom 1-byte steps (callers clamp at the length)
        assert_eq!(u8_char2byte("aβ".as_bytes(), 9), 10);
        // byte2char: char number of the byte offset.  Offsets strictly past
        // the end give -1; the offset == strlen(s) (the NUL position) gives
        // (utf-8 char count) + 1 — the NUL counts as a final 1-byte step
        // (this commit's fix, run.c `>=` → `>`).
        assert_eq!(u8_byte2char("aβγz".as_bytes(), 0), 1);
        assert_eq!(u8_byte2char("aβγz".as_bytes(), 1), 2);
        assert_eq!(u8_byte2char("aβγz".as_bytes(), 2), 2);
        assert_eq!(u8_byte2char("aβγz".as_bytes(), 5), 4);
        assert_eq!(u8_byte2char("aβγz".as_bytes(), 6), 5); // 6 == strlen: 4 chars + NUL step
        assert_eq!(u8_byte2char(b"", 0), 1); // empty string: NUL step only
        assert_eq!(u8_byte2char("aβγz".as_bytes(), 7), -1);
        assert_eq!(u8_byte2char(b"", 1), -1);
    }

    #[test]
    fn runetochar_roundtrips() {
        // run.c:758-789 — utf-8 encode; u8_rune decodes it back (the
        // decode side is multibyte-gated, so arm the global first)
        arm_utf8();
        for c in [
            0, 0x41, 0x7f, 0x80, 0x3b3, 0x4e2d, 0xffff, 0x10000, 0x10ffff,
        ] {
            let enc = runetochar(c);
            assert_eq!(u8_rune(&enc), (c, enc.len()), "roundtrip of {c:#x}");
        }
        assert_eq!(runetochar(0x41), b"A");
        assert_eq!(runetochar(0x3b3), "\u{3b3}".as_bytes());
        assert_eq!(runetochar(0x4e2d), "\u{4e2d}".as_bytes());
        // negative c ≤ 0x7F stores its low byte (C str[0] = c truncation)
        assert_eq!(runetochar(-1), vec![0xff]);
        // c > Runemax is clamped to Runeerror 128 INSIDE the 3-byte
        // branch: the overlong E0 82 80 (mirrors the C exactly)
        assert_eq!(runetochar(0x110000), vec![0xe0, 0x82, 0x80]);
        // has_utf8
        assert!(!has_utf8(b"abc"));
        assert!(!has_utf8(b""));
        assert!(has_utf8("aβ".as_bytes()));
        assert!(has_utf8(b"\xce\xb3"));
        assert!(!has_utf8(b"\xce"), "a lone lead byte is not utf-8");
        assert!(!has_utf8(b"a\x00\xce\xb3"), "stops at the NUL");
    }

    #[test]
    fn wide_char_to_byte_str_encodes_runes() {
        // run.c:2599-2648
        assert_eq!(wide_char_to_byte_str(0x41), Some((1, [0x41, 0, 0, 0])));
        assert_eq!(wide_char_to_byte_str(0x3b3), Some((2, [0xce, 0xb3, 0, 0])));
        assert_eq!(
            wide_char_to_byte_str(0x1d166),
            Some((4, [0xf0, 0x9d, 0x85, 0xa6]))
        );
        assert_eq!(wide_char_to_byte_str(-1), None);
        assert_eq!(wide_char_to_byte_str(0x110000), None);
    }

    #[test]
    fn format_driver_basics() {
        // The awk printf driver (run.c:818-979) — bytes against glibc
        let mut buf: Vec<u8> = vec![0u8; 3 * RECSIZE];
        let mut bufsz = buf.len();
        let mut fmt = |f: &[u8], args: Vec<Node>| {
            buf.fill(0);
            bufsz = buf.len();
            let len = format(&mut buf, &mut bufsz, f, chain_of(args));
            buf[..len as usize].to_vec()
        };
        assert_eq!(
            fmt(
                b"x%d|%s|%g",
                vec![num_const(42.0), str_const(b"hi"), num_const(1.0 / 3.0)]
            ),
            b"x42|hi|0.333333"
        );
        assert_eq!(fmt(b"[%05d]", vec![num_const(-42.0)]), b"[-0042]");
        assert_eq!(
            fmt(b"[%8.3f]", vec![num_const(std::f64::consts::PI)]),
            b"[   3.142]"
        );
        assert_eq!(fmt(b"[%-6s]", vec![str_const(b"ab")]), b"[ab    ]");
        assert_eq!(fmt(b"[%.2s]", vec![str_const(b"hello")]), b"[he]");
        assert_eq!(fmt(b"[%c]", vec![num_const(65.0)]), b"[A]");
        assert_eq!(fmt(b"[%e]", vec![num_const(12345.678)]), b"[1.234568e+04]");
        // literal text and %% pass through
        assert_eq!(fmt(b"100%% done", vec![]), b"100% done");
        // %c of the numeric zero writes an explicit NUL byte
        let out = fmt(b"a%cb", vec![num_const(0.0)]);
        assert_eq!(out, b"a\x00b");
        // width-star argument
        assert_eq!(
            fmt(b"[%*d]", vec![num_const(6.0), num_const(42.0)]),
            b"[    42]"
        );
        // a directive with too few args is a FATAL
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| fmt(b"%d", vec![])));
        assert!(r.is_err());
        assert!(matches!(
            r.unwrap_err().downcast_ref::<crate::types::Awexit>(),
            Some(crate::types::Awexit::Fatal)
        ));
    }

    #[test]
    fn substr_utf8_character_offsets() {
        // substr() addresses utf-8 strings in characters via
        // u8_char2byte (run.c:1017-1025); every expectation below was
        // verified byte-for-byte against the C reference binary at this
        // commit (verified vs C).  Character-domain addressing requires
        // the multibyte gate armed (k = u8_strlen(s)+1, run.c:988).
        arm_utf8();
        let sub = |s: &[u8], m: f64, n: Option<f64>| {
            let third = match n {
                Some(v) => slot_of(num_const(v)),
                None => Slot::Nil,
            };
            let args = [slot_of(str_const(s)), slot_of(num_const(m)), third];
            let r = substr(&args, 0);
            r.borrow().sval_str()
        };
        assert_eq!(sub("aβγ".as_bytes(), 2.0, Some(1.0)), "β".as_bytes());
        assert_eq!(sub("aβγ".as_bytes(), 2.0, Some(10.0)), "βγ".as_bytes());
        assert_eq!(sub("aβγ".as_bytes(), 2.0, None), "βγ".as_bytes());
        assert_eq!(sub("aβγ".as_bytes(), 1.0, Some(1.0)), b"a");
        assert_eq!(sub("aβγ".as_bytes(), 1.0, Some(2.0)), "aβ".as_bytes());
        assert_eq!(sub("aβγ".as_bytes(), 3.0, Some(2.0)), "γ".as_bytes());
        assert_eq!(sub("aβγ".as_bytes(), 1.0, Some(0.0)), b"");
        assert_eq!(sub("aβγ".as_bytes(), 10.0, None), b"");
        assert_eq!(sub("aβγ".as_bytes(), 4.0, None), b"");
        assert_eq!(sub("aβγ".as_bytes(), 4.0, Some(2.0)), b"");
        assert_eq!(sub("αβγδ".as_bytes(), 2.0, Some(3.0)), "βγδ".as_bytes());
        assert_eq!(sub("aβγδ".as_bytes(), 2.0, Some(2.0)), "βγ".as_bytes());
    }

    #[test]
    fn sindex_utf8_character_offsets() {
        // index() returns a character (not byte) origin-1 (run.c:1046-1052);
        // verified vs the C reference.  The utf-8 sequence counting is
        // multibyte-gated — arm the global first.
        arm_utf8();
        let ix = |h: &[u8], n: &[u8]| {
            let args = [slot_of(str_const(h)), slot_of(str_const(n))];
            let r = sindex(&args, 0);
            r.borrow().fval
        };
        assert_eq!(ix(b"abc", b"a"), 1.0);
        assert_eq!(ix(b"abc", b"b"), 2.0);
        assert_eq!(ix(b"abc", b"x"), 0.0);
        assert_eq!(ix(b"abc", b""), 1.0); // empty needle matches at byte 0
        assert_eq!(ix("aβγ".as_bytes(), "β".as_bytes()), 2.0);
        assert_eq!(ix("aβγ".as_bytes(), "γ".as_bytes()), 3.0);
        assert_eq!(ix("αβγδ".as_bytes(), "βγ".as_bytes()), 2.0);
        assert_eq!(ix("βγδ".as_bytes(), "β".as_bytes()), 1.0);
        assert_eq!(ix(b"ab", b"abc"), 0.0); // needle longer than the hay
    }

    /// Minimal record/field session for direct execute-path field tests:
    /// a fresh symtab holding the FS and NF special cells + a fresh
    /// record/field table (the lib.rs tests-module fresh_state pattern).
    /// The other special cells are not needed: fldbld reads only FS (via
    /// savefs) and the $0 cell's sval, and writes NF at its tail.
    fn fresh_record_state() {
        let st = crate::tran::makesymtab(8);
        *crate::g::symtab() = st.clone();
        let fs = crate::tran::setsymtab(Some(b"FS"), Some(b" "), 0.0, STR | DONTFREE, &st);
        *crate::g::fsloc() = fs.clone();
        let nf = crate::tran::setsymtab(Some(b"NF"), Some(b""), 0.0, NUM, &st);
        *crate::g::nfloc() = nf.clone();
        crate::lib::recinit(8192);
        *crate::g::donefld() = false;
        *crate::g::donerec() = false;
        *crate::g::lastfld() = 0;
    }

    /// `$0` = `content`, then split into fields the way the interpreter
    /// does on record read (fldbld; the record text lives in the $0 cell's
    /// sval — fldcell0()'s Rc is the global cell).
    fn split_record(content: &[u8]) {
        let f0 = fldcell0();
        crate::tran::setsval(&f0, content);
        *crate::g::donefld() = false;
        *crate::g::donerec() = true; // the fields are authoritative now
        crate::lib::fldbld();
        assert!(*crate::g::donefld());
    }

    #[test]
    fn indirect_non_numeric_string_spec_is_field0_not_fatal() {
        // C commit f494dcaba37b ("Fix indirect field specification with
        // non-numeric string eg. $(\"foo\"). This is not illegal.") deleted
        // the `m == 0 && !is_number(...)` FATAL from run.c indirect
        // (run.c:956-972 post-fix): a non-numeric string spec now behaves
        // exactly like the numeric spec 0 — `m = (int) getfval(x)` = 0 →
        // fieldadr(0), the $0 cell.  Pre-fix this call panicked with
        // Awexit::Fatal, so a regression that re-adds the check fails here.
        // End-to-end C goldens: tests/tester_indirect.rs.
        fresh_record_state();
        split_record(b"aa bb cc");
        // $("foo"): getfval of the non-numeric string is 0.0 → m = 0 → $0.
        let args = [slot_of(str_const(b"foo"))];
        let r = indirect(&args, 0); // must NOT panic
        assert!(
            Rc::ptr_eq(&r, &fldcell0()),
            "indirect($(\"foo\")) must return the $0 cell (fieldadr(0))"
        );
        let rb = r.borrow();
        assert_eq!(rb.csub, CFLD);
        assert_eq!(rb.sval_str(), b"aa bb cc");
        drop(rb);
        // $(""): the empty string is equally non-numeric → $0.
        let args = [slot_of(str_const(b""))];
        let r = indirect(&args, 0);
        assert!(Rc::ptr_eq(&r, &fldcell0()));
    }

    #[test]
    fn indirect_numeric_string_spec_still_selects_that_field() {
        // The numeric-string arm is untouched by f494dcaba37b: "2" converts
        // through getfval to 2.0 → fieldadr(2) == $2; "12x" converts via
        // the strtod-style prefix parse to 12 (so even the removed m==0
        // check never applied to it).  C-verified at f494dcaba37b.
        fresh_record_state();
        split_record(b"aa bb cc");
        let args = [slot_of(str_const(b"2"))];
        let r = indirect(&args, 0);
        // (fldtab()'s RefMut guard must not outlive this block — later
        // indirect calls re-borrow the table)
        let f2 = {
            let t = crate::g::fldtab();
            t[2].clone()
        };
        assert!(Rc::ptr_eq(&r, &f2), "indirect($(\"2\")) must return the $2 cell");
        let rb = r.borrow();
        assert_eq!(rb.csub, CFLD);
        assert_eq!(rb.sval_str(), b"bb");
        drop(rb);
        // $(-0.5): the C cast truncates toward zero → m = 0 → $0 (the same
        // m==0 lane the commit legalized; -1.0 and below still FATAL).
        let args = [slot_of(num_const(-0.5))];
        let r = indirect(&args, 0);
        assert!(Rc::ptr_eq(&r, &fldcell0()));
        assert_eq!(r.borrow().sval_str(), b"aa bb cc");
    }

    #[test]
    fn indirect_huge_numeric_spec_still_fatals() {
        // The freebsd guard above the cast (run.c:964-965,
        // `(Awkfloat)INT_MAX < val`) is untouched by f494dcaba37b: a spec
        // whose numeric value exceeds INT_MAX still FATALs.  C-verified at
        // f494dcaba37b: BEGIN { print $(2147483648) } → "trying to access
        // out of range field 2147483648", exit 2.
        fresh_record_state();
        let args = [slot_of(num_const(2147483648.0))];
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| indirect(&args, 0)));
        let err = res.expect_err("$(2147483648) must FATAL");
        assert!(matches!(
            err.downcast_ref::<crate::types::Awexit>(),
            Some(crate::types::Awexit::Fatal)
        ));
    }

    #[test]
    fn relop_nan_ordering_and_ne() {
        // run.c:891-919: NaN flags read from the raw fval before any
        // conversion; both-NUM with a NaN and n != NE → False; NE is True
        // only when BOTH are NaN or the comparison differs.  Verified vs
        // the C reference with x = "+nan"+0 (x<1 = 0, x==1 = 0, x!=1 = 0,
        // x==x = 0, x!=x = 1).
        let cmp = |a: f64, b: f64, op: i32| {
            let args = [slot_of(num_const(a)), slot_of(num_const(b))];
            let r = relop(&args, op);
            r.borrow().fval
        };
        let nan = f64::NAN;
        for op in [tables::LT, tables::LE, tables::EQ, tables::GE, tables::GT] {
            assert_eq!(cmp(nan, 1.0, op), 0.0, "NaN vs number op {op}");
            assert_eq!(cmp(1.0, nan, op), 0.0, "number vs NaN op {op}");
        }
        assert_eq!(cmp(nan, 1.0, tables::NE), 0.0);
        assert_eq!(cmp(1.0, nan, tables::NE), 0.0);
        assert_eq!(cmp(nan, nan, tables::EQ), 0.0);
        assert_eq!(cmp(nan, nan, tables::NE), 1.0);
        assert_eq!(cmp(nan, nan, tables::LT), 0.0);
        // plain numeric comparisons unchanged
        assert_eq!(cmp(1.0, 2.0, tables::LT), 1.0);
        assert_eq!(cmp(1.0, 1.0, tables::NE), 0.0);
        assert_eq!(cmp(2.0, 1.0, tables::GT), 1.0);
    }

    #[test]
    fn bltin_length_counts_utf8_sequences() {
        // length() of a string counts utf-8 sequences (run.c:2076,
        // u8_strlen); verified vs the C reference: length("aβγ") = 3,
        // length("😀") = 1.  u8_strlen is multibyte-gated — arm first.
        arm_utf8();
        let len = |s: &[u8]| {
            let args = chain_of(vec![str_const(s)]);
            let bl = [Slot::Int(crate::types::FLENGTH), Slot::Node(args.expect("one arg"))];
            let r = bltin(&bl, 0);
            r.borrow().fval
        };
        assert_eq!(len(b"abc"), 3.0);
        assert_eq!(len(b""), 0.0);
        assert_eq!(len("aβγ".as_bytes()), 3.0);
        assert_eq!(len("😀".as_bytes()), 1.0);
        assert_eq!(len("aβγz".as_bytes()), 4.0);
    }

    #[test]
    fn format_utf8_manual_percent_s_and_c() {
        // The manual utf-8 %s/%c render paths (run.c:1204-1368); every
        // expectation verified byte-for-byte against the C reference.
        // utf-8 detection (has_utf8) and the %c numeric wide-char
        // re-encode path are multibyte-gated (run.c:1292) — arm first.
        arm_utf8();
        let mut buf: Vec<u8> = vec![0u8; 3 * RECSIZE];
        let mut bufsz = buf.len();
        let mut fmt = |f: &[u8], args: Vec<Node>| {
            buf.fill(0);
            bufsz = buf.len();
            let len = format(&mut buf, &mut bufsz, f, chain_of(args));
            buf[..len as usize].to_vec()
        };
        // %s: manual path for utf-8 values with non-plain directives
        assert_eq!(
            fmt(b"[%5.2s]", vec![str_const("现在abc".as_bytes())]),
            "[   现在]".as_bytes()
        );
        assert_eq!(
            fmt(b"[%-5.2s]", vec![str_const("现在abc".as_bytes())]),
            "[现在   ]".as_bytes()
        );
        assert_eq!(
            fmt(b"[%5s]", vec![str_const("现在abc".as_bytes())]),
            "[现在abc]".as_bytes()
        );
        assert_eq!(
            fmt(b"[%.2s]", vec![str_const("现ωabc".as_bytes())]),
            "[现ω]".as_bytes()
        );
        // precision is characters, so %5.1s of a 4-byte emoji pads 4
        assert_eq!(fmt(b"[%5.1s]", vec![str_const("😀x".as_bytes())]), "[    😀]".as_bytes());
        // %s with a plain %s directive stays on the snprintf path (no
        // width semantics difference)
        assert_eq!(fmt(b"[%s]", vec![str_const("βγ".as_bytes())]), "[βγ]".as_bytes());
        // a *-width reaches the manual path through the spliced directive
        assert_eq!(fmt(b"[%*s]", vec![num_const(-4.0), str_const("β".as_bytes())]), "[β   ]".as_bytes());
        // %c of numeric values ≥ 128: utf-8 re-encoding
        assert_eq!(fmt(b"[%c]", vec![num_const(945.0)]), "[α]".as_bytes());
        assert_eq!(fmt(b"[%c]", vec![num_const(200.0)]), "[È]".as_bytes());
        assert_eq!(fmt(b"[%c]", vec![num_const(128.0)]), "[\u{80}]".as_bytes());
        assert_eq!(fmt(b"[%c]", vec![num_const(127.0)]), "[\x7f]".as_bytes());
        assert_eq!(fmt(b"[%c]", vec![num_const(322.0)]), "[\u{142}]".as_bytes()); // ł
        // an invalid code point → the 0xFFFD encoding
        assert_eq!(
            fmt(b"[%c]", vec![num_const(1114112.0)]),
            b"[\xef\xbf\xbd]"
        );
        // negative %c stays on the glibc byte path
        assert_eq!(fmt(b"[%c]", vec![num_const(-1.0)]), b"[\xff]");
        // width/precision apply to the manual %c render; ".0" keeps prec 0
        // so the pad is the full width (verified vs C: "%5.0c" of 945)
        assert_eq!(fmt(b"[%5c]", vec![num_const(945.0)]), "[    α]".as_bytes());
        assert_eq!(fmt(b"[%-5c]", vec![num_const(945.0)]), "[α    ]".as_bytes());
        assert_eq!(fmt(b"[%5.0c]", vec![num_const(945.0)]), "[     α]".as_bytes());
        assert_eq!(fmt(b"[%05c]", vec![num_const(945.0)]), "[    α]".as_bytes());
        // string %c: first utf-8 sequence; single-byte strings keep the
        // snprintf path
        assert_eq!(fmt(b"[%c]", vec![str_const("βx".as_bytes())]), "[β]".as_bytes());
        assert_eq!(fmt(b"[%c]", vec![str_const("Сейчас".as_bytes())]), "[С]".as_bytes());
        assert_eq!(fmt(b"[%c]", vec![str_const(b"ab")]), b"[a]");
        // a manual %s write followed by literal text and more directives
        // (the C p += strlen(p) no-op after the manual block)
        assert_eq!(
            fmt(b"<%3s>|%c|end", vec![str_const("β".as_bytes()), num_const(945.0)]),
            "<  β>|α|end".as_bytes()
        );
        // %s with utf-8 but byte-exact glibc semantics when !has_utf8
        assert_eq!(fmt(b"[%5.2s]", vec![str_const(b"abcd")]), b"[   ab]");
    }

    #[test]
    fn split_utf8_sequences_and_csv() {
        // split(): the "" separator splits per utf-8 sequence (run.c:1805-
        // 1820) and under --csv the no-explicit-separator form parses
        // quoted CSV fields (run.c:1748-1779); expectations verified vs
        // the C reference binary (invoked with --csv where marked).  The
        // per-sequence "" split is multibyte-gated — arm first (the CSV
        // blocks below use ASCII and are unaffected).
        arm_utf8();
        {
            // a real symtab for syminit (g::symtab() defaults empty); the
            // tran.rs tests use the same fresh-symtab pattern
            let st = crate::tran::makesymtab(crate::types::NSYMTAB as usize);
            *crate::g::symtab() = st;
        }
        crate::tran::syminit(); // installs the default FS=" " into fsloc
        let fresh_arr = || {
            let c = cell_new();
            {
                let mut b = c.borrow_mut();
                b.ctype = OCELL;
                b.csub = crate::types::CVAR;
                b.nval = b"t".to_vec();
                b.sval = Sval::Table(crate::tran::makesymtab(crate::types::NSYMTAB as usize));
                b.tval = Flags(ARR);
            }
            let node = slot_of(crate::parse::celltonode(&c, crate::types::CVAR));
            (c, node)
        };
        let get = |ap: &Cell, k: &[u8]| -> Vec<u8> {
            let tbl = split_table(ap);
            crate::tran::getsval(&crate::tran::lookup(k, &tbl).expect("element exists"))
        };
        // split(s, a, "") — per utf-8 sequence elements
        {
            let (ap, arr) = fresh_arr();
            let args = [
                slot_of(str_const("aβγ".as_bytes())),
                arr,
                slot_of(str_const(b"")),
                crate::parse::itonp(tables::STRING),
            ];
            let r = split(&args, 0);
            assert_eq!(r.borrow().fval, 3.0);
            assert_eq!(get(&ap, b"1"), b"a");
            assert_eq!(get(&ap, b"2"), "β".as_bytes());
            assert_eq!(get(&ap, b"3"), "γ".as_bytes());
        }
        // non-csv default (whitespace FS): "a,b" stays one field
        {
            *crate::g::csv() = false;
            let (ap, arr) = fresh_arr();
            let args = [
                slot_of(str_const(b"a,b")),
                arr,
                Slot::Nil,
                crate::parse::itonp(tables::STRING),
            ];
            let r = split(&args, 0);
            assert_eq!(r.borrow().fval, 1.0);
            assert_eq!(get(&ap, b"1"), b"a,b");
        }
        // csv mode, no explicit separator (probes run against --csv)
        {
            *crate::g::csv() = true;
            let (ap, arr) = fresh_arr();
            let args = [
                slot_of(str_const(b"a,b")),
                arr,
                Slot::Nil,
                crate::parse::itonp(tables::STRING),
            ];
            let r = split(&args, 0);
            assert_eq!(r.borrow().fval, 2.0);
            assert_eq!(get(&ap, b"1"), b"a");
            assert_eq!(get(&ap, b"2"), b"b");
            // empty source still yields one empty field under CSV
            let (ap, arr) = fresh_arr();
            let args = [
                slot_of(str_const(b"")),
                arr,
                Slot::Nil,
                crate::parse::itonp(tables::STRING),
            ];
            let r = split(&args, 0);
            assert_eq!(r.borrow().fval, 1.0);
            assert_eq!(get(&ap, b"1"), b"");
            // quoted fields with doubled quotes and embedded separators
            let (ap, arr) = fresh_arr();
            let args = [
                slot_of(str_const(b"\"a,b\",c")),
                arr,
                Slot::Nil,
                crate::parse::itonp(tables::STRING),
            ];
            let r = split(&args, 0);
            assert_eq!(r.borrow().fval, 2.0);
            assert_eq!(get(&ap, b"1"), b"a,b");
            assert_eq!(get(&ap, b"2"), b"c");
            let (ap, arr) = fresh_arr();
            let args = [
                slot_of(str_const(b"a,\"b\"\"c\",d")),
                arr,
                Slot::Nil,
                crate::parse::itonp(tables::STRING),
            ];
            let r = split(&args, 0);
            assert_eq!(r.borrow().fval, 3.0);
            assert_eq!(get(&ap, b"1"), b"a");
            assert_eq!(get(&ap, b"2"), b"b\"c");
            assert_eq!(get(&ap, b"3"), b"d");
            // unterminated quote runs to the end of the source
            let (ap, arr) = fresh_arr();
            let args = [
                slot_of(str_const(b"\"ab")),
                arr,
                Slot::Nil,
                crate::parse::itonp(tables::STRING),
            ];
            let r = split(&args, 0);
            assert_eq!(r.borrow().fval, 1.0);
            assert_eq!(get(&ap, b"1"), b"ab");
            // csv mode with an EXPLICIT " " separator: the whitespace
            // branch is gated !CSV, so this is single-char splitting
            let (ap, arr) = fresh_arr();
            let args = [
                slot_of(str_const(b"a b  c")),
                arr,
                slot_of(str_const(b" ")),
                crate::parse::itonp(tables::STRING),
            ];
            let r = split(&args, 0);
            assert_eq!(r.borrow().fval, 4.0);
            assert_eq!(get(&ap, b"1"), b"a");
            assert_eq!(get(&ap, b"2"), b"b");
            assert_eq!(get(&ap, b"3"), b"");
            assert_eq!(get(&ap, b"4"), b"c");
            *crate::g::csv() = false;
        }
    }

    #[test]
    fn matchop_rstart_rlength_character_offsets() {
        // match() returns character-based RSTART/RLENGTH (run.c:821-835);
        // an empty match at the very end of the string (patbeg == strlen)
        // gives RSTART = (utf-8 char count) + 1 — u8_byte2char counts the
        // trailing NUL as one final 1-byte step (this commit's fix);
        // verified vs the C reference at this commit.  The utf-8 rune
        // decoding over pattern/data bytes is multibyte-gated — arm
        // first.
        arm_utf8();
        let m = |hay: &[u8], re: &[u8]| -> (f64, f64, f64) {
            let dfa = crate::b::makedfa(re, true);
            let args = [Slot::Nil, slot_of(str_const(hay)), Slot::Dfa(dfa)];
            let r = matchop(&args, tables::MATCHFCN);
            let v = r.borrow().fval;
            let rs = crate::g::rstartloc().borrow().fval;
            let rl = crate::g::rlengthloc().borrow().fval;
            (v, rs, rl)
        };
        assert_eq!(m(b"abc", b"a"), (1.0, 1.0, 1.0));
        assert_eq!(m(b"abc", b"bc"), (2.0, 2.0, 2.0));
        assert_eq!(m(b"abc", b"x"), (0.0, 0.0, -1.0));
        assert_eq!(m(b"abc", b"^"), (1.0, 1.0, 0.0));
        assert_eq!(m(b"abc", b"$"), (4.0, 4.0, 0.0));
        assert_eq!(m(b"", b"$"), (1.0, 1.0, 0.0));
        assert_eq!(m(b"", b"^"), (1.0, 1.0, 0.0));
        assert_eq!(m("aβγ".as_bytes(), "β".as_bytes()), (2.0, 2.0, 1.0));
        assert_eq!(m("αβγδ".as_bytes(), "βγ".as_bytes()), (2.0, 2.0, 2.0));
        assert_eq!(m("aβγ".as_bytes(), b"$"), (4.0, 4.0, 0.0));
        assert_eq!(m("😀x".as_bytes(), b"$"), (3.0, 3.0, 0.0));
        assert_eq!(m("😀x".as_bytes(), b"x"), (2.0, 2.0, 1.0));
    }

    #[test]
    fn matchop_dynamic_regexp_recycles_target_after_result() {
        // C commit 908be9c ("fix for matchop dereferencing a pointer
        // x->sval after freeing x", run.c:796-849): matchop used to
        // tempfree(x) the target-text cell right after the match dispatch
        // and THEN run the MATCHFCN utf-8 char-offset conversion reading s
        // == x->sval — a use-after-free that made
        // `match(substr($0, 1), "b")` print -1 (checked-in repro
        // bugs-fixed/matchop-deref).  The fixed C holds the target (`z =
        // x`), takes the result cell, and recycles z exactly once at the
        // very end.  This test drives the DYNAMIC-regexp branch (a[0] != 0,
        // awkgram.y op3(MATCHFCN, (Node*)1, target, pattern-expr)) with a
        // TEMP target produced by a substr() call node — the branch and the
        // temp shape the pre-fix crash needed — and verifies (a) the C-
        // verified result/RSTART/RLENGTH values, (b) the target temp is
        // recycled exactly once (pool length back to baseline), and (c) the
        // fixed ORDER: the MATCHFCN result cell is taken from the pool
        // BEFORE the target recycle, so it is a DIFFERENT cell — under the
        // pre-fix ordering the result gettemp() would have popped the
        // just-recycled target itself.  Values: match("aaaaaab","b") -> 7 /
        // RSTART 7 / RLENGTH 1 and the utf-8 char-offset shape
        // match("aβγbδ","b") -> 4 4 1, both verified against the C
        // reference built at this commit (see tests/tester_matchop.rs m03/
        // m19/m23 provenance).
        arm_utf8();
        // substr(ccon, 1) expression node: executing it pops one temp from
        // the pool, fills it with the (truncated) text and returns it —
        // the C `execute(a[1])` of `match(substr($0, 1), ...)`.
        let substr1 = |hay: &[u8]| {
            crate::parse::op3(
                tables::SUBSTR,
                slot_of(str_const(hay)),
                slot_of(num_const(1.0)),
                Slot::Nil,
            )
        };
        // The temp pool is per-thread (thread_local): drain it so the pool
        // arithmetic below is exact for THIS test.
        let drain = || {
            while tmps().pop().is_some() {}
        };
        let run_matchfcn = |hay: &[u8], pat: &[u8]| -> (f64, f64, f64) {
            drain();
            // a[0] = Int(1): C `(Node *)1` — "the regexp is dynamic".
            let args = [
                Slot::Int(1),
                Slot::Node(substr1(hay)),
                Slot::Node(str_const(pat)),
            ];
            let r = matchop(&args, tables::MATCHFCN);
            let v = r.borrow().fval;
            let rs = crate::g::rstartloc().borrow().fval;
            let rl = crate::g::rlengthloc().borrow().fval;
            // C tail (run.c:839-848): x = gettemp() happens while z (the
            // substr temp) is still live; tempfree(z) runs once afterwards.
            // The pool must therefore hold EXACTLY the one recycled target
            // cell, and the returned result cell must NOT be it.
            assert_eq!(
                tmps().len(),
                1,
                "matchop must recycle the temp target exactly once, after the result cell is taken"
            );
            let recycled = gettemp(); // pops the recycled substr target
            assert!(
                !Rc::ptr_eq(&r, &recycled),
                "MATCHFCN result cell must not be the recycled target cell (pre-fix ordering popped the just-freed target as the result)"
            );
            tempfree(&r);
            drain(); // drop the recycled cell too: leave the pool empty
            (v, rs, rl)
        };
        assert_eq!(run_matchfcn(b"aaaaaab", b"b"), (7.0, 7.0, 1.0));
        assert_eq!(run_matchfcn(b"aaaaaab", b"zz"), (0.0, 0.0, -1.0));
        assert_eq!(run_matchfcn("aβγbδ".as_bytes(), b"b"), (4.0, 4.0, 1.0));
        assert_eq!(run_matchfcn("aβγbδ".as_bytes(), b"q"), (0.0, 0.0, -1.0));

        // MATCH / NOTMATCH (the `~` / `!~` arms): same dynamic-branch +
        // temp-target shape; the result is the True/False singleton and the
        // target is still recycled exactly once at the end.
        let run_bool = |n: i32, hay: &[u8], pat: &[u8]| -> u8 {
            drain();
            let args = [
                Slot::Int(1),
                Slot::Node(substr1(hay)),
                Slot::Node(str_const(pat)),
            ];
            let r = matchop(&args, n);
            let cs = r.borrow().csub;
            // The bool arm never touches the pool for its result (True and
            // False are the singleton cells), so the pool holds exactly the
            // one recycled substr temp.
            assert_eq!(
                tmps().len(),
                1,
                "MATCH/NOTMATCH must recycle the temp target exactly once"
            );
            let _ = gettemp(); // the recycled substr target (dropped here)
            let expect = if cs == BTRUE { True() } else { False() };
            assert!(Rc::ptr_eq(&r, &expect));
            tempfree(&r);
            drain();
            cs
        };
        assert_eq!(run_bool(tables::MATCH, b"aaaaaab", b"b"), BTRUE);
        assert_eq!(run_bool(tables::MATCH, b"aaaaaab", b"zz"), BFALSE);
        assert_eq!(run_bool(tables::NOTMATCH, b"aaaaaab", b"b"), BFALSE);
        assert_eq!(run_bool(tables::NOTMATCH, b"aaaaaab", b"zz"), BTRUE);
    }

    #[test]
    fn closefile_returns_close_status() {
        use crate::awfile::StdioSlot;
        // Directly exercise the tail of closefile: a matching stdio-slot
        // entry is freopen("/dev/null")ed and the returned temp holds
        // stat ? -1 : 0 (run.c:1899-1902).
        let dir = std::env::temp_dir().join(format!("chorus-run-close-{}", std::process::id()));
        std::fs::create_dir_all(&dir).ok();
        let path = dir.join("out.txt");
        let saved_files = files().clone();
        let saved_n = *nfiles();
        let af = AwkFile::open_write(path.as_os_str().as_bytes()).expect("open");
        *files() = vec![FileEnt {
            fp: Some(af.clone()),
            fname: Some(path.as_os_str().as_bytes().to_vec()),
            mode: tables::GT,
        }];
        *nfiles() = 1;
        // close the file (write side): fclose success → stat false → 0.0
        let arg = [slot_of(str_const(path.as_os_str().as_bytes()))];
        let r = closefile(&arg, 0);
        assert_eq!(r.borrow().fval, 0.0);
        assert!(files()[0].fp.is_none());
        assert!(files()[0].fname.is_none());
        // closing a name that matches the stdin slot → freopen semantics
        let stdin = crate::run::stdin_stream();
        let _ = stdin;
        *files() = vec![FileEnt {
            fp: Some(crate::run::stdin_stream()),
            fname: Some(b"/dev/stdin".to_vec()),
            mode: tables::LT,
        }];
        *nfiles() = 1;
        let arg = [slot_of(str_const(b"/dev/stdin"))];
        let r = closefile(&arg, 0);
        assert_eq!(r.borrow().fval, 0.0); // freopen succeeded → stat false
        let s = stdin_stream();
        assert!(s.borrow().devnull);
        let _ = StdioSlot::Stdout;
        // restore the shared table for any later test on this thread
        *files() = saved_files;
        *nfiles() = saved_n;
    }
}

#[cfg(test)]
mod sval_ext {
    /// Test-only helper: cell sval bytes as a plain slice view.
    pub trait SvalStrExt {
        fn sval_str(&self) -> Vec<u8>;
    }
    impl SvalStrExt for crate::types::CellInner {
        fn sval_str(&self) -> Vec<u8> {
            match &self.sval {
                crate::types::Sval::Str(s) => s.clone(),
                _ => Vec::new(),
            }
        }
    }
}
