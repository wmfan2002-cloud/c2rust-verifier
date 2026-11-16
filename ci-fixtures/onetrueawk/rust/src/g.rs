//! g.rs — every shared interpreter global of the One True AWK mirror
//! (C tree at commit 8fd1d697664f780b8adac60cb236d2f08f546f9b,
//! "version 20220530").
//!
//! This module implements plan §4 (the complete global-inventory table):
//! each C file-scope variable whose owner column is `g` becomes a
//! thread-local `RefCell` with a `pub fn` accessor of the same C name
//! (macro [`awk_global`], defined at the bottom of this file).  A C
//! read/write `foo` is `*foo()` in Rust.  The interpreter is
//! single-threaded; `RefCell` panics on a nested borrow of the same
//! global, which the plan's discipline avoids ("a borrow must end before
//! the next call that could touch the same global").
//!
//! CONTRACT-NOTE (macro provenance): the crate-wide global idiom macro
//! `awk_global!` is `#[macro_export]`-defined in types.rs (fixed there to
//! the safe implementation that was originally prototyped in this file):
//! accessor `fn name() -> RefMut<'static, T>`, C-variable name verbatim,
//! implemented safely (no `unsafe`): the thread-local slot holds
//! `Option<&'static RefCell<T>>` and the value is lazily allocated once per
//! thread with `Box::leak` (one small leaked box per global per thread;
//! harmless for an interpreter, and it gives every test thread its own
//! fresh state, exactly like `thread_local!`).
//!
//! The plan's §1.5 special cells are held here as plain `Cell` globals
//! whose *initial* value is a throwaway default cell: `tran::syminit`
//! (ported in tran.rs) overwrites each of them with the real symtab cell
//! it creates via `setsymtab` (the C code assigns `fsloc = setsymtab(...)`
//! etc., tran.c:87-117), so post-init pointer identity (`Rc::ptr_eq`)
//! against `lookup("FS", symtab)` etc. holds exactly as in C.
//!
//! This file declares state only.  Init/teardown of the awk program flow
//! belongs to main.rs (`awk_main`), tran.rs (`syminit`/`arginit`/`envinit`)
//! and lib.rs (`recinit`); each accessor below documents who writes it and
//! who reads it, with C file:line evidence for the initializer.

use crate::awfile::AwkFile;
use crate::awk_global;
use crate::types::{Array, Awkfloat, BStr, Cell, Node, PA2NUM, RECSIZE, SemVal, Sval};
use std::cell::RefCell;
use std::rc::Rc;

// The global idiom macro lives in types.rs (#[macro_export]); see the
// module doc CONTRACT-NOTE.  Usage: `awk_global!(TLSID, name: ty = init);`
// then read/write the global as `*name()`, bind a borrow as `let f = name();`.

/// C `enum compile_states` (awk.h:56-60) — the phase of the interpreter.
/// Discriminant order mirrors C: RUNNING=0, COMPILING=1, ERROR_PRINTING=2.
/// Only ever compared enum-to-enum (never cast to int) by the ported code.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum CompileTime {
    /// executing the parsed program (b.c cache-fills / makedfa caching on)
    Running,
    /// reading/parsing the awk program
    Compiling,
    /// printing an error report (initial state, main.c:45)
    #[default]
    ErrorPrinting,
}

/// bison driver sentinel: `yychar = YYEMPTY` at `yyparse` entry and after
/// every token shift.  The C awkgram.tab.c driver (bison yacc skeleton)
/// keeps `int yychar;`; YYEMPTY is -2 (bison 3.8).
pub const YYEMPTY: i32 = -2;

awk_global!(DBG_TLS, dbg: i32 = 0);

// C `bool safe = false;` (main.c:54) — `-safe` sets it; lex.c:483 and the
// awkgram.y actions test it to block system()/getline/print redirections.
awk_global!(SAFE_TLS, safe: bool = false);

// C `bool CSV = false;` (main.c:52; `extern bool CSV;` awk.h:81) — true for
// csv input: the `--csv` option sets it (main.c:156); lib.c readrec/fldbld
// and run.c split consult it for comma/quote-aware record and field
// splitting.
awk_global!(CSV_TLS, csv: bool = false);

// C `size_t awk_mb_cur_max = 1;` (main.c:56; `extern size_t awk_mb_cur_max;`
// awk.h:67 — "max size of a multi-byte character") — the startup-captured
// MB_CUR_MAX of the process locale.  run.c's utf-8 helpers (u8_isutf,
// u8_rune, u8_strlen), format's numeric %c branch and nawk_convert gate
// their multibyte paths on it: `awk_mb_cur_max == 1` means a single-byte
// locale such as C or POSIX, where every byte is its own 1-byte "rune".
// main.rs awk_main_inner resets this to the file-scope initializer 1 and
// then, immediately after the setlocale(LC_CTYPE,"") call, assigns the
// live locale's MB_CUR_MAX (C main.c:121 `awk_mb_cur_max = MB_CUR_MAX;`
// — captured ONCE at startup, not re-read via the macro later).
awk_global!(AWK_MB_CUR_MAX_TLS, awk_mb_cur_max: usize = 1);

// C `Awkfloat srand_seed = 1;` (main.c:40) — run.rs FSRAND updates it.
awk_global!(SRAND_SEED_TLS, srand_seed: Awkfloat = 1.0);

// C `char *cmdname;` (main.c:41) — argv[0], prefix of every error
// message.  C leaves it uninitialized until `main` assigns argv[0]
// (main.c:117) *before* any message can print; the default here is only a
// belt-and-braces value — main.rs must set it before first use.
awk_global!(CMDNAME_TLS, cmdname: BStr = b"awk".to_vec());

/// C `const char *version = "version 20260426";` (main.c:25) — printed by
/// `-d`/`--version` (`printf("awk %s\n", version)`).  Non-fn data with the
/// C symbol name verbatim (plan §14.1).
#[allow(non_upper_case_globals)]
pub static version: &[u8] = b"version 20260426";

// C `enum compile_states compile_time = ERROR_PRINTING;` (main.c:45) —
// main.rs switches to Compiling before yyparse and to Running before run;
// lib.c SYNTAX/error/eprint and b.c makedfa read it.
awk_global!(COMPILE_TIME_TLS, compile_time: CompileTime = CompileTime::ErrorPrinting);

// C `char *lexprog;` (main.c:43) — the `'program'` argument text when awk
// was invoked without `-f`.  lex.c `input()` consumes it by advancing a
// cursor (lex.c:564-572): each call reads the byte at the cursor and
// advances past it while it is non-NUL, so once the terminating NUL is
// reached `input()` returns 0 forever.  The cursor never moves backward
// (pushback goes to lex's private yysbuf, which input() consults first).
//
// Two globals keep the C pair `char *lexprog` + implicit pointer
// arithmetic: [`lexprog`] owns the program bytes (None = no `'prog'`
// argument) and [`lexprog_pos`] is the byte offset of the cursor.
// main.rs sets `Some(...)` before yyparse; the lex.rs input() port must,
// in its lexprog branch, do:
//   let byte = {
//       let p = lexprog();
//       let pos = lexprog_pos();
//       match p.as_ref() {
//           Some(s) if pos < s.len() => s[pos],
//           _ => 0,
//       }
//   };
//   if byte != 0 { *lexprog_pos() += 1; }  // C advances only past non-NUL
//   byte                                    // 0 = "EOF" of the inline prog
// (A stored Vec never has interior NULs: argv strings are NUL-terminated,
// so byte == 0 only at the final terminator, which C never advances past.)
awk_global!(LEXPROG_TLS, lexprog: Option<BStr> = None);
awk_global!(LEXPROG_POS_TLS, lexprog_pos: usize = 0);

// ---------------------------------------------------------------------------
// Globals defined in lex.c (owner g, plan §4)
// ---------------------------------------------------------------------------

// C `int lineno = 1;` (lex.c:35) — current source line of the awk
// program.  lex.rs increments it (NL tokens, continuations, unterminated
// strings/regexps); main.rs pgetc resets it to 1 when a `-f` file is
// opened (main.c:244); lib.c SYNTAX/error print it; nodealloc stamps
// nodes with it.  The *input record* number is g::nr, not this.
awk_global!(LINENO_TLS, lineno: i32 = 1);

// C `int bracecnt = 0;` (lex.c:36) — nesting balance of `{`/`}`.
awk_global!(BRACECNT_TLS, bracecnt: i32 = 0);

// C `int brackcnt = 0;` (lex.c:37) — nesting balance of `[`/`]`.
awk_global!(BRACKCNT_TLS, brackcnt: i32 = 0);

// C `int parencnt = 0;` (lex.c:38) — nesting balance of `(`/`)`.
awk_global!(PARENCNT_TLS, parencnt: i32 = 0);

/// Ring-buffer size: C `char ebuf[300];` (lex.c:555).
pub const EBUF_SIZE: usize = 300;

/// C `char ebuf[300]; char *ep = ebuf;` (lex.c:555-556) — an
/// error-context capture ring written by the lexer's `input()` and read by
/// lib.c `eprint()` ("context is ..." error display) and adjusted by
/// `unput()`.  Both C pointers are modeled as one struct: `buf` is the
/// 300-byte storage and `ep` is the byte offset of the *next* write slot
/// (C `ep - ebuf`; C allows the transient value 300 == one-past-end).
///
/// C ring discipline, replicated exactly by [`EbufRing::put`]:
///   input():  if (ep >= ebuf + sizeof ebuf) ep = ebuf;
///             *ep = c;              // c is 0 for NUL/EOF input
///             if (c != 0) ep++;     // NULs overwrite but do not advance
///   unput():  if (--ep < ebuf) ep = ebuf + sizeof(ebuf) - 1;   // backstep
/// (lex.c:573-579 and 590-592).  ep==0 == C `ebuf == ep` = "ring empty"
/// (lib.c eprint()'s early-out test).
///
/// Consumers: lex.rs ports `input()` — it must call [`ebuf_put`] for every
/// character it returns (after mapping EOF to 0), and `unput()` — it calls
/// [`ebuf_backstep`] once per pushed-back char.  lib.rs ports `eprint()`
/// using [`ebuf_snapshot`] + [`ebuf_byte_at_ep`], drains the rest of the
/// line through lex::input(), and finishes with [`ebuf_reset`]
/// (C `ep = ebuf`, lib.c:712).
#[derive(Clone, Debug)]
pub struct EbufRing {
    /// the 300-byte ring storage (C `char ebuf[300]`), zero-filled like
    /// the C file-scope array
    pub buf: Vec<u8>,
    /// cursor offset (C `char *ep` as `ep - ebuf`), in `0..=EBUF_SIZE`
    pub ep: usize,
}

impl Default for EbufRing {
    fn default() -> Self {
        Self::new()
    }
}

impl EbufRing {
    /// Fresh empty ring: 300 zero bytes, cursor at the start (C `ep = ebuf`).
    pub fn new() -> Self {
        EbufRing {
            buf: vec![0; EBUF_SIZE],
            ep: 0,
        }
    }

    /// C `input()`'s ring update (lex.c:573-579): wrap the cursor when it
    /// reached the end, store `c`, and advance past it unless `c == 0`
    /// (NUL bytes — including EOF mapped to 0 — overwrite the slot but do
    /// not move the cursor, exactly like C).
    pub fn put(&mut self, c: u8) {
        if self.ep >= EBUF_SIZE {
            self.ep = 0;
        }
        self.buf[self.ep] = c;
        if c != 0 {
            self.ep += 1;
        }
    }

    /// C `unput()`'s ring update (lex.c:590-592): move the cursor back one
    /// slot, wrapping 0 to EBUF_SIZE-1 (`--ep; if (ep < ebuf) ep = ebuf +
    /// sizeof(ebuf) - 1`).  The stored byte is *not* erased (C does not
    /// either); a later put overwrites it.
    pub fn backstep(&mut self) {
        if self.ep == 0 {
            self.ep = EBUF_SIZE - 1;
        } else {
            self.ep -= 1;
        }
    }

    /// C `ep = ebuf;` — empty the ring (lib.c eprint()'s final reset).
    pub fn reset(&mut self) {
        self.ep = 0;
    }

    /// C `*ep` — the byte at the cursor.  C may dereference one-past-end
    /// (`ep == ebuf + 300`) here, which is out-of-bounds-but-harmless
    /// static-adjacency garbage; we return 0 for that state.  Only read
    /// while the ring is non-empty (C's `ebuf == ep` guard).
    pub fn byte_at_ep(&self) -> u8 {
        if self.ep < self.buf.len() {
            self.buf[self.ep]
        } else {
            0
        }
    }
}

// The ring itself (C `ebuf[300]` + `ep`), see [`EbufRing`].
awk_global!(EBUF_RING_TLS, ebuf_ring: EbufRing = EbufRing::new());

/// Store one input character in the error-context ring (C `input()`,
/// lex.c:573-579).  Call for every character input() returns, including
/// the EOF→0 mapping.  See [`EbufRing`].
pub fn ebuf_put(c: u8) {
    ebuf_ring().put(c);
}

/// Back the ring cursor up one slot (C `unput()`, lex.c:590-592).
pub fn ebuf_backstep() {
    ebuf_ring().backstep();
}

/// Empty the ring: C `ep = ebuf` (lib.c eprint()).
pub fn ebuf_reset() {
    ebuf_ring().reset();
}

/// Cursor index (C `ep - ebuf`); 0 means the ring is empty
/// (C `ebuf == ep`).
pub fn ebuf_ep() -> usize {
    ebuf_ring().ep
}

/// C `*ep` (see [`EbufRing::byte_at_ep`]).
pub fn ebuf_byte_at_ep() -> u8 {
    ebuf_ring().byte_at_ep()
}

/// Clone of (buffer, cursor) for context printing.  lib.rs `eprint()` must
/// NOT hold a borrow of the ring across the `input()` calls of its drain
/// loop (input() mutates the ring), so it scans this snapshot and only
/// then drains through lex::input() and finishes with [`ebuf_reset`].
pub fn ebuf_snapshot() -> (Vec<u8>, usize) {
    let ring = ebuf_ring();
    (ring.buf.clone(), ring.ep)
}

// ---------------------------------------------------------------------------
// Globals defined in awkgram.y (owner g, plan §4) — parse-time state read
// by lex (word → isarg/infunc), parse (isarg), and lib (SYNTAX curfname)
// ---------------------------------------------------------------------------

// C `bool infunc = false;` (awkgram.y:35) — true while inside the
// parameter list or body of a function definition; lex.c:33 extern.
awk_global!(INFUNC_TLS, infunc: bool = false);

// C `int inloop = 0;` (awkgram.y:36) — >= 1 inside while/for/do nesting
// (cannot be bool: loops nest); checked by the BREAK/CONTINUE actions.
awk_global!(INLOOP_TLS, inloop: i32 = 0);

// C `char *curfname = 0;` (awkgram.y:37) — nval of the function currently
// being defined, or None outside any definition.  awkgram.y `setfname`
// assigns the defining cell's name (awkgram.y:459) and clears it after
// `defn` (awkgram.y:186); lib.c SYNTAX prints " in function %s".
// Stored as a byte-string clone (value semantics are fine: it is only
// ever printed, never pointer-compared).
awk_global!(CURFNAME_TLS, curfname: Option<BStr> = None);

// C `Node *arglist = 0;` (awkgram.y:38) — chain head of the current
// function's argument cells; parse.rs isarg() walks it.
awk_global!(ARGLIST_TLS, arglist: Option<Node> = None);

// C `Node *beginloc = 0;` (awkgram.y:33) — chained BEGIN statements
// (accumulated by the XBEGIN rule via linkum); run.rs program() runs it.
awk_global!(BEGINLOC_TLS, beginloc: Option<Node> = None);

// C `Node *endloc = 0;` (awkgram.y:34) — chained END statements.
awk_global!(ENDLOC_TLS, endloc: Option<Node> = None);

// ---------------------------------------------------------------------------
// Globals defined in tran.c (owner g, plan §4)
// ---------------------------------------------------------------------------

// C `Array *symtab;` (tran.c:36) — the main symbol table.  C starts it
// NULL; main.rs `awk_main` must create it FIRST (`symtab = makesymtab(1)`,
// main.c:147 — created before the option loop, whose `-v` arm setclvars
// into it) and tran.rs syminit()/arginit()
// fill it.  The default empty table is only a placeholder so the global
// has a valid value before awk_main assigns it — nothing may use it
// before then (a size-0 table cannot even be hashed into).  The SYMTAB
// cell's Sval::Table must alias this same Rc (syminit, tran.c:115-117).
awk_global!(SYMTAB_TLS, symtab: Array = Array::default());

// --- Special loc cells (tran.c:53-68); all overwritten by tran::syminit
// (the ARGVcell entry is set by tran::arginit instead) ---

// C `Cell *fsloc;` (tran.c:53) — the FS cell (syminit sets sval " ").
awk_global!(FSLOC_TLS, fsloc: Cell = Cell::default());
// C `Cell *nrloc;` (tran.c:54) — the NR cell (fval counts records).
awk_global!(NRLOC_TLS, nrloc: Cell = Cell::default());
// C `Cell *nfloc;` (tran.c:55) — the NF cell (fval = current field count).
awk_global!(NFLOC_TLS, nfloc: Cell = Cell::default());
// C `Cell *fnrloc;` (tran.c:56) — the FNR cell.
awk_global!(FNRLOC_TLS, fnrloc: Cell = Cell::default());
// C `Cell *ofsloc;` (tran.c:57) — the OFS cell.  NOTE: setfval/setsval
// compare `vp == ofsloc` to trigger recbld (tran.c:317, 369-370); the
// port must use `Rc::ptr_eq(vp, &ofsloc())` — post-syminit this holds
// exactly when C's pointer test holds.
awk_global!(OFSLOC_TLS, ofsloc: Cell = Cell::default());
// C `Cell *orsloc;` (tran.c:58) — the ORS cell.
awk_global!(ORSLOC_TLS, orsloc: Cell = Cell::default());
// C `Cell *rsloc;` (tran.c:59) — the RS cell.
awk_global!(RSLOC_TLS, rsloc: Cell = Cell::default());
// C `Cell *ARGVcell;` (tran.c:60) — the ARGV cell: the main-symtab cell
// whose sval holds the ARGV table.  Readers must follow the cell's CURRENT
// sval because awk `delete ARGV` replaces the table inside the cell
// (run.c awkdelete: freesymtab + fresh makesymtab); a cached table handle
// would dangle (upstream 1ced796, issue #229).  C NULL until tran.rs
// arginit() records the setsymtab result here (`ARGVcell = cp;`,
// tran.c:129); production never dereferences it before then (lib.c
// getargv runs only during the post-parse input walk).  The upstream
// `Array *ARGVtab`/`Array *ENVtab` globals were removed in the same
// commit (ENVtab had no users outside envinit()).
awk_global!(ARGVCELL_TLS, argvcell: Cell = Cell::default());
// C `Cell *rstartloc;` (tran.c:61) — the RSTART cell (run.rs matchop
// setfval()s it from patbeg).
awk_global!(RSTARTLOC_TLS, rstartloc: Cell = Cell::default());
// C `Cell *rlengthloc;` (tran.c:62) — the RLENGTH cell.
awk_global!(RLENGTHLOC_TLS, rlengthloc: Cell = Cell::default());
// C `Cell *subseploc;` (tran.c:63) — the SUBSEP cell (syminit: "\034").
awk_global!(SUBSEPLOC_TLS, subseploc: Cell = Cell::default());
// C `Cell *symtabloc;` (tran.c:64) — the SYMTAB cell (sval aliases
// g::symtab).  run.rs array/awkdelete test `x == symtabloc` by identity.
awk_global!(SYMTABLOC_TLS, symtabloc: Cell = Cell::default());

// Unnamed in C — the OFMT / CONVFMT / FILENAME cells are created inline by
// `OFMT = &setsymtab("OFMT", "%.6g", ...)->sval;` (tran.c:88-90) with
// their Cell* discarded, keeping only the pointer-view.  The Rust port
// needs the *cells* (tran.rs records the setsymtab result here) because:
//   * the fmt field of converted cells value-compares against the current
//     CONVFMT/OFMT text (plan §1.5 / §4), and
//   * awk programs can assign OFMT/CONVFMT/FILENAME, which must be visible
//     to the views below.
// (The pre-May-2022 C also needed the Cell* for the `setfree` identity
// test `&vp->sval == OFMT` etc. — tran.c:73-83 — but that helper was
// deleted by the May-2022 leak fix: setsval clears DONTFREE
// unconditionally, so no identity test remains.)
// These three plus `argcloc` are the "×12 + ofmtloc/convfmtloc/filenamecell
// (unnamed in C)" row of plan §4.

// OFMT cell (syminit: name "OFMT", sval "%.6g", STR|DONTFREE, tran.c:88).
awk_global!(OFMTLOC_TLS, ofmtloc: Cell = Cell::default());
// CONVFMT cell (syminit: name "CONVFMT", sval "%.6g", STR|DONTFREE,
// tran.c:89).
awk_global!(CONVFMTLOC_TLS, convfmtloc: Cell = Cell::default());
// FILENAME cell (syminit: name "FILENAME", sval "", STR|DONTFREE,
// tran.c:90).
awk_global!(FILENAMECELL_TLS, filenamecell: Cell = Cell::default());
// ARGC cell — C keeps only the view `Awkfloat *ARGC`, assigned in arginit
// (`ARGC = &setsymtab("ARGC", "", ac, NUM, symtab)->fval`, tran.c:114).
// The cell itself lives in the *main symtab* (not the ARGV table); this holder
// must be set by the tran.rs arginit port to the setsymtab result so that
// later awk-program assignments to ARGC (which go through the symtab
// cell) are seen by [`argc`].  Default fval 0.0, matching the C default
// cell before arginit writes ac.
awk_global!(ARGCLOC_TLS, argcloc: Cell = Cell::default());

// C `Cell *nullloc;` (tran.c:66) — the "$zero&null" cell used for
// if(x)-style tests and empty-variable identity.  syminit creates it as
// an empty NUM|STR|CON|DONTFREE cell (tran.c:89).
awk_global!(NULLLOC_TLS, nullloc: Cell = Cell::default());
// C `Cell *literal0;` (tran.c:68) — the "0" constant cell (parse.c
// rectonode uses it for `$0` in INDIRECT, parse.c:181-182); syminit
// creates it as NUM|STR|CON|DONTFREE with sval "0" (tran.c:87).
awk_global!(LITERAL0_TLS, literal0: Cell = Cell::default());
// C `Node *nullnode;` (tran.c:67) — `celltonode(nullloc, CCON)`, built by
// syminit (tran.c:90) right after nullloc; awkgram.y notnull returns it
// for comparisons.  None = C NULL (pre-syminit; nothing dereferences it
// before then).
awk_global!(NULLNODE_TLS, nullnode: Option<Node> = None);

// ---------------------------------------------------------------------------
// View accessors over the loc cells (plan §4: C `char **FS`-style views
// are not separate storage — the C pointer aliases the cell's sval/fval,
// and re-reading the cell every call reproduces the alias exactly,
// including staleness after NUM-only writes).
// ---------------------------------------------------------------------------

/// Current string content of a string-view cell: C `*FS`-style reads are
/// raw reads of `cell->sval`, which only holds string bytes while the
/// cell's tval has STR.  If the cell was toggled to an array/function the
/// C view would alias non-string storage — unobservable garbage that no
/// ported code path can reach meaningfully; we return the empty string.
fn sval_view(cell: &Cell) -> BStr {
    match &cell.borrow().sval {
        Sval::Str(s) => s.clone(),
        _ => BStr::new(),
    }
}

/// Raw numeric view read: C `*NF`/`*NR`/... dereference the cell's fval
/// member directly (no getfval conversion side effects — mirror the C raw
/// read, staleness included).
fn fval_view(cell: &Cell) -> Awkfloat {
    cell.borrow().fval
}

/// C `*FS` — current FS string (raw sval of the FS cell).
pub fn fs() -> BStr {
    let c = fsloc().clone();
    sval_view(&c)
}

/// C `*RS` — current RS string.
pub fn rs() -> BStr {
    let c = rsloc().clone();
    sval_view(&c)
}

/// C `*OFS` — current OFS string.
pub fn ofs() -> BStr {
    let c = ofsloc().clone();
    sval_view(&c)
}

/// C `*ORS` — current ORS string.
pub fn ors() -> BStr {
    let c = orsloc().clone();
    sval_view(&c)
}

/// C `*OFMT` — current OFMT string.
pub fn ofmt() -> BStr {
    let c = ofmtloc().clone();
    sval_view(&c)
}

/// C `*CONVFMT` — current CONVFMT string.
pub fn convfmt() -> BStr {
    let c = convfmtloc().clone();
    sval_view(&c)
}

/// C `*FILENAME` — current FILENAME string.
pub fn filename_str() -> BStr {
    let c = filenamecell().clone();
    sval_view(&c)
}

/// C `*SUBSEP` — current SUBSEP string.
pub fn subsep() -> BStr {
    let c = subseploc().clone();
    sval_view(&c)
}

/// C `*NR` — the NR cell's fval.
pub fn nr() -> Awkfloat {
    let c = nrloc().clone();
    fval_view(&c)
}

/// C `*FNR` — the FNR cell's fval.
pub fn fnr() -> Awkfloat {
    let c = fnrloc().clone();
    fval_view(&c)
}

/// C `*NF` — the NF cell's fval.
pub fn nf() -> Awkfloat {
    let c = nfloc().clone();
    fval_view(&c)
}

/// C `*ARGC` — the ARGC cell's fval (see [`argcloc`]).
pub fn argc() -> Awkfloat {
    let c = argcloc().clone();
    fval_view(&c)
}

/// C `*RSTART` — the RSTART cell's fval.
pub fn rstart() -> Awkfloat {
    let c = rstartloc().clone();
    fval_view(&c)
}

/// C `*RLENGTH` — the RLENGTH cell's fval.
pub fn rlength() -> Awkfloat {
    let c = rlengthloc().clone();
    fval_view(&c)
}

/// C `*FS = qstring(fs, '\0')` (main.c:218) — the only raw view write of
/// the tree, from main's `-F fs` handling (after yyparse).  Writes the FS
/// cell's sval wholesale (a new string), leaving tval untouched exactly
/// like C.  main.rs calls this with the `setfs`-mapped bytes.
pub fn set_fs(v: &[u8]) {
    let c = fsloc().clone();
    c.borrow_mut().sval = Sval::Str(v.to_vec());
}

/// C `*FILENAME = file;` (lib.c:173) — the other raw view write: lib.rs
/// getrec() re-points the FILENAME cell at the current input file name
/// when it opens a new file.  Writes the cell's sval wholesale (C does not
/// touch tval or free the previous string; Rust overwrites it).
pub fn set_filename(v: &[u8]) {
    let c = filenamecell().clone();
    c.borrow_mut().sval = Sval::Str(v.to_vec());
}

// ---------------------------------------------------------------------------
// Globals defined in lib.c (owner g, plan §4)
// ---------------------------------------------------------------------------

// C `char *record;` (lib.c:41) — the $0 buffer (NUL-terminated, may hold
// interior NULs from binary input; plan §5).  C: NULL until recinit;
// lib.rs recinit() allocates it (record[0] = '\0') and getrec/readrec/
// recbld fill it through adjbuf(&record, &recsize).  The default `vec![0]`
// (one NUL byte = empty C-string) is a harmless placeholder standing in
// for the pre-recinit NULL, which no code dereferences.
awk_global!(RECORD_TLS, record: Vec<u8> = vec![0]);

// C `int recsize = RECSIZE;` (lib.c:42) — the C "capacity" of `record`
// (initial 8192; main.c calls `recinit(recsize)` = recinit(8192), and
// adjbuf grows both together, lib.c readrec/getrec/recbld).
awk_global!(RECSIZE_TLS, recsize: usize = RECSIZE);

// C `Cell **fldtab;` (lib.c:46) — pointers to the field Cells:
// `fldtab[0]` is the $0 cell, `[1..nfields]` the `$i` cells (plan §3).
// C: NULL until recinit (lib.c:72-79 allocates `nfields+2` slots and
// makefields fills 1..=nfields); lib.rs recinit/growfldtab/cleanfld/
// makefields maintain it and tran.rs/run.rs index it as `fldtab()[i]`.
// The empty default mirrors the pre-recinit NULL.
awk_global!(FLDTAB_TLS, fldtab: Vec<Cell> = vec![]);

// C `int nfields = MAXFLD;` with `#define MAXFLD 2` (lib.c:50-51) — the
// last allocated slot for `$i`; grown by lib.rs growfldtab().  NOT the
// current record's field count — that is the NF cell's fval (g::nfloc).
awk_global!(NFIELDS_TLS, nfields: i32 = 2);

// C `bool donefld;` (lib.c:53) — true when the record has been broken
// into fields.  lib.rs fldbld sets it; tran.rs setfval/setsval on `$0`
// clear it (tran.c:325, 370) and getfval/getsval test it for the lazy
// rebuild (tran.c:401, 439).
awk_global!(DONEFLD_TLS, donefld: bool = false);

// C `bool donerec;` (lib.c:54) — true when $0 is valid (no field has
// changed).  lib.rs getrec/recbld set it; tran.rs setfval/setsval on
// fields or NF clear it (tran.c:315, 321, 364, 388); getfval/getsval
// test it (tran.c:403, 441).
awk_global!(DONEREC_TLS, donerec: bool = false);

// C `int lastfld = 0;` (lib.c:56) — highest-numbered field touched;
// lib.rs setlastfld()/newfld() maintain it.
awk_global!(LASTFLD_TLS, lastfld: i32 = 0);

// C `int argno = 1;` (lib.c:57) — current input argument number (index
// into ARGV); lib.rs getrec/nextfile/initgetrec advance it, comparing
// against `*ARGC` (g::argc()).
awk_global!(ARGNO_TLS, argno: i32 = 1);

// C `FILE *infile = NULL;` (lib.c:38) — the data-input stream.  lib.rs
// getrec()/readrec() read records from it; nextfile() and the EOF path
// of getrec close non-stdin streams and set it back to None.
//
// C compares `infile == stdin` (lib.c:160, 175-176, 206) and assigns
// `infile = stdin` for the no-filenames / "-" cases (lib.c:111,
// getrec:175-176) — the same stdio stream that lex uses for `-f -`.
// In Rust the stdin-backed stream is the run.rs files[] slot 0
// (`Rc<RefCell<AwkFile>>`); lib.rs must test that identity with
// `Rc::ptr_eq` against the slot it stored, and must share ONE stream
// object between program input and data input, mirroring C's shared
// stdin FILE position.
awk_global!(INFILE_TLS, infile: Option<Rc<RefCell<AwkFile>>> = None);

// C `bool innew;` (lib.c:39) — true while infile has not been read by
// readrec; lib.rs getrec() consumes and clears it.
awk_global!(INNEW_TLS, innew: bool = false);

// C `char *file = EMPTY;` (lib.c:40) — the current data-input file name:
// C `EMPTY` is the empty string; getrec() later points it at the ARGV
// entry (`file = getargv(argno)`, lib.c:163) which may be NULL for a
// deleted ARGV element — hence Option.  When a real name is found,
// getrec does `*FILENAME = file` (lib.c:173): the port sets the FILENAME
// cell with [`set_filename`] and keeps this global in sync with it.
// nextfile() does not touch it.  Initial `Some(vec![])` mirrors
// `= EMPTY`.
awk_global!(FILE_TLS, file: Option<BStr> = Some(BStr::new()));

// C `int errorflag = 0;` (lib.c:579) — 1 if an error has occurred;
// SYNTAX sets it to 2 (lib.c:606), awk `exit expr` sets it (run.c jump
// EXIT), main returns it as the exit code (main.c:225).
awk_global!(ERRORFLAG_TLS, errorflag: i32 = 0);

// ---------------------------------------------------------------------------
// Globals defined in run.c (owner g, plan §4)
// ---------------------------------------------------------------------------

// C `Node *winner = NULL;` (run.c:78) — root of the parse tree; the
// awkgram.y PROGRAM rule assigns it (`winner = stat3(PROGRAM, beginloc,
// $1, endloc)`, awkgram.y:100) and main.rs calls run() with it.
awk_global!(WINNER_TLS, winner: Option<Node> = None);

// C `Node *curnode = NULL;` (run.c:99) — the node being executed; run.rs
// execute() updates it each iteration; lib.c error() prints its lineno.
awk_global!(CURNODE_TLS, curnode: Option<Node> = None);

// ---------------------------------------------------------------------------
// Globals defined in parse.c (owner g, plan §4)
// ---------------------------------------------------------------------------

// C `int pairstack[PA2NUM];` (parse.c:204, PA2NUM = 50) — per-pair state
// of `pat, pat` statements.  parse.rs pa2stat() stores `itonp(paircnt)`
// as the pair index in the PASTAT2 node; run.rs dopa2() reads/writes
// `pairstack[index]`.  All entries start 0 (C file-scope).
awk_global!(PAIRSTACK_TLS, pairstack: Vec<i32> = vec![0; PA2NUM]);

// C `int paircnt;` (parse.c:203) — number of `pat, pat` pairs in use;
// pa2stat increments it and errors past PA2NUM (parse.c:207-209).
awk_global!(PAIRCNT_TLS, paircnt: i32 = 0);

// ---------------------------------------------------------------------------
// Globals defined in b.c (owner g, plan §4) — as OFFSETS, plan §6.3
// ---------------------------------------------------------------------------

// C `const char *patbeg;` (b.c:76, no initializer → NULL) — start of the
// last regexp match.  Stored as an **offset** from the base of the string
// the matching call was given (plan §6.3): pmatch/nematch report offsets
// into their `&[u8]` argument, fnematch into its `&mut Vec<u8>`; every C
// pointer comparison involving patbeg becomes offset arithmetic against
// the same base.  Callers (b.rs/run.rs/lib.rs) must re-establish the
// base-string invariant on every match call — 0 is only the C NULL
// default, never a meaningful offset before the first match.
awk_global!(PATBEG_TLS, patbeg: i32 = 0);

// C `int patlen;` (b.c:77) — length of the matched pattern (may be set
// to -1 transiently inside pmatch/nematch, b.c:569/614).
awk_global!(PATLEN_TLS, patlen: i32 = 0);

// ---------------------------------------------------------------------------
// Parser-driver globals from the generated awkgram.tab.c (owner g, plan
// §4) — lex.rs writes yylval, the bison driver port (awkgram.rs) reads
// and resets them
// ---------------------------------------------------------------------------

// C driver `int yychar;` — the current lookahead token.  The bison yacc
// skeleton sets `yychar = YYEMPTY` (-2) at yyparse() entry and after each
// shift (plan §7.4), so the default matches the driver's own reset value.
awk_global!(YYCHAR_TLS, yychar: i32 = YYEMPTY);

// C `YYSTYPE yylval;` — the semantic value of the lookahead token; lex.c
// sets `yylval.i/cp/s` for NUMBER/STRING/REGEXPR/VAR/... tokens and the
// driver pushes a clone of it on each shift (plan §7.3).
awk_global!(YYLVAL_TLS, yylval: SemVal = SemVal::default());

// C driver `int yynerrs;` — syntax-error counter (bison yacc skeleton);
// incremented at yyerrlab, never reset between yyparse calls.
awk_global!(YYNERRS_TLS, yynerrs: i32 = 0);

// ---------------------------------------------------------------------------
// Deliberately NOT here — plan §4 owner column (documented so later
// translators do not re-home them):
//   main.rs:   pfile/npfile/curpfile/maxpfile (main.c statics), yyin (lex
//              input FILE*, main.c:42 extern — plan assigns owner main)
//   lex.rs:    yysbuf[100]/yysptr (lex.c:557-558 pushback stack), sc/reg
//              lexer mode statics, gettok buf statics
//   lib.rs:    fields/fieldssize (lib.c:43-44), inputFS/len_inputFS
//              (lib.c:47-48), firsttime (lib.c:138), dollar0/dollar1 seed
//              templates (lib.c:60-61, lib.rs recinit copies them)
//   run.rs:    True/False/jbreak/jcont/jnext/jnextfile/jexit/jret
//              singleton cells (run.c:81-96), tmps free list, tempcell
//              template, frame/nframe/frp (run.c:225), files[]/nfiles,
//              env jmp_buf (gone — panic model, plan §8)
//   b.rs:      setvec/tmpset/maxsetvec, rtok/rlxval/rlxstr/prestr/lastre/
//              lastatom/starttok/basestr/firstbasestr/setcnt/poscnt,
//              fatab/nfatab/now (plan §6.3)
//   awkgram:   yydebug (const 0, omit), nullstat (never defined or used
//              by any C file — omit; its dead `extern` declaration in
//              awk.h was itself removed by C commit 975d8de)
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compile_time_default_is_error_printing() {
        assert_eq!(*compile_time(), CompileTime::ErrorPrinting);
        assert_eq!(CompileTime::default(), CompileTime::ErrorPrinting);
        // C enum order (awk.h:57-59): RUNNING=0, COMPILING=1, ERROR_PRINTING=2.
        let ordered = [
            CompileTime::Running,
            CompileTime::Compiling,
            CompileTime::ErrorPrinting,
        ];
        assert_eq!(ordered[2], CompileTime::ErrorPrinting);
        assert_ne!(CompileTime::Running, CompileTime::Compiling);
    }

    #[test]
    fn scalar_defaults_match_c_initializers() {
        assert_eq!(*dbg(), 0); // main.c:39
        assert!(!*safe()); // main.c:54
        assert_eq!(*srand_seed(), 1.0); // main.c:40
        assert_eq!(&*cmdname(), b"awk"); // main.c:41 (uninit; set by awk_main)
        assert_eq!(version, b"version 20260426"); // main.c:25
        assert_eq!(*awk_mb_cur_max(), 1); // main.c:56 C file-scope initializer
        assert_eq!(*lineno(), 1); // lex.c:35
        assert_eq!(*bracecnt(), 0); // lex.c:36
        assert_eq!(*brackcnt(), 0); // lex.c:37
        assert_eq!(*parencnt(), 0); // lex.c:38
        assert!(!*infunc()); // awkgram.y:35
        assert_eq!(*inloop(), 0); // awkgram.y:36
        assert!(curfname().is_none()); // awkgram.y:37
        assert!(arglist().is_none()); // awkgram.y:38
        assert!(beginloc().is_none()); // awkgram.y:33
        assert!(endloc().is_none()); // awkgram.y:34
        assert_eq!(*nfields(), 2); // lib.c:50-51 MAXFLD
        assert!(!*donefld()); // lib.c:53
        assert!(!*donerec()); // lib.c:54
        assert_eq!(*lastfld(), 0); // lib.c:56
        assert_eq!(*argno(), 1); // lib.c:57
        assert!(infile().is_none()); // lib.c:38
        assert!(!*innew()); // lib.c:39
        assert_eq!(file().as_deref(), Some(&b""[..])); // lib.c:40 = EMPTY
        assert_eq!(*errorflag(), 0); // lib.c:579
        assert!(winner().is_none()); // run.c:78
        assert!(curnode().is_none()); // run.c:99
        assert_eq!(*paircnt(), 0); // parse.c:203
        assert_eq!(pairstack().len(), 50); // parse.c:204 PA2NUM
        assert!(pairstack().iter().all(|&v| v == 0));
        assert_eq!(*patbeg(), 0); // b.c:76 NULL -> offset 0
        assert_eq!(*patlen(), 0); // b.c:77
        assert_eq!(*yychar(), YYEMPTY); // bison: yychar = YYEMPTY at entry
        assert_eq!(*yynerrs(), 0);
        assert!(matches!(&*yylval(), SemVal::I(0)));
        assert!(lexprog().is_none()); // main.c:43
        assert_eq!(*lexprog_pos(), 0);
        assert_eq!(*recsize(), RECSIZE); // lib.c:42
        assert_eq!(&*record(), &[0u8]); // pre-recinit placeholder
        assert!(fldtab().is_empty()); // pre-recinit placeholder
    }

    #[test]
    fn loc_cells_default_and_views() {
        // default cells: zeroed values (C: NULL until syminit)
        assert_eq!(fsloc().borrow().fval, 0.0);
        assert!(fs().is_empty());
        assert!(rs().is_empty());
        assert!(ofs().is_empty());
        assert!(ors().is_empty());
        assert!(ofmt().is_empty());
        assert!(convfmt().is_empty());
        assert!(filename_str().is_empty());
        assert!(subsep().is_empty());
        assert_eq!(nr(), 0.0);
        assert_eq!(fnr(), 0.0);
        assert_eq!(nf(), 0.0);
        assert_eq!(argc(), 0.0);
        assert_eq!(rstart(), 0.0);
        assert_eq!(rlength(), 0.0);
        // raw writes used by main.rs/lib.rs
        set_fs(b"x");
        assert_eq!(&*fs(), b"x");
        set_filename(b"in.txt");
        assert_eq!(&*filename_str(), b"in.txt");
    }

    #[test]
    fn loc_cells_are_overwritable_handles() {
        // syminit/arginit replace the placeholder cells wholesale:
        let fresh = Cell::default();
        fresh.borrow_mut().fval = 42.0;
        *fsloc() = fresh.clone();
        let held = fsloc().clone();
        assert!(Rc::ptr_eq(&held, &fresh));
        assert_eq!(fsloc().borrow().fval, 42.0);
        // views read the replaced cell (raw sval semantics)
        set_fs(b"y");
        assert_eq!(&*fs(), b"y");
    }

    #[test]
    fn ebuf_ring_matches_c_input_semantics() {
        let mut ring = EbufRing::new();
        assert_eq!(ring.ep, 0); // ep = ebuf
        assert_eq!(ring.byte_at_ep(), 0);
        // input() stores every returned char (EOF already mapped to 0)
        for (i, c) in b"abcde".iter().enumerate() {
            ring.put(*c);
            assert_eq!(ring.ep, i + 1);
            assert_eq!(ring.buf[i], *c);
        }
        assert_eq!(ring.byte_at_ep(), 0); // *ep: untouched static zero
        // a NUL overwrites the next slot but does not advance the cursor
        ring.put(0);
        assert_eq!(ring.ep, 5);
        assert_eq!(ring.buf[5], 0);
        // backstep (unput): wrap 0 -> EBUF_SIZE-1
        ring.backstep();
        assert_eq!(ring.ep, 4);
        // full ring: after 300 non-zero puts the cursor sits at the
        // one-past-end position 300, exactly like C's `ep == ebuf +
        // sizeof ebuf` after storing 300 chars (the wrap happens before
        // the *next* store); the byte-at-cursor read is beyond the ring,
        // where our model returns 0 (C's static-adjacency garbage).
        let mut r2 = EbufRing::new();
        for i in 0..EBUF_SIZE {
            r2.put(b'a' + (i % 26) as u8);
        }
        assert_eq!(r2.ep, EBUF_SIZE, "ep == ebuf+300 after 300 chars");
        assert_eq!(r2.buf[0], b'a');
        assert_eq!(r2.buf[299], b'n'); // slot i holds the char stored at i
        assert_eq!(r2.buf[13], b'n');
        assert_eq!(r2.byte_at_ep(), 0); // one-past-end read -> 0 in our model
        // the 301st char wraps the cursor to 0 and overwrites slot 0
        r2.put(b'X');
        assert_eq!(r2.ep, 1);
        assert_eq!(r2.buf[0], b'X');
        assert_eq!(r2.byte_at_ep(), b'b'); // oldest kept char is #2
        // a NUL store at the wrap boundary advances nothing
        r2.put(0);
        assert_eq!(r2.ep, 1);
        assert_eq!(r2.buf[1], 0);
        // reset (eprint's final `ep = ebuf`)
        r2.reset();
        assert_eq!(r2.ep, 0);
    }

    #[test]
    fn global_ebuf_helpers_roundtrip() {
        assert_eq!(ebuf_ep(), 0);
        assert_eq!(ebuf_byte_at_ep(), 0);
        ebuf_put(b'H');
        ebuf_put(b'i');
        assert_eq!(ebuf_ep(), 2);
        assert_eq!(ebuf_snapshot().0[..2], b"Hi"[..]);
        ebuf_backstep();
        assert_eq!(ebuf_ep(), 1);
        ebuf_reset();
        assert_eq!(ebuf_ep(), 0);
    }
}
