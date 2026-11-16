//! types.rs — core types, constants, and shared helpers of the One True AWK
//! C→Rust mirror (commit 240201426090, "version 20220303").
//!
//! This module mirrors the *type* layer of C `awk.h` (constants, Cell, Array,
//! Node, fa/rrow) plus a few cross-cutting facilities that the plan assigns to
//! this file:
//!   * `Awkfloat`/`BStr` aliases and the `Cell`/`Node`/`Array`/`Dfa` handles,
//!   * §1 value model (`Flags`, `Sval`, `CellInner`, `ArrayInner`),
//!   * §2 parse-tree model (`NodeInner`, `Slot`),
//!   * §6.1 DFA data types (`DfaInner`, `Rrow`, `Rval`, `Gtt`, `GttRow`),
//!   * §7.3 parser semantic values (`SemVal`),
//!   * §8 panic-based exit model (`Awexit`, `aw_fatal_panic`,
//!     `aw_exit_request`),
//!   * §4 global & debug macros (`awk_global!`, `dprintf!`),
//!   * §13 C-printf-compatible message writer (`cmsg::format_msg`),
//!   * §10/§11 libc shims (`cenv`).
//!
//! It depends on nothing else in the crate (std + libc only).

use std::cell::RefCell;
use std::rc::Rc;

// ---------------------------------------------------------------------------
// §0/§1 type aliases
// ---------------------------------------------------------------------------

/// awk float type: C `typedef double Awkfloat`.
pub type Awkfloat = f64;

/// Byte-string with C string semantics (bytes up to the first NUL), §0.4.
pub type BStr = Vec<u8>;

// CONTRACT-NOTE (deviation from the literal type-alias line in plan §1):
// the plan's §1 alias block shows `Cell = Rc<CellInner>`, but plan §0.3
// ("shared values are `Rc<Cell>` where `Cell = RefCell<CellInner>`"), §4
// ("`Cell` is `Rc<RefCell<..>>`"), the §1 *Get/set discipline* prose ("getters
// clone data out of the `RefCell`") and the §1 `cell_new()` body
// (`Rc::new(RefCell::new(CellInner::default()))`) all require interior
// mutability: C mutates `x->tval`, `x->sval`, ... pervasively through shared
// `Cell *` (`setsval`/`setfval`/`fldbld`/... all take `Cell *`).  A bare
// `Rc<CellInner>` would make every one of those writes inexpressible in safe
// Rust.  `Rc<RefCell<CellInner>>` keeps `Rc::ptr_eq` identity semantics and
// cheap clone; readers use `.borrow()`, writers `.borrow_mut()`.
pub type Cell = Rc<RefCell<CellInner>>;

/// Parse-tree node handle: C `Node *`.  Fields are immutable after
/// construction except the `next` chain link (C `nnext`, written only by
/// parse-time `linkum`), hence only `next` is `RefCell`.
pub type Node = Rc<NodeInner>;

/// Symbol-table / array handle: C `Array *`.
pub type Array = Rc<RefCell<ArrayInner>>;

/// Compiled-regex handle: C `fa *` (all fields mutable).
pub type Dfa = Rc<RefCell<DfaInner>>;

// ---------------------------------------------------------------------------
// §1.1 constants — exact values from awk.h (verified against awk.h:110-231)
// ---------------------------------------------------------------------------

// Cell.tval bits (awk.h:125-135)
pub const NUM: u32 = 0o01; // number value is valid
pub const STR: u32 = 0o02; // string value is valid
pub const DONTFREE: u32 = 0o04; // string space is not freeable
pub const CON: u32 = 0o10; // this is a constant
pub const ARR: u32 = 0o20; // this is an array
pub const FCN: u32 = 0o40; // this is a function name
pub const FLD: u32 = 0o100; // this is a field $1, $2, ...
pub const REC: u32 = 0o200; // this is $0
pub const CONVC: u32 = 0o400; // string was converted from number via CONVFMT
pub const CONVO: u32 = 0o1000; // string was converted from number via OFMT

// ctypes (awk.h:171-173); C relies on OCELL == NVALUE == 1.
pub const OCELL: u8 = 1;
pub const OBOOL: u8 = 2;
pub const OJUMP: u8 = 3;

// node types (awk.h:198-200)
pub const NVALUE: u8 = 1;
pub const NSTAT: u8 = 2;
pub const NEXPR: u8 = 3;

// Cell subtypes: csub (awk.h:176-183)
pub const CFREE: u8 = 7;
pub const CCOPY: u8 = 6;
pub const CCON: u8 = 5;
pub const CTEMP: u8 = 4;
pub const CNAME: u8 = 3;
pub const CVAR: u8 = 2;
pub const CFLD: u8 = 1;
pub const CUNK: u8 = 0;

// bool subtypes (awk.h:186-187)
pub const BTRUE: u8 = 11;
pub const BFALSE: u8 = 12;

// jump subtypes (awk.h:190-195)
pub const JEXIT: u8 = 21;
pub const JNEXT: u8 = 22;
pub const JBREAK: u8 = 23;
pub const JCONT: u8 = 24;
pub const JRET: u8 = 25;
pub const JNEXTFILE: u8 = 26;

// function types (awk.h:139-152; values matter: proctab / bltin switch)
pub const FLENGTH: i32 = 1;
pub const FSQRT: i32 = 2;
pub const FEXP: i32 = 3;
pub const FLOG: i32 = 4;
pub const FINT: i32 = 5;
pub const FSYSTEM: i32 = 6;
pub const FRAND: i32 = 7;
pub const FSRAND: i32 = 8;
pub const FSIN: i32 = 9;
pub const FCOS: i32 = 10;
pub const FATAN: i32 = 11;
pub const FTOUPPER: i32 = 12;
pub const FTOLOWER: i32 = 13;
pub const FFLUSH: i32 = 14;

// misc (awk.h:64,110,228-231; NFA/NARGS/PA2NUM/MAXLIN from the other C files
// as collected by plan §1.1; FOPEN_MAX = glibc's, matching the compiled C)
pub const NSYMTAB: i32 = 50; // initial size of a symbol table
pub const RECSIZE: usize = 8 * 1024; // sets limit on records, fields, etc.
// awk.h:230-233: `#define NCHARS (1256+3)` — the gototab row width is now
// sized for one UTF-8 "code page" of runes, not 8-bit bytes ("BUG: some
// overflows (caught) if we use 256"; "watch out in match(), etc.").
// Head b.c uses NCHARS as each row's *initial* entries allocation
// (resize_state b.c:172-176); rows grow past it via resize_gototab.
pub const NCHARS: usize = 1256 + 3; // DFA alphabet incl. sentinels
pub const HAT: i32 = (NCHARS + 2) as i32; // 1261: matches ^ in regexp
pub const NFA: usize = 128; // fa cache size (b.c)
pub const NARGS: usize = 50; // max args in a call (run.c)
pub const PA2NUM: usize = 50; // max pat,pat patterns (parse.c)
pub const MAXLIN: usize = 22; // b.c initial setvec size
pub const FOPEN_MAX: usize = 16; // glibc — initial nfiles (run.c stdinit)

// Token-range constants (FIRSTTOKEN..LASTTOKEN and friends) live in
// crate::tables — do NOT duplicate them here.  In particular `notlegal` needs
// awkgram::proctab and therefore lives in awkgram.rs, not here (plan §7.2).

/// C `char EMPTY[]` (lib.c) — empty string used by the tempcell template.
pub const EMPTY: &[u8] = b"";

// ---------------------------------------------------------------------------
// §1 Flags / Sval / CellInner
// ---------------------------------------------------------------------------

/// Cell.tval bit flags (C `int tval`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Flags(pub u32);

impl Flags {
    /// Non-zero test of `bits` against the flag word (C `tval & bits`).
    pub fn has(&self, bits: u32) -> bool {
        self.0 & bits != 0
    }
}

/// CellInner.sval storage, discriminated by the tval bits (plan §1, §3):
/// STR content, ARR tables, and FCN function bodies all alias this one slot
/// in C; here the role is part of the type.
#[derive(Clone, Debug)]
pub enum Sval {
    /// string value (tval has STR; also ARR-cells keep a leftover empty
    /// string when toggled, as in C)
    Str(BStr),
    /// tval has ARR (C: sval == (char *)Array)
    Table(Array),
    /// tval has FCN (C: sval == (char *)Node body)
    Body(Node),
}

/// C struct Cell (awk.h:93-102), as an owned, interior-mutable value.
#[derive(Debug)]
pub struct CellInner {
    /// OCELL | OBOOL | OJUMP
    pub ctype: u8,
    /// CCON..CUNK | BTRUE/BFALSE | JEXIT..JNEXTFILE
    pub csub: u8,
    /// name (symtab key / field number); empty = none (C NULL)
    pub nval: BStr,
    /// string / array / function-body value (role by tval)
    pub sval: Sval,
    /// value as number
    pub fval: Awkfloat,
    /// type info: STR|NUM|ARR|FCN|FLD|CON|DONTFREE|CONVC|CONVO
    pub tval: Flags,
    /// CONVFMT/OFMT *value* at conversion time (C `char *fmt` points into the
    /// OFMT/CONVFMT cell; value comparison is provably equivalent, plan §1)
    pub fmt: Option<BStr>,
    /// chain in symbol-table bucket / temp free list (C `struct Cell *cnext`)
    pub cnext: Option<Cell>,
}

/// Zeroed cell — matches C `{0}` / calloc'd storage (aw.h layout comment;
/// `sval` must be a *valid* variant, C leaves it NULL until set, so we use an
/// empty Str).
impl Default for CellInner {
    fn default() -> Self {
        CellInner {
            ctype: 0,
            csub: 0,
            nval: BStr::new(),
            sval: Sval::Str(BStr::new()),
            fval: 0.0,
            tval: Flags(0),
            fmt: None,
            cnext: None,
        }
    }
}

/// Fresh zeroed cell on the heap — the Rust analogue of C's malloc'd Cells.
pub fn cell_new() -> Cell {
    Rc::new(RefCell::new(CellInner::default()))
}

/// C struct Array (awk.h:104-108).
/// Default = the C calloc'd table: 0 elements, no buckets.
#[derive(Debug, Default)]
pub struct ArrayInner {
    /// elements in table right now
    pub nelem: i32,
    /// size of tab
    pub size: usize,
    /// hash table bucket heads (chained via Cell.cnext)
    pub tab: Vec<Option<Cell>>,
}

// ---------------------------------------------------------------------------
// §1.2 predicates — every awk.h `#define` macro becomes a `pub fn`
// (translators call these; never inline the bit tests)
// ---------------------------------------------------------------------------

pub fn isvalue(n: &Node) -> bool {
    n.ntype == NVALUE
}
pub fn isexpr(n: &Node) -> bool {
    n.ntype == NEXPR
}
pub fn isjump(c: &Cell) -> bool {
    c.borrow().ctype == OJUMP
}
pub fn isexit(c: &Cell) -> bool {
    c.borrow().csub == JEXIT
}
pub fn isbreak(c: &Cell) -> bool {
    c.borrow().csub == JBREAK
}
pub fn iscont(c: &Cell) -> bool {
    c.borrow().csub == JCONT
}
pub fn isnext(c: &Cell) -> bool {
    let csub = c.borrow().csub;
    csub == JNEXT || csub == JNEXTFILE
}
pub fn isret(c: &Cell) -> bool {
    c.borrow().csub == JRET
}
pub fn isrec(c: &Cell) -> bool {
    c.borrow().tval.has(REC)
}
pub fn isfld(c: &Cell) -> bool {
    c.borrow().tval.has(FLD)
}
pub fn isstr(c: &Cell) -> bool {
    c.borrow().tval.has(STR)
}
pub fn isnum(c: &Cell) -> bool {
    c.borrow().tval.has(NUM)
}
pub fn isarr(c: &Cell) -> bool {
    c.borrow().tval.has(ARR)
}
pub fn isfcn(c: &Cell) -> bool {
    c.borrow().tval.has(FCN)
}
pub fn istrue(c: &Cell) -> bool {
    c.borrow().csub == BTRUE
}
pub fn istemp(c: &Cell) -> bool {
    c.borrow().csub == CTEMP
}
/// C `freeable(p) ( ((p)->tval & (STR|DONTFREE)) == STR )` (awk.h:224)
pub fn freeable(c: &Cell) -> bool {
    (c.borrow().tval.0 & (STR | DONTFREE)) == STR
}

// CONTRACT-NOTE (awk.h:40 `xfree`, since commit 30791e0f "clean up
// xfree, remove redundant NULL check"): the C macro is now
// `{ free((void *)(intptr_t)(a)); (a) = NULL; }` — its former
// `if ((a) != NULL)` guard was deleted.  Behavior is unchanged: ISO C
// `free(NULL)` is a defined no-op, and the old guard only skipped the
// call when `a` was already NULL (it then stayed NULL, exactly as the
// unconditional `(a) = NULL;` leaves it today).  The port has no
// `xfree` code mirror: every C `xfree(p)` call site (run.c, tran.c,
// lib.c, b.c, parse.c) releases an owned payload that the mirror drops
// unconditionally — safe-Rust drop is NULL-free by construction, so it
// corresponds to the post-cleanup macro exactly (see `freeable`'s
// pairing above and the site comments, e.g. run.rs `tfree`/`tempfree`,
// b.rs `freefa`).

// ---------------------------------------------------------------------------
// §2 Node model + Slot
// ---------------------------------------------------------------------------

/// C struct Node (awk.h:156-162): parse tree / statement chain nodes.
/// `ntype` is never mutated after construction; `next` is the C `nnext` chain
/// link written only by parse-time `linkum`, so it is the sole RefCell field.
#[derive(Debug)]
pub struct NodeInner {
    /// NVALUE | NSTAT | NEXPR
    pub ntype: u8,
    /// token code (op id); junk (0) for value-wrapper nodes
    pub nobj: i32,
    /// source line number
    pub lineno: i32,
    /// C `narg[]` slots (variable-length in C; Vec here)
    pub args: Vec<Slot>,
    /// C `nnext` — next statement in a chain (parse-time only)
    pub next: RefCell<Option<Node>>,
}

/// One `Node *narg[]` slot (plan §2.1).  C type-erases Cells, DFAs and small
/// ints into `Node *`; here the erasure is explicit and safe.  There is NO Str
/// variant: regexp text never lives directly in a parse-tree slot (plan §2.1).
#[derive(Clone, Debug)]
pub enum Slot {
    /// C: NULL / NIL / 0
    Nil,
    /// C: `(Node *)(long)i` from itonp() — ARG idx, BLTIN code, redirection
    /// char ('|'=124, GT, APPEND, LT, LE), pair counter, STRING(337)/
    /// REGEXPR(338) tags in SPLIT a[3], regexp-leaf CHAR values; AND the
    /// `(Node *)1` "not a const regexp" flag is also Int(1) — legal because
    /// such slots are only tested for NULL-ness or int-ness.
    Int(i32),
    /// C: raw Cell* in a node slot (NVALUE wrapper narg[0], VARNF, CALL fcn
    /// cell, VAR token cells, ...)
    Cell(Cell),
    /// C: real child node / list head
    Node(Node),
    /// C: `fa*` cast to Node* (MATCH/MATCHFCN a[2], SPLIT a[2], SUB/GSUB a[1])
    Dfa(Dfa),
}

impl Slot {
    pub fn is_nil(&self) -> bool {
        matches!(self, Slot::Nil)
    }
}

// ---------------------------------------------------------------------------
// §6.1 DFA data types (C struct fa / rrow, awk.h:233-271)
// ---------------------------------------------------------------------------

/// C struct fa (awk.h:258-271).  Default = the C calloc'd fa.
#[derive(Debug, Default)]
pub struct DfaInner {
    /// Per-state transition-cache rows: one [`GttRow`] per DFA state
    /// (C `gtt *gototab`, awk.h:259 — the row structs, not a
    /// `gtt **`/fixed-width layout: each row owns a growable `entries`
    /// array, initially calloc'd at NCHARS entries by resize_state
    /// (b.c:143-184) and doubled on demand by resize_gototab
    /// (b.c:599-612)).  The live entries `[0..inuse)` of a row stay
    /// sorted by `ch` and are binary-searched by C's bsearch-based
    /// get_gototab/set_gototab (b.c:614-688); C's old `fa.gototab_len`
    /// field is gone — every row tracks its own allocated/inuse.
    pub gototab: Vec<GttRow>,
    /// accept flag per state (0/1) (C `uschar *out`)
    pub out: Vec<u8>,
    /// regexp source, cached for fatab compare (C `uschar *restr`)
    pub restr: BStr,
    /// per state: posns[s][0] = count, then positions (C `int **posns`)
    pub posns: Vec<Vec<i32>>,
    /// allocated rows
    pub state_count: usize,
    /// anchored regexp
    pub anchor: bool,
    /// LRU stamp (C field `use` — Rust keyword, hence `use_`)
    pub use_: i32,
    pub initstat: i32,
    pub curstat: i32,
    pub accept: i32,
    /// C `struct rrow re[1]` variable tail
    pub re: Vec<Rrow>,
}

/// C struct rrow.
#[derive(Clone, Debug)]
pub struct Rrow {
    /// CHAR/DOT/CCL/NCCL/FINAL/ALL/EMPTYRE/...
    pub ltype: i32,
    /// C union { int i; Node *np; uschar *up; int *rp; } — only I/R are ever
    /// stored: `I` for CHAR leaves (union member `i`), `R` for CCL/NCCL
    /// member content (union member `rp`).
    pub lval: Rval,
    /// [0] = count then the list (C `int *lfollow` with *p = count)
    pub lfollow: Vec<i32>,
}

/// C rrow.lval union content.
#[derive(Clone, Debug)]
pub enum Rval {
    /// CHAR leaf value / HAT (union member `i`)
    I(i32),
    /// CCL/NCCL member rune array (union member `rp`, awk.h:242): the
    /// `int *` that C `cclenter` returns — members then a trailing 0
    /// terminator, and the empty class is just `[0]`.
    R(Vec<i32>),
}

/// C `typedef struct gtte { unsigned int ch; unsigned int state; } gtte;`
/// (awk.h:247-250) — one gototab entry: the transition of a state on
/// input rune `ch` lands in `state`.  `ch == 0`/`state == 0` is an empty
/// slot (0 is also "no cached transition", so a {ch:0,state:0} live
/// entry answers 0 like a miss).
#[derive(Clone, Copy, Debug, Default)]
pub struct Gtt {
    /// input rune (utf-32 value) this entry transitions on; 0 = empty slot
    pub ch: u32,
    /// target state (0 = empty slot)
    pub state: u32,
}

/// C `typedef struct gtt` (awk.h:252-256) — one gototab row per DFA
/// state: a growable, sorted (by ch) array of live [`Gtt`] entries.
/// `entries.len() == allocated` is an invariant kept by the resize
/// helpers; entries at `inuse..allocated` are stale slots kept zeroed
/// (C calloc/clear zero them, and since 1c424b1 `resize_gototab`
/// memsets the realloc tail to zero too — b.c:599-612, see b.rs
/// `resize_gototab`).
#[derive(Clone, Debug, Default)]
pub struct GttRow {
    pub allocated: usize, // C size_t allocated
    pub inuse: usize,     // C size_t inuse
    pub entries: Vec<Gtt>, // C gtte *entries — len == allocated
}

// ---------------------------------------------------------------------------
// §7.3 semantic value (bison %union { Node*p; Cell*cp; int i; char*s })
// ---------------------------------------------------------------------------

/// YYSTYPE — untagged in C; each rule's %type fixes the member.  Only ever
/// moved/cloned by value (all payloads are cheap Rc handles or buffers).
#[derive(Clone, Debug)]
pub enum SemVal {
    /// int tokens; also `yylval.i`
    I(i32),
    /// Node * (values of %type <p>)
    P(Node),
    /// Cell * (VAR IVAR VARNF CALL NUMBER STRING tokens)
    Cp(Cell),
    /// char * (REGEXPR token)
    S(BStr),
}

impl Default for SemVal {
    /// bison's default `$$`/`yylval` value is integer 0.
    fn default() -> Self {
        SemVal::I(0)
    }
}

// ---------------------------------------------------------------------------
// §8 exit model — panic payloads instead of C exit()/longjmp (plan §8)
// ---------------------------------------------------------------------------

/// Panic payload type for the two non-local exits of the C program.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Awexit {
    /// FATAL() — the message is already printed; the process must exit 2.
    Fatal,
    /// awk `exit` — longjmp(env, 1) from jump() EXIT (run.c:361-368);
    /// `errorflag` holds the exit code.
    ExitCode,
}

/// Longjmp-equivalent of C `exit(2)` after FATAL — raised by lib::FATAL.
pub fn aw_fatal_panic() -> ! {
    // SAFETY-free: panic_any is safe; payload is downcast at the catch_unwind
    // boundaries in main::awk_main / run::program.
    std::panic::panic_any(Awexit::Fatal)
}

/// Longjmp-equivalent of C `longjmp(env, 1)` from the EXIT case of jump().
pub fn aw_exit_request() -> ! {
    std::panic::panic_any(Awexit::ExitCode)
}

// ---------------------------------------------------------------------------
// C-string helpers (C string semantics on byte slices, §0.4)
// ---------------------------------------------------------------------------

/// C strlen on a byte slice: index of the first NUL byte, else the length.
pub fn cstr_len(s: &[u8]) -> usize {
    match s.iter().position(|&b| b == 0) {
        Some(i) => i,
        None => s.len(),
    }
}

/// C strcmp on the NUL-truncated views: -1 / 0 / 1 (byte-wise unsigned
/// comparison, exactly like C's memcmp-style strcmp).
pub fn cstr_cmp(a: &[u8], b: &[u8]) -> i32 {
    let aa = &a[..cstr_len(a)];
    let bb = &b[..cstr_len(b)];
    let n = aa.len().min(bb.len());
    for i in 0..n {
        if aa[i] != bb[i] {
            return if aa[i] < bb[i] { -1 } else { 1 };
        }
    }
    match aa.len().cmp(&bb.len()) {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    }
}

/// C strcmp(...) == 0 on the NUL-truncated views.
pub fn cstr_eq(a: &[u8], b: &[u8]) -> bool {
    cstr_cmp(a, b) == 0
}

/// Copy the bytes up to the first NUL (C strcpy of a bounded source).
pub fn to_c_string_bytes(s: &[u8]) -> Vec<u8> {
    s[..cstr_len(s)].to_vec()
}

// ---------------------------------------------------------------------------
// §4 macros — one consistent global idiom (plan §4) and the dbg printer
// ---------------------------------------------------------------------------

/// Declare one C file-scope global as a thread-local `RefCell` with an
/// accessor function of the same name returning `RefMut<'static, T>`.
/// Usage mirrors C exactly: `*foo() = x;` reads/writes `*foo()`; a borrow
/// must end before the next call that could touch the same global.
#[macro_export]
macro_rules! awk_global {
    ($tls:ident, $name:ident : $ty:ty = $init:expr) => {
        ::std::thread_local! {
            static $tls: ::std::cell::RefCell<Option<&'static ::std::cell::RefCell<$ty>>> =
                ::std::cell::RefCell::new(None);
        }
        pub fn $name() -> ::std::cell::RefMut<'static, $ty> {
            // The slot borrow is released inside `with`; the `&'static
            // RefCell` itself is a plain (Copy) reference that may leave
            // the closure, and `borrow_mut` on a `&'static RefCell` yields
            // the `RefMut<'static, _>` the accessor signature promises.
            // Safe: the box is leaked, so the cell outlives every guard
            // taken from it, and per-thread state is exactly what
            // `thread_local!` semantics require.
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

/// C `DPRINTF(...)` — awk.h:51 `if (dbg) printf(__VA_ARGS__)`.  Debug output
/// goes to stderr (plan §4: no byte-parity chase on dbg output).  The
/// `$crate::g::dbg()` reference only resolves when the macro *expands* at a
/// call site, so this compiles even before g.rs exists.
#[macro_export]
macro_rules! dprintf {
    ($($a:tt)*) => {
        if *$crate::g::dbg() != 0 { eprintln!($($a)*) }
    };
}

// ---------------------------------------------------------------------------
// §13 message-writer: types::cmsg::format_msg — a mini C-snprintf that
// byte-matches glibc for the format space of awk's fixed catalog messages.
// ---------------------------------------------------------------------------

pub mod cmsg {
    use super::BStr;

    /// Typed vararg element matching the C call-site argument (plan §13/§14).
    #[derive(Clone, Debug)]
    pub enum MsgArg {
        /// C `char *` for %s
        S(BStr),
        /// C `int`/`long`/`long long` for %d %i %ld (varargs promote ints to
        /// int and longs stay long; i64 covers both)
        D(i64),
        /// C `unsigned`/`size_t` for %u %zu
        U(u64),
        /// C `double` for %f %g %e
        F(f64),
        /// C `int` rendered as one byte for %c
        C(u8),
        /// C `void *` for %p (rendered like glibc: `0x...` / `(nil)`)
        P(u64),
        /// C `unsigned int` for %o %x
        O(u32),
    }

    /// Render one C-printf directive body to glibc-identical bytes.
    fn exp_digits(e: i32, out: &mut Vec<u8>) {
        // glibc exponent: sign always, minimum two digits ("e+06", "e-05",
        // "e+308").
        out.push(b'e');
        if e < 0 {
            out.push(b'-');
        } else {
            out.push(b'+');
        }
        let a = e.unsigned_abs();
        if a < 10 {
            out.push(b'0');
        }
        out.extend_from_slice(a.to_string().as_bytes());
    }

    /// Split Rust's scientific rendering "m.mmmme±X" into mantissa bytes and
    /// the (signed) decimal exponent.
    fn split_sci(s: &str) -> (String, i32) {
        let p = s.find('e').expect("scientific form has 'e'");
        let exp: i32 = s[p + 1..].parse().expect("exponent digits");
        (s[..p].to_string(), exp)
    }

    /// Strip trailing zeros of a %g *fraction* (then a trailing dot) —
    /// glibc %g default behavior.  Integer digits are never stripped
    /// ("100000" stays "100000"); the `#` alternate form is never used by
    /// the catalog.
    fn strip_g(s: &str) -> String {
        let Some(dot) = s.find('.') else {
            return s.to_string();
        };
        let int = &s[..dot];
        let frac = s[dot + 1..].trim_end_matches('0');
        if frac.is_empty() {
            int.to_string()
        } else {
            format!("{}.{}", int, frac)
        }
    }

    /// sign byte for specials: glibc prints "-nan"/"-inf" for negative ones.
    fn sign_of(v: f64) -> &'static [u8] {
        if v.is_sign_negative() { b"-" } else { b"" }
    }

    /// glibc `%.{prec}f` bytes.  Digit source: Rust's exact, correctly
    /// rounded fixed formatting ({:.*}); specials and the sign of zero are
    /// handled explicitly (Rust prints "NaN", glibc "nan"; Rust keeps
    /// "-0.000000" — verified identical to glibc).
    fn render_f(v: f64, prec: usize) -> String {
        if v.is_nan() {
            let mut s = sign_of(v).to_vec();
            s.extend_from_slice(b"nan");
            return String::from_utf8(s).unwrap();
        }
        if v.is_infinite() {
            let mut s = sign_of(v).to_vec();
            s.extend_from_slice(b"inf");
            return String::from_utf8(s).unwrap();
        }
        format!("{:.*}", prec, v)
    }

    /// glibc `%.{prec}e` bytes (lowercase 'e', sign always, 2-digit minimum
    /// exponent).
    fn render_e(v: f64, prec: usize) -> String {
        if v.is_nan() {
            let mut s = sign_of(v).to_vec();
            s.extend_from_slice(b"nan");
            return String::from_utf8(s).unwrap();
        }
        if v.is_infinite() {
            let mut s = sign_of(v).to_vec();
            s.extend_from_slice(b"inf");
            return String::from_utf8(s).unwrap();
        }
        let s = format!("{:.*e}", prec, v);
        let (mant, e) = split_sci(&s);
        let mut out = mant.into_bytes();
        exp_digits(e, &mut out);
        String::from_utf8(out).unwrap()
    }

    /// glibc `%g` (default precision 6; explicit precision 0 counts as 1).
    ///
    /// Model verified against glibc (see golden tests): the value is rounded
    /// to `p` significant digits first; the *post-rounding* decimal exponent
    /// X' decides the style — X' < -4 or X' >= p ⇒ exponential (precision
    /// p-1), else fixed with p-1-X' decimals; trailing zeros (and a trailing
    /// dot) are stripped in both styles.  glibc re-decides after rounding:
    /// e.g. %g of 9.999999e-5 (X=-5, rounds to 1.00000e-4, X'=-4) prints
    /// fixed "0.0001", and %.1g of 9.5 prints "1e+01" (rounds to 10).
    fn render_g(v: f64, prec: usize) -> String {
        if v.is_nan() {
            let mut s = sign_of(v).to_vec();
            s.extend_from_slice(b"nan");
            return String::from_utf8(s).unwrap();
        }
        if v.is_infinite() {
            let mut s = sign_of(v).to_vec();
            s.extend_from_slice(b"inf");
            return String::from_utf8(s).unwrap();
        }
        let p = if prec == 0 { 1 } else { prec };
        if v == 0.0 {
            return if v.is_sign_negative() { "-0" } else { "0" }.to_string();
        }
        // Correctly rounded p-significant-digit rendering with the exponent
        // normalized (Rust {:.*e} absorbs any rounding carry into the
        // exponent: 9.999995e5 @ prec 5 → "1.00000e6").
        let s = format!("{:.*e}", p - 1, v);
        let (mant, xp) = split_sci(&s);
        if xp < -4 || xp >= p as i32 {
            // exponential style: strip trailing zeros of the mantissa
            strip_g(&mant) + &exp_to_string(xp)
        } else {
            // fixed style: recompute at the same rounding point
            let dec = (p as i32 - 1 - xp) as usize;
            strip_g(&format!("{:.*}", dec, v))
        }
    }

    /// "e+06" style exponent tail as a String (shared by %g output).
    fn exp_to_string(e: i32) -> String {
        let mut v = Vec::new();
        exp_digits(e, &mut v);
        String::from_utf8(v).unwrap()
    }

    fn fmt_float(v: f64, conv: u8, prec: usize) -> String {
        match conv {
            b'f' => render_f(v, prec),
            b'e' => render_e(v, prec),
            _ => render_g(v, prec),
        }
    }

    /// Append `body` honoring C width/flags: `-` left-aligns, `0` zero-pads
    /// (for numerics glibc inserts the zeros after the sign, e.g. %05d of -42
    /// → "-0042", %08.3f of -0.0 → "-000.000").
    fn pad_emit(out: &mut Vec<u8>, body: &[u8], width: usize, left: bool, zero: bool) {
        if body.len() >= width {
            out.extend_from_slice(body);
            return;
        }
        let n = width - body.len();
        if left {
            out.extend_from_slice(body);
            out.resize(out.len() + n, b' ');
            return;
        }
        if zero && !body.is_empty() && (body[0] == b'-' || body[0] == b'+') {
            out.push(body[0]);
            out.resize(out.len() + n, b'0');
            out.extend_from_slice(&body[1..]);
            return;
        }
        if zero {
            out.resize(out.len() + n, b'0');
            out.extend_from_slice(body);
            return;
        }
        out.resize(out.len() + n, b' ');
        out.extend_from_slice(body);
    }

    /// pad an unsigned digit core with an optional sign (for d/i/u/x/o).
    fn pad_int(
        out: &mut Vec<u8>,
        neg: bool,
        digits: &[u8],
        width: usize,
        left: bool,
        zero: bool,
        prec_min: usize,
    ) {
        // precision minimum: pad digits with zeros to prec_min
        let mut d = Vec::with_capacity(digits.len() + 4);
        if digits.len() < prec_min {
            d.resize(prec_min - digits.len(), b'0');
        }
        d.extend_from_slice(digits);
        let mut body = Vec::with_capacity(d.len() + 1);
        if neg {
            body.push(b'-');
        }
        body.extend_from_slice(&d);
        pad_emit(out, &body, width, left, zero);
    }

    fn digits_u64(mut v: u64) -> Vec<u8> {
        if v == 0 {
            return vec![b'0'];
        }
        let mut d = Vec::new();
        while v > 0 {
            d.push(b'0' + (v % 10) as u8);
            v /= 10;
        }
        d.reverse();
        d
    }

    fn digits_i64(v: i64) -> (bool, Vec<u8>) {
        if v == i64::MIN {
            return (true, digits_u64(9223372036854775808));
        }
        if v < 0 {
            (true, digits_u64(v.unsigned_abs()))
        } else {
            (false, digits_u64(v as u64))
        }
    }

    fn digits_u32_radix(mut v: u32, radix: u32) -> Vec<u8> {
        if v == 0 {
            return vec![b'0'];
        }
        let mut d = Vec::new();
        while v > 0 {
            let c = v % radix;
            d.push(if c < 10 {
                b'0' + c as u8
            } else {
                b'a' + (c - 10) as u8
            });
            v /= radix;
        }
        d.reverse();
        d
    }

    /// Lowercase hexadecimal digits for a 64-bit value (glibc %p rendering).
    fn hex64(mut v: u64) -> Vec<u8> {
        if v == 0 {
            return vec![b'0'];
        }
        let mut d = Vec::new();
        while v > 0 {
            let c = (v & 0xf) as u8;
            d.push(if c < 10 { b'0' + c } else { b'a' + (c - 10) });
            v >>= 4;
        }
        d.reverse();
        d
    }

    /// Fetch the next argument for a directive; missing/extra args are the
    /// translator's bug — return None and let the caller emit nothing.
    fn next_arg<'a>(args: &'a [MsgArg], ai: &mut usize) -> Option<&'a MsgArg> {
        let a = args.get(*ai);
        if a.is_some() {
            *ai += 1;
        }
        a
    }

    /// C-printf-compatible writer for awk's fixed message catalog (plan §13).
    ///
    /// Supported directives: `%s %d %i %u %f %g %e %zu %ld %o %x %p %c %%`
    /// with optional `-`/`0` flags, decimal width and `.`precision; `%s`/`%f`
    /// precision and width are the ones actually used by the catalog
    /// (%.10s, %.20s, %.30s).  `%s` prints the bytes up to the first NUL;
    /// `fmt` is itself a C string (scan stops at NUL).  Float rendering
    /// byte-matches glibc (see render_f/render_e/render_g + golden tests).
    pub fn format_msg(fmt: &[u8], args: &[MsgArg]) -> BStr {
        let mut out: Vec<u8> = Vec::with_capacity(fmt.len() + 16);
        let mut ai: usize = 0;
        let mut i: usize = 0;
        while i < fmt.len() && fmt[i] != 0 {
            if fmt[i] != b'%' {
                out.push(fmt[i]);
                i += 1;
                continue;
            }
            i += 1; // skip '%'
            let spec_start = i;
            let mut left = false;
            let mut zero = false;
            loop {
                match fmt.get(i) {
                    Some(b'-') => {
                        left = true;
                        i += 1;
                    }
                    Some(b'0') => {
                        zero = true;
                        i += 1;
                    }
                    Some(b'+') | Some(b' ') | Some(b'#') | Some(b'\'') => i += 1,
                    _ => break,
                }
            }
            let mut width: usize = 0;
            while let Some(&d) = fmt.get(i) {
                if !d.is_ascii_digit() {
                    break;
                }
                width = width.saturating_mul(10).saturating_add((d - b'0') as usize);
                i += 1;
            }
            let mut prec: Option<usize> = None;
            if fmt.get(i) == Some(&b'.') {
                i += 1;
                let mut p: usize = 0;
                while let Some(&d) = fmt.get(i) {
                    if !d.is_ascii_digit() {
                        break;
                    }
                    p = p.saturating_mul(10).saturating_add((d - b'0') as usize);
                    i += 1;
                }
                prec = Some(p);
            }
            // length modifiers: h l L z j t q (glibc also tolerates ll, etc.)
            while let Some(&m) = fmt.get(i) {
                if matches!(m, b'h' | b'l' | b'L' | b'z' | b'j' | b't' | b'q') {
                    i += 1;
                } else {
                    break;
                }
            }
            let Some(&conv) = fmt.get(i) else {
                // trailing '%' with no directive: glibc prints the '%'
                out.push(b'%');
                break;
            };
            i += 1;
            match conv {
                b'%' => out.push(b'%'),
                b's' => {
                    let Some(MsgArg::S(s)) = next_arg(args, &mut ai) else {
                        continue;
                    };
                    let s = &s[..super::cstr_len(s)];
                    // no precision → no truncation; explicit .p limits bytes
                    let n = match prec {
                        None => s.len(),
                        Some(p) => s.len().min(p),
                    };
                    pad_emit(&mut out, &s[..n], width, left, false);
                }
                b'c' => {
                    let Some(MsgArg::C(c)) = next_arg(args, &mut ai) else {
                        continue;
                    };
                    let body = [*c];
                    pad_emit(&mut out, &body, width, left, false);
                }
                b'd' | b'i' => {
                    let Some(MsgArg::D(v)) = next_arg(args, &mut ai) else {
                        continue;
                    };
                    let (neg, digits) = digits_i64(*v);
                    pad_int(&mut out, neg, &digits, width, left, zero, prec.unwrap_or(0));
                }
                b'u' => {
                    let Some(MsgArg::U(v)) = next_arg(args, &mut ai) else {
                        continue;
                    };
                    pad_int(
                        &mut out,
                        false,
                        &digits_u64(*v),
                        width,
                        left,
                        zero,
                        prec.unwrap_or(0),
                    );
                }
                b'o' => {
                    let Some(MsgArg::O(v)) = next_arg(args, &mut ai) else {
                        continue;
                    };
                    pad_int(
                        &mut out,
                        false,
                        &digits_u32_radix(*v, 8),
                        width,
                        left,
                        zero,
                        prec.unwrap_or(0),
                    );
                }
                b'x' => {
                    let Some(MsgArg::O(v)) = next_arg(args, &mut ai) else {
                        continue;
                    };
                    pad_int(
                        &mut out,
                        false,
                        &digits_u32_radix(*v, 16),
                        width,
                        left,
                        zero,
                        prec.unwrap_or(0),
                    );
                }
                b'p' => {
                    let Some(MsgArg::P(v)) = next_arg(args, &mut ai) else {
                        continue;
                    };
                    if *v == 0 {
                        pad_emit(&mut out, b"(nil)", width, left, false);
                    } else {
                        let mut body = Vec::new();
                        body.extend_from_slice(b"0x");
                        body.extend_from_slice(&hex64(*v));
                        pad_emit(&mut out, &body, width, left, false);
                    }
                }
                b'f' | b'e' | b'g' => {
                    let Some(MsgArg::F(v)) = next_arg(args, &mut ai) else {
                        continue;
                    };
                    // glibc default precision is 6 for f/e/g; an explicit
                    // precision of 0 counts as 1 for %g (C99).
                    let mut p = prec.unwrap_or(6);
                    if conv == b'g' && p == 0 {
                        p = 1;
                    }
                    let body = fmt_float(*v, conv, p);
                    // glibc never zero-pads the non-finite spellings: with
                    // the 0 flag, nan/inf are space-padded like %-style.
                    let z = zero && v.is_finite();
                    pad_emit(&mut out, body.as_bytes(), width, left, z);
                }
                _ => {
                    // Unknown directive: glibc prints the '%' literally and
                    // the spec text verbatim without consuming an argument.
                    out.push(b'%');
                    i = spec_start;
                }
            }
        }
        out
    }
}

// ---------------------------------------------------------------------------
// §10/§11 cenv — libc shim (locale, ctype, random), plan §10-11
// ---------------------------------------------------------------------------

/// Tiny FFI shim over libc reproducing the C runtime surface awk depends on:
/// locale-aware byte classification (main.c setlocale(LC_CTYPE,"") +
/// LC_NUMERIC "C"), MB_CUR_MAX, and glibc's random()/srandom() sequence
/// (run.c FRAND/FSRAND, main.c seed init).  All the unsafe this module needs
/// is confined to the two extern blocks and the wrapper bodies below: every
/// call site documents its SAFETY precondition, and callers of cenv stay
/// entirely safe.
pub mod cenv {
    use libc::c_int;

    // CONTRACT-NOTE: the libc 0.2.149 on the local registry mirror does not
    // declare these glibc symbols (towupper/towlower/mblen/srandom/random/
    // __ctype_get_mb_cur_max); the signatures below match glibc's headers
    // exactly (wint_t = u32, random() returns long).  Declared here so cenv
    // stays a single safe facade over the C runtime.
    unsafe extern "C" {
        #[link_name = "towupper"]
        fn c_towupper(wc: u32) -> u32;
        #[link_name = "towlower"]
        fn c_towlower(wc: u32) -> u32;
        #[link_name = "mblen"]
        fn c_mblen(s: *const libc::c_char, n: libc::size_t) -> libc::c_int;
        #[link_name = "__ctype_get_mb_cur_max"]
        fn c_mb_cur_max() -> libc::size_t;
        #[link_name = "srandom"]
        fn c_srandom(seed: libc::c_uint);
        #[link_name = "random"]
        fn c_random() -> libc::c_long;
    }

    // glibc libm wrappers with real errno semantics (lib.c errcheck reads
    // errno after exp/log/sqrt/pow; Rust std math never sets errno).
    // `#[link(name = "m")]` makes rustc pass -lm at final link.
    #[link(name = "m")]
    unsafe extern "C" {
        #[link_name = "exp"]
        fn c_exp(x: f64) -> f64;
        #[link_name = "log"]
        fn c_log(x: f64) -> f64;
        #[link_name = "sqrt"]
        fn c_sqrt(x: f64) -> f64;
        #[link_name = "pow"]
        fn c_pow(x: f64, y: f64) -> f64;
    }

    /// Clear errno (C run.c sets `errno = 0` before each errcheck'd libm call).
    pub fn errno_clear() {
        // SAFETY: __errno_location returns a pointer to the thread's errno.
        unsafe {
            *libc::__errno_location() = 0;
        }
    }

    /// Read and clear errno (C errcheck zeroes errno after handling).
    pub fn errno_take() -> i32 {
        // SAFETY: __errno_location returns a pointer to the thread's errno.
        unsafe {
            let p = libc::__errno_location();
            let v = *p;
            *p = 0;
            v
        }
    }

    /// C `exp(x)` with glibc errno semantics.
    pub fn math_exp(x: f64) -> f64 {
        // SAFETY: exp takes any finite or infinite double.
        unsafe { c_exp(x) }
    }

    /// C `log(x)` with glibc errno semantics.
    pub fn math_log(x: f64) -> f64 {
        // SAFETY: log takes any double (domain errors set errno EDOM).
        unsafe { c_log(x) }
    }

    /// C `sqrt(x)` with glibc errno semantics.
    pub fn math_sqrt(x: f64) -> f64 {
        // SAFETY: sqrt takes any double (domain errors set errno EDOM).
        unsafe { c_sqrt(x) }
    }

    /// C `pow(x, y)` with glibc errno semantics.
    pub fn math_pow(x: f64, y: f64) -> f64 {
        // SAFETY: pow takes any doubles (domain/range errors set errno).
        unsafe { c_pow(x, y) }
    }

    /// main.c:115 `setlocale(LC_CTYPE, "")`.
    pub fn setlocale_ctype() {
        // SAFETY: mirrors the C call exactly; the "" locale name is a static
        // NUL-terminated string, LC_CTYPE is a valid category constant.
        unsafe {
            libc::setlocale(libc::LC_CTYPE, c"".as_ptr());
        }
    }

    macro_rules! ctype_fn {
        ($name:ident) => {
            /// locale-driven libc classification of one byte (0..=255)
            pub fn $name(c: u8) -> bool {
                // SAFETY: c is a valid c_int in [0,255]; libc ctype calls are
                // safe for any byte value per glibc's implementation.
                unsafe { libc::$name(c as c_int) != 0 }
            }
        };
    }

    ctype_fn!(isalpha);
    ctype_fn!(isalnum);
    ctype_fn!(isdigit);
    ctype_fn!(isspace);
    ctype_fn!(isupper);
    ctype_fn!(islower);
    ctype_fn!(isxdigit);
    ctype_fn!(isprint);
    ctype_fn!(isgraph);
    ctype_fn!(ispunct);
    ctype_fn!(iscntrl);
    ctype_fn!(isblank);

    /// Locale-driven single-byte case conversion (C `toupper(int)`).
    pub fn toupper(c: u8) -> u8 {
        // SAFETY: valid byte value; glibc toupper is total on 0..=255.
        unsafe { libc::toupper(c as c_int) as u8 }
    }

    /// Locale-driven single-byte case conversion (C `tolower(int)`).
    pub fn tolower(c: u8) -> u8 {
        // SAFETY: valid byte value; glibc tolower is total on 0..=255.
        unsafe { libc::tolower(c as c_int) as u8 }
    }

    /// Wide-char case conversion (run.c's towupper wrapper).
    pub fn towupper(c: u32) -> u32 {
        // SAFETY: wint_t is u32 on glibc; towupper is total.
        unsafe { c_towupper(c) }
    }

    /// Wide-char case conversion (run.c's towlower wrapper).
    pub fn towlower(c: u32) -> u32 {
        // SAFETY: wint_t is u32 on glibc; towlower is total.
        unsafe { c_towlower(c) }
    }

    /// C `mblen(s, n)` on a byte slice (n = slice length).
    pub fn mblen(s: &[u8]) -> i32 {
        // SAFETY: s.as_ptr() points to a buffer of s.len() readable bytes
        // for the duration of the call, as C mblen requires.
        unsafe { c_mblen(s.as_ptr().cast(), s.len()) }
    }

    /// C `MB_CUR_MAX` — max bytes in a multibyte char under the active
    /// locale (glibc's __ctype_get_mb_cur_max()).
    pub fn mb_cur_max() -> usize {
        // SAFETY: glibc exported accessor for MB_CUR_MAX.
        unsafe { c_mb_cur_max() }
    }

    /// glibc srandom(seed) — same generator/state as the C awk.
    pub fn srandom(seed: u32) {
        // SAFETY: srandom takes any unsigned seed value.
        unsafe {
            c_srandom(seed);
        }
    }

    /// glibc random() → [0, 2^31).  Its sole caller (bltin's FRAND arm,
    /// run.c:2130-2134) divides by 2^31 == 2147483648.0 (0x80000000,
    /// run.c:2133), per commit 2648395d which restored the pre-04b13ebe
    /// divisor (04b13ebe's RAND_MAX division was reverted).
    pub fn random() -> i32 {
        // SAFETY: glibc random() returns a long in [0, 2^31); the narrowing
        // cast is exactly C's implicit long→int uses in run.c/main.c.
        unsafe { c_random() as i32 }
    }
}

#[cfg(test)]
mod tests {
    // The float tests deliberately pin bit-exact decimal spellings of
    // literals (e.g. 0.00009999999999999999, 123456789.123456789): the
    // "excessive precision" is the value under test.
    #![allow(clippy::excessive_precision)]

    use super::cmsg::{MsgArg, format_msg};
    use super::*;

    #[test]
    fn constants_have_c_values() {
        // awk.h octal tval bits
        assert_eq!(NUM, 0o01);
        assert_eq!(STR, 0o02);
        assert_eq!(DONTFREE, 0o04);
        assert_eq!(CON, 0o10);
        assert_eq!(ARR, 0o20);
        assert_eq!(FCN, 0o40);
        assert_eq!(FLD, 0o100);
        assert_eq!(REC, 0o200);
        assert_eq!(CONVC, 0o400);
        assert_eq!(CONVO, 0o1000);
        assert_eq!(OCELL, 1);
        assert_eq!(OBOOL, 2);
        assert_eq!(OJUMP, 3);
        assert_eq!(NVALUE, 1);
        assert_eq!(NSTAT, 2);
        assert_eq!(NEXPR, 3);
        assert_eq!(
            (CFREE, CCOPY, CCON, CTEMP, CNAME, CVAR, CFLD, CUNK),
            (7, 6, 5, 4, 3, 2, 1, 0)
        );
        assert_eq!(BTRUE, 11);
        assert_eq!(BFALSE, 12);
        assert_eq!(
            (JEXIT, JNEXT, JBREAK, JCONT, JRET, JNEXTFILE),
            (21, 22, 23, 24, 25, 26)
        );
        assert_eq!(FLENGTH, 1);
        assert_eq!(FFLUSH, 14);
        assert_eq!(NSYMTAB, 50);
        assert_eq!(RECSIZE, 8192);
        assert_eq!(NCHARS, 1259);
        assert_eq!(HAT, 1261);
        assert_eq!(NFA, 128);
        assert_eq!(NARGS, 50);
        assert_eq!(PA2NUM, 50);
        assert_eq!(MAXLIN, 22);
        assert_eq!(FOPEN_MAX, 16);
    }

    #[test]
    fn cell_default_and_new() {
        let c = cell_new();
        {
            let b = c.borrow();
            assert_eq!(b.ctype, 0);
            assert_eq!(b.csub, 0);
            assert!(b.nval.is_empty());
            assert!(matches!(&b.sval, Sval::Str(s) if s.is_empty()));
            assert_eq!(b.fval, 0.0);
            assert_eq!(b.tval.0, 0);
            assert!(b.fmt.is_none());
            assert!(b.cnext.is_none());
        }
        // Cell::default() usable as `awk_global!(x: Cell = Cell::default())`
        let c2: Cell = Cell::default();
        assert_eq!(c2.borrow().fval, 0.0);
        // identity via ptr_eq, clone shares
        let c3 = c.clone();
        assert!(Rc::ptr_eq(&c, &c3));
        assert!(!Rc::ptr_eq(&c, &c2));
    }

    #[test]
    fn predicates() {
        let c = cell_new();
        {
            let mut b = c.borrow_mut();
            b.ctype = OJUMP;
            b.csub = JNEXT;
            b.tval = Flags(STR | DONTFREE);
        }
        assert!(isjump(&c));
        assert!(isnext(&c));
        let c2 = cell_new();
        c2.borrow_mut().csub = JNEXTFILE;
        assert!(isnext(&c2));
        let c3 = cell_new();
        c3.borrow_mut().csub = JEXIT;
        assert!(isexit(&c3));
        assert!(!isnext(&c3));
        // freeable: STR without DONTFREE
        let f = cell_new();
        f.borrow_mut().tval = Flags(STR);
        assert!(freeable(&f));
        assert!(!freeable(&c)); // DONTFREE set
        assert!(!freeable(&c2)); // tval 0
        let n = Rc::new(NodeInner {
            ntype: NVALUE,
            nobj: 0,
            lineno: 1,
            args: vec![],
            next: RefCell::new(None),
        });
        assert!(isvalue(&n));
        assert!(!isexpr(&n));
        let n2 = Rc::new(NodeInner {
            ntype: NEXPR,
            nobj: 0,
            lineno: 1,
            args: vec![],
            next: RefCell::new(None),
        });
        assert!(isexpr(&n2));
    }

    #[test]
    fn slot_is_nil() {
        assert!(Slot::Nil.is_nil());
        assert!(!Slot::Int(0).is_nil());
    }

    #[test]
    fn semval_default() {
        assert!(matches!(SemVal::default(), SemVal::I(0)));
    }

    #[test]
    fn awexit_payloads() {
        let r = std::panic::catch_unwind(aw_fatal_panic);
        assert!(matches!(
            r.unwrap_err().downcast_ref::<Awexit>(),
            Some(Awexit::Fatal)
        ));
        let r = std::panic::catch_unwind(aw_exit_request);
        assert!(matches!(
            r.unwrap_err().downcast_ref::<Awexit>(),
            Some(Awexit::ExitCode)
        ));
    }

    #[test]
    fn cstr_helpers() {
        assert_eq!(cstr_len(b"abc"), 3);
        assert_eq!(cstr_len(b"ab\0c"), 2);
        assert_eq!(cstr_len(b""), 0);
        assert_eq!(cstr_cmp(b"abc", b"abc"), 0);
        assert_eq!(cstr_cmp(b"abc", b"abd"), -1);
        assert_eq!(cstr_cmp(b"abd", b"abc"), 1);
        assert_eq!(cstr_cmp(b"ab", b"abc"), -1);
        assert_eq!(cstr_cmp(b"ab\0x", b"ab"), 0);
        assert!(cstr_eq(b"ab\0x", b"ab"));
        assert_eq!(to_c_string_bytes(b"ab\0cd"), b"ab".to_vec());
        assert_eq!(to_c_string_bytes(b"abcd"), b"abcd".to_vec());
    }

    #[test]
    fn flags_has() {
        let f = Flags(STR | REC);
        assert!(f.has(STR));
        assert!(f.has(REC));
        assert!(!f.has(NUM));
        assert!(!Flags(0).has(STR));
    }

    /// expected strings below were produced by glibc (gcc 13.3, glibc 2.39)
    /// via the golden generator used while developing cmsg.
    #[test]
    fn msg_ints_strings() {
        let t = |fmt: &[u8], args: &[MsgArg]| format_msg(fmt, args);
        assert_eq!(
            t(b"x=%d y=%d", &[MsgArg::D(-42), MsgArg::D(7)]),
            b"x=-42 y=7"
        );
        assert_eq!(t(b"[%5d]", &[MsgArg::D(42)]), b"[   42]");
        assert_eq!(t(b"[%-5d]", &[MsgArg::D(42)]), b"[42   ]");
        assert_eq!(t(b"[%05d]", &[MsgArg::D(42)]), b"[00042]");
        assert_eq!(t(b"[%05d]", &[MsgArg::D(-42)]), b"[-0042]");
        assert_eq!(t(b"[%u]", &[MsgArg::U(4294967295)]), b"[4294967295]");
        assert_eq!(t(b"[%zu]", &[MsgArg::U(1234567890123)]), b"[1234567890123]");
        assert_eq!(t(b"[%ld]", &[MsgArg::D(-9876543210)]), b"[-9876543210]");
        assert_eq!(t(b"[%x]", &[MsgArg::O(48879)]), b"[beef]");
        assert_eq!(t(b"[%o]", &[MsgArg::O(511)]), b"[777]");
        assert_eq!(t(b"[%c]", &[MsgArg::C(b'A')]), b"[A]");
        assert_eq!(t(b"[%%]", &[]), b"[%]");
        assert_eq!(t(b"100%%", &[]), b"100%");
        assert_eq!(t(b"abc", &[]), b"abc");
        assert_eq!(t(b"a\0b", &[]), b"a");
        assert_eq!(t(b"%%s", &[]), b"%s");
        // %s: NUL truncation + precision + width
        assert_eq!(t(b"[%s]", &[MsgArg::S(b"hello".to_vec())]), b"[hello]");
        assert_eq!(t(b"[%s]", &[MsgArg::S(b"he\0llo".to_vec())]), b"[he]");
        assert_eq!(
            t(b"[%.10s]", &[MsgArg::S(b"hello world extra".to_vec())]),
            b"[hello worl]"
        );
        assert_eq!(t(b"[%.3s]", &[MsgArg::S(b"hello".to_vec())]), b"[hel]");
        assert_eq!(t(b"[%10s]", &[MsgArg::S(b"hi".to_vec())]), b"[        hi]");
        assert_eq!(t(b"[%-10s]", &[MsgArg::S(b"hi".to_vec())]), b"[hi        ]");
        assert_eq!(t(b"[%5.3s]", &[MsgArg::S(b"hello".to_vec())]), b"[  hel]");
        assert_eq!(t(b"[%.30s]", &[MsgArg::S(b"short".to_vec())]), b"[short]");
        assert_eq!(
            t(
                b"[%.20s...]",
                &[MsgArg::S(b"abcdefghijklmnopqrstuvwxyz".to_vec())]
            ),
            b"[abcdefghijklmnopqrst...]"
        );
        // %p
        assert_eq!(t(b"[%p]", &[MsgArg::P(0)]), b"[(nil)]");
        assert_eq!(t(b"[%p]", &[MsgArg::P(0xdeadbeef)]), b"[0xdeadbeef]");
        // catalog-style mixes
        assert_eq!(
            t(b"%s argument out of domain", &[MsgArg::S(b"sqrt".to_vec())]),
            b"sqrt argument out of domain"
        );
        assert_eq!(
            t(b"huge string/format (%d chars) in printf %.30s... ran format() out of memory", &[MsgArg::D(1234567), MsgArg::S(b"%.30s here".to_vec())]),
            b"huge string/format (1234567 chars) in printf %.30s here... ran format() out of memory"
        );
        assert_eq!(
            t(
                b"cannot grow files for %s and %zu files",
                &[MsgArg::S(b"x".to_vec()), MsgArg::U(32)]
            ),
            b"cannot grow files for x and 32 files"
        );
        assert_eq!(
            t(b"\t%d missing %c's", &[MsgArg::D(3), MsgArg::C(b'}')]),
            b"\t3 missing }'s"
        );
        assert_eq!(t(b"\textra %c\n", &[MsgArg::C(b')')]), b"\textra )\n");
    }

    /// Float expectations were captured from glibc printf (see the golden
    /// generator); they pin %f/%e/%g byte-exactness, rounding, exponent
    /// format, specials, and sign-of-zero.
    #[test]
    fn msg_floats_fixed() {
        let f = |v: f64| format_msg(b"%f", &[MsgArg::F(v)]);
        assert_eq!(f(0.0), b"0.000000");
        assert_eq!(f(-0.0), b"-0.000000");
        assert_eq!(f(1.0), b"1.000000");
        assert_eq!(f(-1.0), b"-1.000000");
        assert_eq!(f(0.5), b"0.500000");
        assert_eq!(f(-0.5), b"-0.500000");
        assert_eq!(f(2.5), b"2.500000");
        assert_eq!(f(3.5), b"3.500000");
        assert_eq!(f(0.125), b"0.125000");
        assert_eq!(f(0.1), b"0.100000");
        assert_eq!(f(2.675), b"2.675000");
        assert_eq!(f(1.0 / 3.0), b"0.333333");
        assert_eq!(f(2.0 / 3.0), b"0.666667");
        assert_eq!(f(std::f64::consts::PI), b"3.141593");
        assert_eq!(f(123456.789), b"123456.789000");
        assert_eq!(f(123456789.123456789), b"123456789.123457");
        assert_eq!(f(1e6), b"1000000.000000");
        assert_eq!(f(1e-5), b"0.000010");
        assert_eq!(f(5e-324), b"0.000000");
        assert_eq!(f(f64::NAN), b"nan");
        assert_eq!(f(-f64::NAN), b"-nan");
        assert_eq!(f(f64::INFINITY), b"inf");
        assert_eq!(f(f64::NEG_INFINITY), b"-inf");
        // precision
        assert_eq!(format_msg(b"%.0f", &[MsgArg::F(0.5)]), b"0");
        assert_eq!(format_msg(b"%.0f", &[MsgArg::F(1.5)]), b"2");
        assert_eq!(format_msg(b"%.0f", &[MsgArg::F(2.5)]), b"2");
        assert_eq!(format_msg(b"%.0f", &[MsgArg::F(3.5)]), b"4");
        assert_eq!(format_msg(b"%.2f", &[MsgArg::F(0.125)]), b"0.12");
        assert_eq!(format_msg(b"%.2f", &[MsgArg::F(0.135)]), b"0.14");
        assert_eq!(format_msg(b"%.2f", &[MsgArg::F(0.375)]), b"0.38");
        assert_eq!(format_msg(b"%.2f", &[MsgArg::F(2.675)]), b"2.67");
        assert_eq!(format_msg(b"%.2f", &[MsgArg::F(999999.49)]), b"999999.49");
        assert_eq!(format_msg(b"%.2f", &[MsgArg::F(999999.5)]), b"999999.50");
        assert_eq!(format_msg(b"%.2f", &[MsgArg::F(0.1)]), b"0.10");
        assert_eq!(format_msg(b"%.10f", &[MsgArg::F(0.0001)]), b"0.0001000000");
        assert_eq!(
            format_msg(b"%.20f", &[MsgArg::F(0.1)]),
            b"0.10000000000000000555"
        );
        // width / flags
        assert_eq!(format_msg(b"[%10.2f]", &[MsgArg::F(0.1)]), b"[      0.10]");
        assert_eq!(format_msg(b"[%-10.2f]", &[MsgArg::F(0.1)]), b"[0.10      ]");
        assert_eq!(format_msg(b"[%08.3f]", &[MsgArg::F(-0.5)]), b"[-000.500]");
        assert_eq!(format_msg(b"[%08.3f]", &[MsgArg::F(0.5)]), b"[0000.500]");
        assert_eq!(
            format_msg(b"[%020.10e]", &[MsgArg::F(1.0)]),
            b"[00001.0000000000e+00]"
        );
        assert_eq!(
            format_msg(b"[%020.10e]", &[MsgArg::F(-0.0)]),
            b"[-0000.0000000000e+00]"
        );
    }

    #[test]
    fn msg_floats_exp() {
        let e = |fmt: &[u8], v: f64| format_msg(fmt, &[MsgArg::F(v)]);
        assert_eq!(e(b"%e", 0.0), b"0.000000e+00");
        assert_eq!(e(b"%e", -0.0), b"-0.000000e+00");
        assert_eq!(e(b"%e", 1.0), b"1.000000e+00");
        assert_eq!(e(b"%e", -1.0), b"-1.000000e+00");
        assert_eq!(e(b"%e", 0.5), b"5.000000e-01");
        assert_eq!(e(b"%e", 2.675), b"2.675000e+00");
        assert_eq!(e(b"%e", 1.0 / 3.0), b"3.333333e-01");
        assert_eq!(e(b"%e", 123456.789), b"1.234568e+05");
        assert_eq!(e(b"%e", 999999.5), b"9.999995e+05");
        assert_eq!(e(b"%e", 1e6), b"1.000000e+06");
        assert_eq!(e(b"%e", 1e-5), b"1.000000e-05");
        assert_eq!(e(b"%e", 1e300), b"1.000000e+300");
        assert_eq!(e(b"%e", 5e-324), b"4.940656e-324");
        assert_eq!(e(b"%e", 1.7976931348623157e308), b"1.797693e+308");
        assert_eq!(e(b"%.0e", 0.5), b"5e-01");
        assert_eq!(e(b"%.0e", 1.5), b"2e+00");
        assert_eq!(e(b"%.0e", 2.5), b"2e+00");
        assert_eq!(e(b"%.1e", 0.125), b"1.2e-01");
        assert_eq!(e(b"%.2e", 999.95), b"1.00e+03");
        assert_eq!(e(b"%.5e", 9.999999e-5), b"1.00000e-04");
        assert_eq!(e(b"%e", f64::NAN), b"nan");
        assert_eq!(e(b"%e", -f64::NAN), b"-nan");
        assert_eq!(e(b"%e", f64::INFINITY), b"inf");
        assert_eq!(e(b"%e", f64::NEG_INFINITY), b"-inf");
        assert_eq!(
            format_msg(b"[%12.5e]", &[MsgArg::F(-0.5)]),
            b"[-5.00000e-01]"
        );
    }

    #[test]
    fn msg_floats_g() {
        let g = |fmt: &[u8], v: f64| format_msg(fmt, &[MsgArg::F(v)]);
        assert_eq!(g(b"%g", 0.0), b"0");
        assert_eq!(g(b"%g", -0.0), b"-0");
        assert_eq!(g(b"%g", 1.0), b"1");
        assert_eq!(g(b"%g", -1.0), b"-1");
        assert_eq!(g(b"%g", 0.5), b"0.5");
        assert_eq!(g(b"%g", -0.5), b"-0.5");
        assert_eq!(g(b"%g", 2.5), b"2.5");
        assert_eq!(g(b"%g", 3.5), b"3.5");
        assert_eq!(g(b"%g", 0.125), b"0.125");
        assert_eq!(g(b"%g", 0.1), b"0.1");
        assert_eq!(g(b"%g", 0.7), b"0.7");
        assert_eq!(g(b"%g", 2.675), b"2.675");
        assert_eq!(g(b"%g", 1.0 / 3.0), b"0.333333");
        assert_eq!(g(b"%g", 2.0 / 3.0), b"0.666667");
        assert_eq!(g(b"%g", std::f64::consts::PI), b"3.14159");
        assert_eq!(g(b"%g", 123456.789), b"123457");
        assert_eq!(g(b"%g", 123456789.123456789), b"1.23457e+08");
        assert_eq!(g(b"%g", 1e6), b"1e+06");
        assert_eq!(g(b"%g", 100000.0), b"100000");
        assert_eq!(g(b"%g", 123456.0), b"123456");
        assert_eq!(g(b"%g", 100000000000.0), b"1e+11");
        assert_eq!(g(b"%g", 0.0001), b"0.0001");
        assert_eq!(g(b"%g", -0.0001), b"-0.0001");
        assert_eq!(g(b"%g", 0.00001), b"1e-05");
        assert_eq!(g(b"%g", 1.5e-5), b"1.5e-05");
        assert_eq!(g(b"%g", 1e21), b"1e+21");
        assert_eq!(g(b"%g", 1e300), b"1e+300");
        assert_eq!(g(b"%g", 5e-324), b"4.94066e-324");
        assert_eq!(g(b"%g", 1e-300), b"1e-300");
        assert_eq!(g(b"%g", 999999.5), b"1e+06");
        assert_eq!(g(b"%g", 999999.49), b"999999");
        assert_eq!(g(b"%g", 999999.99), b"1e+06");
        assert_eq!(g(b"%g", 999999.9999), b"1e+06");
        assert_eq!(g(b"%g", 1234567.0), b"1.23457e+06");
        assert_eq!(g(b"%g", 123456.7), b"123457");
        assert_eq!(g(b"%g", 0.9999995), b"1");
        assert_eq!(g(b"%g", 42.0), b"42");
        assert_eq!(g(b"%g", 123.456), b"123.456");
        // exponent-region carry down / up (post-rounding style decision)
        assert_eq!(g(b"%g", 0.00009999999999999999), b"0.0001");
        assert_eq!(g(b"%g", 999999999.0), b"1e+09");
        assert_eq!(g(b"%g", 1000000.0), b"1e+06");
        // explicit precisions
        assert_eq!(g(b"%.0g", 0.0), b"0");
        assert_eq!(g(b"%.0g", 5.0), b"5");
        assert_eq!(g(b"%.0g", 9.5), b"1e+01");
        assert_eq!(g(b"%.1g", 99.0), b"1e+02");
        assert_eq!(g(b"%.1g", 9.5), b"1e+01");
        assert_eq!(g(b"%.1g", 0.95), b"0.9");
        assert_eq!(g(b"%.1g", 0.095), b"0.1");
        assert_eq!(g(b"%.2g", 9.5), b"9.5");
        assert_eq!(g(b"%.2g", 0.0095), b"0.0095");
        assert_eq!(g(b"%.2g", 0.00995), b"0.01");
        assert_eq!(g(b"%.2g", 0.0995), b"0.1");
        assert_eq!(g(b"%.2g", 0.995), b"0.99");
        assert_eq!(g(b"%.3g", 1234.0), b"1.23e+03");
        assert_eq!(g(b"%.3g", 123.4), b"123");
        assert_eq!(g(b"%.3g", 9.995), b"9.99");
        assert_eq!(g(b"%.5g", 0.000099995), b"9.9995e-05");
        assert_eq!(g(b"%.6g", 9.999999e-10), b"1e-09");
        assert_eq!(g(b"%.6g", 2.2250738585072014e-308), b"2.22507e-308");
        assert_eq!(g(b"%.10g", 123456789.123456789), b"123456789.1");
        assert_eq!(g(b"%.30g", 0.1), b"0.100000000000000005551115123126");
        assert_eq!(g(b"%.30g", 1.0 / 3.0), b"0.333333333333333314829616256247");
        // specials + width
        assert_eq!(g(b"%g", f64::NAN), b"nan");
        assert_eq!(g(b"%g", -f64::NAN), b"-nan");
        assert_eq!(g(b"%g", f64::INFINITY), b"inf");
        assert_eq!(g(b"%g", f64::NEG_INFINITY), b"-inf");
        assert_eq!(
            format_msg(b"[%15.10g]", &[MsgArg::F(0.0)]),
            b"[              0]"
        );
        assert_eq!(
            format_msg(b"[%15.10g]", &[MsgArg::F(-0.5)]),
            b"[           -0.5]"
        );
    }
}
