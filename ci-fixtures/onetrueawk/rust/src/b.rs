//! b.rs — the regular-expression engine of One True AWK (C file `b.c`,
//! 1595 lines), ported per the CHORUS plan §6.
//!
//! Module map (C function → Rust item, all names kept verbatim):
//!
//! | C (b.c:line) | Rust | notes |
//! |---|---|---|
//! | `makedfa` (186) / `mkdfa` (224) | `pub fn makedfa` / `pub fn mkdfa` | fa-cache (§6.4) / fresh build |
//! | `makeinit` (259) | `pub fn makeinit(f: &Dfa, anchor: bool) -> i32` | |
//! | `penter` (288) / `freetr` (315) | `pub fn penter(root: Idx, tr: &mut Retree)` / `pub fn freetr` | arena port (§6.2) |
//! | `hexstr` (342) / `quoted` (364) | `pub fn hexstr(pp: &mut usize, s: &[u8], max: usize) -> i32` / `quoted` | C cursor `const uschar **` → offset into `s` |
//! | `cclenter` (406) | `pub fn cclenter(arg: &[u8]) -> Vec<i32>` | rune-member class incl. trailing 0 |
//! | `overflo` (469) | `pub fn overflo(s: &[u8]) -> !` | FATAL only (unreachable in Rust: Vec never fails) |
//! | `cfoll` (474) / `first` (513) / `follow` (558) | `pub fn cfoll(f: &Dfa, v: Idx, tr: &Retree)` etc. | follow sets via the shared setvec |
//! | `member` (589) | `pub fn member(c: i32, s: &[i32]) -> bool` | scan stops at a 0 member |
//! | `get_gototab` (614) / `set_gototab` (641) | private fns | C statics hiding the sorted, binary-searched gototab rows |
//! | `entry_cmp` (631) / `resize_gototab` (599) / `clear_gototab` (690) | private fns | C statics: row compare / row growth / row clear |
//! | `match` (697) | `pub fn r#match(f: &Dfa, p0: &[u8]) -> i32` | `match` is a Rust keyword → `r#match` |
//! | `pmatch` (727) / `nematch` (783) | `pub fn pmatch` / `pub fn nematch` | longest / non-empty; set g::patbeg/patlen |
//! | `fnematch` (848) | `pub fn fnematch(f, inf, buf, pbufsize, quantum) -> bool` | Nov-20-2023 rewrite + Mar-10-2024 UAF fix: awk_mb_cur_max refills (see behavior notes) |
//! | `reparse` (975) / `regexp` (993) / `primary` (998) / `concat` (1057) / `alt` (1070) / `unary` (1079) | arena ports | the parse fns take `&mut Retree` (CONTRACT-NOTE below) |
//! | `xisblank` (1122) | `pub fn xisblank(c: u8) -> bool` | |
//! | `replace_repeat` (1159) / `repeat` (1224) | `fn replace_repeat` / `fn repeat` | C static fns → private |
//! | `relex` (1265) | `pub fn relex() -> i32` | |
//! | `cgoto` (1495) | `pub fn cgoto(f: &Dfa, s: i32, c: i32) -> i32` | |
//! | `freefa` (1574) | `pub fn freefa(_f: &Dfa)` | no-op: DfaInner is all owned Vecs |
//! | `intalloc` (122) / `resizesetvec` (131) / `resize_state` (144) | private fns | C statics |
//!
//! # Architecture notes (plan §6)
//!
//! * The C parses regexps into the tree-`Node` type and *mutates* `nobj`/
//!   `ntype`/`nnext` (parent links, leaf indices).  That is unrepresentable
//!   with `Rc` tree nodes (parent cycles), so parse trees live in a
//!   b-local arena [`Retree`] of plain [`RNode`]s addressed by [`Idx`]
//!   (plan §6.2); `penter`/`freetr`/`cfoll`/`first`/`follow` translate
//!   linearly over arena indices and the arena drops when `mkdfa` returns.
//!   Leaf values ride in [`RRight`]: `Ch(v)` for CHAR leaves (incl. HAT),
//!   `Runes(v)` for CCL/NCCL member rune arrays, `Node` for CAT/OR right
//!   children, `None` otherwise.  C's `$` leaf has a NIL right (`op2(CHAR,
//!   NIL, NIL)`, b.c:941) whose cfoll value is `Rval::I(0)` — the CHAR-0
//!   leaf that only the end-of-string NUL matches.
//! * `setvec`/`tmpset`/`maxsetvec`/`setcnt`/`poscnt` and the whole lexer
//!   cursor state (`rtok`, `rlxval`, `rlxstr`, `prestr`, `lastre`,
//!   `lastatom`, `starttok`, `basestr`, `firstbasestr`, `parens`,
//!   `relex_buf`/`relex_bufsz`) plus the fa cache (`fatab`, `now`) are
//!   module-private thread-locals with accessor functions named after the
//!   C variables (plan §6.3).  `patbeg` and `patlen` are **offsets** into
//!   the string argument of the last pmatch/nematch/fnematch call and live
//!   in `crate::g` (plan §6.3/§4).
//! * `basestr` is an owned byte string; `prestr`/`starttok` are byte
//!   offsets into it and `lastatom` is `Option<usize>` (`None` mirrors C's
//!   NULL `lastatom` = no atom token parsed yet, `Some(offset)` a real
//!   atom pointer), which stay valid across the `{n,m}` rewrites because
//!   `replace_repeat` preserves the prefix before the repetition (C
//!   pointer-difference arithmetic b.c:1074-1075 is offset arithmetic).
//! * C regex sources never contain NUL bytes; every `*p` read of the C
//!   lexer becomes a bounded read (`s.get(i)` → 0 past the end) so the
//!   implicit NUL terminator needs no byte in the Vec.
//! * The utf-8/utf-32 migration (awk.h:230 `NCHARS (1256+3)`, b.c:84-112):
//!   each DFA state owns one gototab row ([`GttRow`], C `gtt`) whose live
//!   [`Gtt`] entries stay sorted by code point and are binary-searched
//!   by [`get_gototab`]/[`set_gototab`]; rows start at NCHARS entries and
//!   grow by doubling ([`resize_gototab`]) instead of the fixed NCHARS
//!   columns of the 8-bit-byte era.  character classes hold rune (`i32`)
//!   arrays from [`cclenter`]; the matchers and relex decode utf-8 via
//!   `crate::run::u8_rune`, so multi-byte regexp characters are matched
//!   as their utf-32 values.
//!
//! CONTRACT-NOTE (signature deltas vs plan §14.1, all b-internal):
//! * `reparse/regexp/primary/concat/alt/unary` take an explicit arena
//!   (`&mut Retree`) — the C call chain (`mkdfa → reparse → …`) threads
//!   `Node *` values, which are arena indices here; a parameterless
//!   `reparse(p)` could not reach the arena.  Names are unchanged.
//! * `cfoll/first/follow` take `(…, v: Idx, tr: &Retree)` for the same
//!   reason.
//! * `fnematch` takes `&mut usize pbufsize` in addition to `buf` so the
//!   §5 `Vec`-length/`*psiz` capacity invariant survives growth inside
//!   fnematch (lib.rs calls adjbuf on the same pair afterwards).
//!
//! CONTRACT-NOTE (behavior deltas, all with C-line evidence):
//! * `fnematch` (the Nov-20-2023 rewrite, commit 345f907; FIXES:
//!   "rewrite of fnematch to fix a number of issues, including extraneous
//!   output, out-of-bounds access, number of bytes to push back after a
//!   failed match etc. thanks to Miguel Pineiro Jr.") reads raw bytes from
//!   the stream into the record window in `awk_mb_cur_max` refills (the
//!   constant `MAX_UTF_BYTES` 4 of the rewrite was replaced by
//!   `awk_mb_cur_max` with the Mar-10-2024 fix, commit 77c8ffa7) and
//!   decodes one utf-8 rune per step with `u8_rune` over the window; the
//!   getrune/Runedata helper pair of rewrite c78a04e is deleted.  The C
//!   cursor invariant (b.c:857-863) is `buf <= i <= j <= k <= buf+bufsize`
//!   — i: origin of the active substring, j: current character, k:
//!   destination of the next getc; the mirror keeps i/j/k as Vec byte
//!   offsets, which stay valid across `adjbuf` relocations.
//! * Refill (b.c:872-899): while `k - j < awk_mb_cur_max`, grow first
//!   when `k + awk_mb_cur_max > bufsize` (b.c:873-889), then `getc` up to
//!   `awk_mb_cur_max` bytes storing `c == EOF ? 0 : c` (b.c:890).  EOF
//!   stores a NUL byte and stops the refill after the `ferror` FATAL
//!   check (b.c:892-896, "fnematch: getc error"); every later refill
//!   writes exactly one NUL (getc keeps returning EOF), so the scan
//!   consumes the NULs one per outer iteration.  Refill depth only
//!   controls each getc burst's length — the written window bytes are
//!   always the same sequential stream prefix (plus trailing EOF NULs),
//!   so the 4 → awk_mb_cur_max change (1 under LC_ALL=C, 6 under glibc
//!   C.utf8) alters no observable layout.  Decode (b.c:900):
//!   `j += u8_rune(&buf[j..])` — the C decode is strlen-bounded (its
//!   first NUL); the mirror decode is slice-bounded
//!   (`buf.len() == *pbufsize`, §5), and the two stop identically
//!   because everything past the written region is zeroed — readrec
//!   memsets the whole window before the call (lib.c:239) and Vec growth
//!   zero-fills — and a zero byte fails every u8_rune continuation-byte
//!   check exactly where C's strlen bound stops, so decode results are
//!   identical and no read ever leaves the Vec.
//! * Match recording (b.c:907-912): on EVERY visit to a final state the
//!   globals are re-recorded `patbeg = i; patlen = j - i;` with the
//!   `don't count $` decrement when the fed rune `c == 0` (EOF NUL or a
//!   real NUL data byte) — the LAST visit wins.  `patbeg` is therefore
//!   set only on a final-state visit; on the found=false path (patlen
//!   still 0: no final state was ever visited) it is left untouched,
//!   stale/NULL exactly like C's unvisited pointer.  `patlen` can never
//!   go below 0 here (j >= i+1 after every decode; the c==0 decrement
//!   fires at most once per recording), so C's int-vs-mirror i32
//!   arithmetic agrees.
//! * Loop control (b.c:914-925): `if (c && s != 1) continue` while the
//!   origin i is still viable; `if (patlen) break` on the best match
//!   found; otherwise the origin failed: `i += u8_rune(&buf[i..])`
//!   (b.c:920, bounded like the j-decode) and `if (c == 0) break` when no
//!   origin remains (b.c:921-922); `j = i; s = 2` restarts the automaton
//!   (b.c:923-924).
//! * Push-back (b.c:939-942): when patlen is nonzero, bytes k-1 down to
//!   patbeg+patlen are popped one at a time; every NONZERO byte is pushed
//!   back on the stream in LIFO order and zero bytes are dropped — real
//!   NUL data bytes and EOF NULs in the over-read region are LOST, not
//!   pushed back (verified: `printf 'ab\0cd' | awk -v RS=ab ...` yields
//!   records "" and "cd").  The buffer is NUL-terminated at
//!   patbeg+patlen (b.c:943).  A popped 0xFF reads back as -1 through C's
//!   signed char and makes glibc's `ungetc` fail → `FATAL("unable to
//!   ungetc '%c'")` (b.c:940); the mirror reproduces that FATAL
//!   byte-for-byte.  `AwkFile::ungetc` itself can only fail for a value
//!   outside 0..=255 (awfile.rs:278-285), so 0xFF is the only pushed byte
//!   needing the explicit C-parity check.
//! * The Mar-10-2024 use-after-free fix (commit 77c8ffa7, "fix for
//!   fnematch use-after-free bug resulting from adjbuf invalidating the
//!   pointers to buf", Miguel Pineiro Jr.'s code; repro:
//!   `printf "%8192s\n" | tr " " "=" | ./a.out
//!   'BEGIN{RS="th[^h]+"}{}'`): the C rewrite era's `adjbuf` call passed
//!   `pbptr == NULL` (b.c:871-873), so when realloc MOVED the buffer the
//!   C cursors i/j/k (and a recorded patbeg) kept pointing into the freed
//!   block and the next refill write corrupted the heap — the old C
//!   binary aborted with a glibc "malloc(): ..." error for any regex-RS
//!   record >= ~8188 bytes (verified empirically at the pre-fix commit:
//!   RS="\n\n" over 8188+ bytes).  Head C re-anchors: it records
//!   `obuf = buf`, and after a moving adjbuf rewrites i/j/k (`*pbuf = buf`
//!   too) and patbeg when patlen is set (b.c:874-888); `*pbufsize` is
//!   updated right after every adjbuf, and the old unconditional
//!   post-loop `*pbuf/*pbufsize` write-back is gone (b.c:926-929
//!   deletion).  The mirror's usize offsets stay valid across Vec::resize
//!   unconditionally, so its semantics are now identical to head C on
//!   BOTH the in-place and the moving relocation paths (mirror offsets
//!   are what C's fix reconstructs with pointer arithmetic).
//! * All `adjbuf`-failure FATAL texts after the calls are unreachable:
//!   C `adjbuf` itself FATALs `"out of memory in <whatrtn>"` first
//!   (run.c:115-119) and never returns 0 when `whatrtn` is non-NULL; the
//!   `if !adjbuf(...) FATAL(...)` shapes are kept for structural parity.
//! * `intalloc`/`resizesetvec`/`resize_state` cannot fail in Rust (Vec
//!   allocation aborts on OOM), so their C `overflo` paths (b.c:123, 137,
//!   179) are unreachable; the functions keep their C names and call
//!   shapes.  The static class buffer of C `cclenter` (b.c:409-410) is a
//!   fresh Vec per call here (no bglobal scratch; its FATAL growth texts
//!   b.c:413/438/451 are unreachable either way).
//! * `freefa` frees nothing: `DfaInner` owns all arrays; dropping the Rc
//!   does C's work.  Cache eviction therefore keeps evicted DFAs alive
//!   while parse-tree `Slot::Dfa`s still reference them — strictly safer
//!   than C's use-after-free (plan §6.3), no observable behavior change.
//! * The `firstbasestr != basestr` buffer-free dance (b.c:1118-1121,
//!   248-251) is moot: `basestr` is our own Vec, freed by drop;
//!   `firstbasestr` is kept (and written) for name parity but has no
//!   reader.

use crate::awfile::AwkFile;
use crate::dprintf;
use crate::g::{CompileTime, compile_time, patbeg, patlen};
use crate::run::u8_rune;
use crate::tables::{ALL, CAT, CCL, CHAR, DOT, EMPTYRE, FINAL, NCCL, OR, PLUS, QUEST, STAR, ZERO};
use crate::types::cenv;
use crate::types::cmsg::MsgArg;
use crate::types::{
    BStr, Dfa, DfaInner, Gtt, GttRow, HAT, MAXLIN, NCHARS, NFA, Rrow, Rval, cstr_eq,
    to_c_string_bytes,
};
use std::cell::RefCell;
use std::rc::Rc;

// ---------------------------------------------------------------------------
// b.c:37 #define MAXLIN 22 — module state (§6.3)
// ---------------------------------------------------------------------------

/// b-local global idiom: like `crate::awk_global!` but generates a private
/// accessor fn (the C file-scope state of b.c stays module-private).
macro_rules! bglobal {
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

// C `int *setvec, *tmpset; int maxsetvec = 0;` (b.c:58-60) — the shared
// position-set scratch arrays of cfoll/first/follow/cgoto.  Always grown by
// `resizesetvec`; allocated one element larger than maxsetvec so the C
// corner case `setcnt == maxsetvec` (b.c:1278-1283 writes tmpset[maxsetvec])
// stays in bounds instead of C's one-past-end heap write.
bglobal!(SETVEC_TLS, setvec: Vec<i32> = Vec::new());
bglobal!(TMPSET_TLS, tmpset: Vec<i32> = Vec::new());
bglobal!(MAXSETVEC_TLS, maxsetvec: usize = 0);

// C `static int setcnt; static int poscnt;` (b.c:73-74).
bglobal!(SETCNT_TLS, setcnt: i32 = 0);
bglobal!(POSCNT_TLS, poscnt: i32 = 0);

// C `int rtok; int rlxval; static const uschar *rlxstr;` (b.c:62-64) —
// lexer token/value state shared between relex() and the parser.
bglobal!(RTOK_TLS, rtok: i32 = 0);
bglobal!(RLXVAL_TLS, rlxval: i32 = 0);
bglobal!(RLXSTR_TLS, rlxstr: BStr = Vec::new());

// C `static const uschar *prestr, *lastre, *lastatom, *starttok, *basestr,
//    *firstbasestr;` (b.c:65-71).  Modeled as a byte-string (`basestr`,
//    `lastre` = original regex source for messages) plus byte offsets
//    (`prestr` = current scan position, `starttok` = start of the token
//    being lexed, `lastatom` = start of the previous atom).  `basestr` is
//    replaced by `replace_repeat`; offsets are relative to the current
//    buffer, which `replace_repeat` preserves up to the rewrite point.
//    `lastatom` is `Option<usize>`: `None` mirrors C's NULL (initial
//    value; no atom token has been parsed yet) and `Some(offset)` mirrors
//    a real atom pointer — the distinction matters for the `repeat`
//    NULL-guard (b.c:1215-1216), since offset 0 is a valid atom start
//    (e.g. the 'a' of "a{2}").
bglobal!(PRESTR_TLS, prestr: usize = 0);
bglobal!(LASTRE_TLS, lastre: BStr = Vec::new());
bglobal!(LASTATOM_TLS, lastatom: Option<usize> = None);
bglobal!(STARTTOK_TLS, starttok: usize = 0);
bglobal!(BASESTR_TLS, basestr: BStr = Vec::new());
// C `static const uschar *firstbasestr;` — the ORIGINAL regex source (never
// replaced).  Only used in C for the pointer-compare/free dance (b.c:970,
// 212) that Rust ownership makes moot; kept for state parity.
bglobal!(FIRSTBASESTR_TLS, firstbasestr: BStr = Vec::new());

// C `static uschar *buf = NULL; static int bufsz = 100;` inside relex()
// (b.c:1176-1177): the per-function persistent class-text buffer (Vec
// length mirrors the C `bufsz` capacity; adjbuf keeps them in sync).
bglobal!(RELEX_BUF_TLS, relex_buf: Vec<u8> = Vec::new());
bglobal!(RELEX_BUFSZ_TLS, relex_bufsz: usize = 100);

// (C `cclenter`'s own `static int *buf / bufsz` pair, b.c:409-410, is NOT
// mirrored: cclenter builds a fresh Vec per call — behavior-identical, see
// the cclenter doc.)

// C `static int parens = 0;` inside relex() (b.c:1034) — '(' depth used to
// decide whether ')' is a group close or (per POSIX) a literal.
bglobal!(PARENS_TLS, parens: i32 = 0);

// C `fa *fatab[NFA]; int nfatab = 0;` (b.c:80-81) and makedfa's
// `static int now = 1` (b.c:150) — the runtime fa cache (§6.4).  Entries
// hold strong Rc clones; eviction replaces an entry (dropping the cache's
// reference), which is C's freefa + slot reuse.
bglobal!(FATAB_TLS, fatab: Vec<Dfa> = Vec::new());
bglobal!(NOW_TLS, now: i32 = 1);

// ---------------------------------------------------------------------------
// §6.2 arena for the transient regexp parse trees
// ---------------------------------------------------------------------------

/// Arena index of a parse-tree node; `NIL` = C `(Node *) 0`.
pub type Idx = i32;

// ASCII single-character tokens returned by relex (C returns the byte
// value, b.c:1040-1058) — module consts so the parser's `match rtok`
// arms can name them.
const TOK_CARET: i32 = b'^' as i32;
const TOK_DOLLAR: i32 = b'$' as i32;
const TOK_LPAREN: i32 = b'(' as i32;
const TOK_RPAREN: i32 = b')' as i32;

/// C `NIL` (awk.h:164) — null child link.
const NIL: Idx = -1;

/// Right-hand side of a regexp tree node (C `narg[1]`).
#[derive(Clone, Debug)]
enum RRight {
    /// C: NIL / NULL right child (unary ops, `$`, DOT, ALL, FINAL, EMPTYRE)
    None,
    /// C: real child node (binary CAT/OR right operand)
    Node(Idx),
    /// C: `itonp()`-stuffed int in a CHAR leaf (`rlxval` or HAT for `^`)
    Ch(i32),
    /// C: `(Node *)cclenter(...)` — CCL/NCCL member rune array incl. its
    /// trailing 0 terminator (as an `int *` class, an empty class is just
    /// `[0]`, and the `()`/EMPTYRE padding built with `cclenter("")` in C
    /// uses `Runes(vec![0])` here)
    Runes(Vec<i32>),
}

/// One regexp parse-tree node (C struct Node overloaded by b.c: b.c:39-47 —
/// `nobj` = node kind / token code, `ntype` = leaf index assigned by penter,
/// `nnext` = parent, `narg[0..1]` = left/right).
#[derive(Clone, Debug)]
struct RNode {
    /// node kind: one of the token codes CHAR/DOT/CCL/NCCL/ALL/FINAL/
    /// EMPTYRE (leaves) or STAR/PLUS/QUEST/CAT/OR/ZERO (internal)
    kind: i32,
    /// leaf index assigned by `penter` (only meaningful for leaves)
    info: i32,
    /// parent arena index (set by `penter`; NIL for the root)
    parent: Idx,
    /// left child / (for unary) the operand
    left: Idx,
    /// right child / leaf value
    right: RRight,
}

/// The arena: `mkdfa`-local storage of the regexp parse tree (plan §6.2).
pub struct Retree {
    nodes: Vec<RNode>,
}

impl Retree {
    /// Fresh empty arena (C trees were heap Nodes freed by freetr; the
    /// arena drops wholesale when mkdfa returns).
    pub fn new() -> Retree {
        Retree { nodes: Vec::new() }
    }

    /// C `op2(kind, left, right)` over arena nodes — allocate a node and
    /// return its index.  Callers map C's `NIL`/`itonp()`/node-pointer
    /// `right` arguments onto [`RRight`].
    fn node(&mut self, kind: i32, left: Idx, right: RRight) -> Idx {
        self.nodes.push(RNode {
            kind,
            info: 0,
            parent: NIL,
            left,
            right,
        });
        (self.nodes.len() - 1) as Idx
    }

    fn get(&self, i: Idx) -> &RNode {
        &self.nodes[i as usize]
    }

    fn get_mut(&mut self, i: Idx) -> &mut RNode {
        &mut self.nodes[i as usize]
    }
}

impl Default for Retree {
    fn default() -> Self {
        Retree::new()
    }
}

/// Drop the parse tree (C `freetr`, b.c:276-298).  The C walked the tree
/// freeing every node; the arena does the same by clearing (and mkdfa then
/// drops it on return).
pub fn freetr(_root: Idx, tr: &mut Retree) {
    tr.nodes.clear();
}

// ---------------------------------------------------------------------------
// Allocation helpers (b.c:83-144) — C statics, ported as private fns
// ---------------------------------------------------------------------------

/// C `intalloc(n, f)` (b.c:83-90): zeroed int array of n elements; the C
/// calloc-NULL → overflo(f) branch is unreachable in Rust (Vec allocation
/// aborts on OOM), so this is a plain zeroed Vec named for its C callers.
fn intalloc(n: usize, _f: &str) -> Vec<i32> {
    vec![0i32; n]
}

/// C `resizesetvec(f)` (b.c:92-103): quadruple `maxsetvec` (starting at
/// MAXLIN) and reallocate both scratch arrays, keeping contents.  Vec
/// keeps old contents and zero-fills the extension (C's realloc leaves the
/// new tail uninitialized; it is only ever written before read).
fn resizesetvec() {
    let m = if *maxsetvec() == 0 {
        MAXLIN
    } else {
        *maxsetvec() * 4
    };
    *maxsetvec() = m;
    // +1: C indexes tmpset up to setcnt == maxsetvec in the corner case
    // (b.c:1278-1283) which would be one past the C array end; the extra
    // slot keeps the port defined where C has a heap overrun.
    setvec().resize(m + 1, 0);
    tmpset().resize(m + 1, 0);
}

/// C `resize_state(f, state)` (b.c:143-184): grow the fa's gototab/out/
/// posns row arrays so row `state` exists.  New gototab rows are fresh
/// [`GttRow`]s mirroring C b.c:171-179 — per new index i:
/// `entries = calloc(NCHARS, sizeof(gtte))` (all-zero [`Gtt`]s),
/// `allocated = NCHARS`, `inuse = 0`, `out[i] = 0`, `posns[i] = NULL`
/// (empty Vec).  Existing rows are untouched (the DFA transition cache
/// lives in gototab).  C's pre-head `f->gototab_len = NCHARS` is gone at
/// the head: every row tracks its own allocated/inuse and grows via
/// `resize_gototab` (b.c:599-612).
fn resize_state(f: &mut DfaInner, state: i32) {
    let st = state + 1; // C: `if (++state < f->state_count) return;`
    if (st as usize) < f.state_count {
        return;
    }
    let new_count = (st + 10) as usize; // C: `new_count = state + 10;`
    f.gototab.resize_with(
        new_count,
        || GttRow {
            allocated: NCHARS,
            inuse: 0,
            entries: vec![Gtt::default(); NCHARS],
        },
    );
    f.out.resize(new_count, 0);
    f.posns.resize_with(new_count, Vec::new);
    f.state_count = new_count;
}

// ---------------------------------------------------------------------------
// fa cache + construction (b.c:146-247)
// ---------------------------------------------------------------------------

/// C `makedfa(s, anchor)` (b.c:146-182).  At compile time (not RUNNING) a
/// constant is guaranteed fresh — no cache.  At run time the cache is
/// consulted on anchor+restr equality (bumping the LRU stamp); misses
/// build a fresh fa; a full cache (NFA entries) evicts the least-used
/// entry.  Returns the fa as an `Rc` clone (C pointer identity = same Rc).
pub fn makedfa(s: &[u8], anchor: bool) -> Dfa {
    if *compile_time() != CompileTime::Running {
        // C b.c:156-157: compile-time constant for sure
        return mkdfa(s, anchor);
    }
    // C b.c:158-163: already there?
    let hit = {
        let cache = fatab();
        let mut found = None;
        for (i, f) in cache.iter().enumerate() {
            let fi = f.borrow();
            if fi.anchor == anchor && cstr_eq(&fi.restr, s) {
                found = Some(i);
                break;
            }
        }
        found
    };
    if let Some(i) = hit {
        let stamp = bump_now(); // C: fatab[i]->use = now++;
        fatab()[i].borrow_mut().use_ = stamp;
        return fatab()[i].clone();
    }
    let pfa = mkdfa(s, anchor);
    if fatab().len() < NFA {
        // C b.c:165-169: room for another
        let stamp = bump_now();
        pfa.borrow_mut().use_ = stamp;
        fatab().push(pfa.clone());
        return pfa;
    }
    // C b.c:171-181: replace least-recently used
    let nuse = {
        let cache = fatab();
        let mut least = cache[0].borrow().use_;
        let mut nuse = 0;
        for i in 1..cache.len() {
            if cache[i].borrow().use_ < least {
                least = cache[i].borrow().use_;
                nuse = i;
            }
        }
        nuse
    };
    freefa(&fatab()[nuse]); // C: freefa(fatab[nuse]); — drop the entry ref
    fatab()[nuse] = pfa.clone();
    let stamp = bump_now();
    pfa.borrow_mut().use_ = stamp;
    pfa
}

/// C makedfa's `now++` (static int now = 1, b.c:150): returns the current
/// stamp and advances the counter.
fn bump_now() -> i32 {
    let v = *now();
    *now() = v + 1;
    v
}

/// C `mkdfa(s, anchor)` (b.c:184-217): the real work of making a DFA.
///
/// Pipeline: set the lexer source, parse the regexp into the arena
/// (`reparse`), wrap it as `CAT( CAT( STAR(ALL), tree ), FINAL )`, number
/// the leaves (`penter` → `poscnt`), build the `re[]` leaf table and
/// follow sets (`cfoll`), allocate the initial states, and compute the
/// start state (`makeinit`).
pub fn mkdfa(s: &[u8], anchor: bool) -> Dfa {
    // C b.c:190-191: firstbasestr = basestr = s
    *firstbasestr() = s.to_vec();
    *basestr() = s.to_vec();

    let mut tr = Retree::new();
    let p = reparse(s, &mut tr); // C b.c:192

    // C b.c:193-196: put ALL STAR in front of reg. exp., FINAL after it.
    let all = tr.node(ALL, NIL, RRight::None);
    let star = tr.node(STAR, all, RRight::None);
    let p1a = tr.node(CAT, star, RRight::Node(p));
    let fin = tr.node(FINAL, NIL, RRight::None);
    let p1 = tr.node(CAT, p1a, RRight::Node(fin));

    // C b.c:198-199: poscnt = 0; penter(p1) — enter parent pointers and
    // leaf indices.
    *poscnt() = 0;
    penter(p1, &mut tr);

    // C b.c:200-202: calloc fa with poscnt rrows; accept = poscnt - 1.
    let fa = Rc::new(RefCell::new(DfaInner {
        gototab: Vec::new(),
        out: Vec::new(),
        restr: Vec::new(),
        posns: Vec::new(),
        state_count: 0,
        anchor: false,
        use_: 0,
        initstat: 0,
        curstat: 0,
        accept: 0,
        re: Vec::new(),
    }));
    {
        let mut fi = fa.borrow_mut();
        let np = *poscnt() as usize;
        fi.accept = np as i32 - 1;
        fi.re = vec![
            Rrow {
                ltype: 0,
                lval: Rval::I(0),
                lfollow: Vec::new(),
            };
            np
        ];
    }

    cfoll(&fa, p1, &tr); // C b.c:203 — set up follow sets
    freetr(p1, &mut tr); // C b.c:204

    resize_state(&mut fa.borrow_mut(), 1); // C b.c:205
    {
        let mut fi = fa.borrow_mut();
        // C b.c:206-208: posns[0] = lfollow[0] count-sized (anchor fill in
        // makeinit), posns[1] = empty state (count 0) — the "no
        // transition" state every cgoto can return.
        let k = fi.re[0].lfollow[0] as usize;
        fi.posns[0] = intalloc(k, "mkdfa");
        fi.posns[1] = intalloc(1, "mkdfa");
        fi.posns[1][0] = 0;
    }

    let initstat = makeinit(&fa, anchor); // C b.c:209
    {
        let mut fi = fa.borrow_mut();
        fi.initstat = initstat;
        fi.anchor = anchor; // C b.c:210
        fi.restr = to_c_string_bytes(s); // C b.c:211: tostring(s)
    }
    fa
}

/// C `makeinit(f, anchor)` (b.c:259-286): build state 2 (the initial
/// position set = follow set of the ALL leaf) and the anchored/unanchored
/// start state via the HAT transition.  For `anchor == true` the ALL leaf
/// (position 0) is dropped from states 2 and initstat so the automaton can
/// only start a match at its current retry position (pmatch/nematch/
/// fnematch scan by retrying from state 2); `match()` gets the unanchored
/// automaton whose ALL position stays active.
pub fn makeinit(f: &Dfa, anchor: bool) -> i32 {
    let k;
    {
        let mut fi = f.borrow_mut();
        fi.curstat = 2; // C b.c:259
        fi.out[2] = 0;
        k = fi.re[0].lfollow[0]; // C b.c:261: count
        // C b.c:262-266: posns[2] = intalloc(k+1); copy lfollow[0] into it
        fi.posns[2] = fi.re[0].lfollow.clone();
        if fi.posns[2][1] == fi.accept {
            // C b.c:267-268: accept in the start set → empty match ok
            fi.out[2] = 1;
        }
        // C b.c:273: clear_gototab(f, 2) — zero every allocated entry of
        // row 2 and reset inuse to 0 (replaces the pre-head loop that
        // wrote set_gototab(f, 2, 0, 0) NCHARS times).
        clear_gototab(&mut fi, 2);
    }
    let curstat = cgoto(f, 2, HAT); // C b.c:274
    if anchor {
        let mut fi = f.borrow_mut();
        // C b.c:276: leave out position 0 (ALL) — the anchored automaton
        // must not re-enter the "match anywhere" position.
        fi.posns[2][0] = k - 1;
        // C b.c:277-279: posns[0] = same truncated list (legacy state 0)
        let truncated = fi.posns[2][..k as usize].to_vec();
        fi.posns[0] = truncated;
        // C b.c:281
        fi.out[0] = fi.out[2];
        // C b.c:282-283: drop ALL from the ^-transition state as well
        if curstat != 2 {
            fi.posns[curstat as usize][0] -= 1;
        }
    }
    curstat
}

// ---------------------------------------------------------------------------
// penter/cfoll/first/follow — leaf numbering and follow sets (b.c:249-525)
// ---------------------------------------------------------------------------

/// Leaf node kinds (C `LEAF`/`ELEAF`, b.c:45-46).
const LEAF_KINDS: [i32; 7] = [CCL, NCCL, CHAR, DOT, FINAL, ALL, EMPTYRE];

/// C `penter(p)` (b.c:249-274): assign leaf indices (`info` = `poscnt++`)
/// and parent links.  Recursion mirrors the C switch exactly: ZERO nodes
/// are NOT descended into (their whole subtree is inert — `x{0}` rewrites
/// to `()` and the wrapped atom must contribute nothing).
pub fn penter(root: Idx, tr: &mut Retree) {
    let kind = tr.get(root).kind;
    if LEAF_KINDS.contains(&kind) {
        // C b.c:254-255: info(p) = poscnt++
        let idx = *poscnt();
        tr.get_mut(root).info = idx;
        *poscnt() = idx + 1;
        return;
    }
    match kind {
        STAR | PLUS | QUEST => {
            // C UNARY (b.c:257-260)
            let l = tr.get(root).left;
            penter(l, tr);
            tr.get_mut(l).parent = root;
        }
        CAT | OR => {
            // C b.c:262-267
            let l = tr.get(root).left;
            let r = match tr.get(root).right {
                RRight::Node(x) => x,
                _ => NIL, // cannot happen: binary node without right child
            };
            penter(l, tr);
            penter(r, tr);
            tr.get_mut(l).parent = root;
            tr.get_mut(r).parent = root;
        }
        ZERO => {} // C b.c:268-269
        _ => {
            crate::lib::FATAL(
                b"can't happen: unknown type %d in penter",
                &[MsgArg::D(kind as i64)],
            );
        }
    }
}

/// C `cfoll(f, v)` (b.c:412-449): compute the follow set of every leaf of
/// `v` into `f.re[leaf].lfollow` ([0] = count, then the positions in
/// descending order, exactly like C's `*p = setcnt; *++p = i` loop).
pub fn cfoll(f: &Dfa, v: Idx, tr: &Retree) {
    let kind = tr.get(v).kind;
    if LEAF_KINDS.contains(&kind) {
        let info = tr.get(v).info as usize;
        // C b.c:479-480: re[info].ltype = type(v); lval = right(v)
        let lval = match &tr.get(v).right {
            RRight::Ch(x) => Rval::I(*x),
            RRight::Runes(v) => Rval::R(v.clone()),
            // C right(v) == NIL: ptoi(NIL) == 0 — DOT/ALL/FINAL/EMPTYRE
            // leaves and the `$` CHAR leaf store 0.
            RRight::None | RRight::Node(_) => Rval::I(0),
        };
        {
            let mut fi = f.borrow_mut();
            let r = &mut fi.re[info];
            r.ltype = kind;
            r.lval = lval;
        }
        // C b.c:422-424: accept must index setvec
        let accept = f.borrow().accept;
        while (accept as usize) >= *maxsetvec() {
            resizesetvec();
        }
        // C b.c:425-427: zero setvec[0..=accept]; setcnt = 0
        {
            let mut sv = setvec();
            for i in 0..=(accept as usize) {
                sv[i] = 0;
            }
        }
        *setcnt() = 0;
        follow(v, tr); // C b.c:428
        // C b.c:429-434: p = intalloc(setcnt+1); *p = setcnt; then push the
        // set bits from accept down to 0.
        let sc = *setcnt();
        let mut list: Vec<i32> = Vec::with_capacity(sc as usize + 1);
        list.push(sc);
        {
            let sv = setvec();
            for i in (0..=(accept as usize)).rev() {
                if sv[i] == 1 {
                    list.push(i as i32);
                }
            }
        }
        let mut fi = f.borrow_mut();
        fi.re[info].lfollow = list;
        return;
    }
    match kind {
        STAR | PLUS | QUEST => {
            // C UNARY b.c:436-438
            cfoll(f, tr.get(v).left, tr);
        }
        CAT | OR => {
            // C b.c:439-443
            cfoll(f, tr.get(v).left, tr);
            if let RRight::Node(r) = tr.get(v).right {
                cfoll(f, r, tr);
            }
        }
        ZERO => {} // C b.c:444-445
        _ => {
            crate::lib::FATAL(
                b"can't happen: unknown type %d in cfoll",
                &[MsgArg::D(kind as i64)],
            );
        }
    }
}

/// C `first(p)` (b.c:513-556): collect the initially active leaves of `p`
/// into setvec; returns 0 if `p` matches the empty string.
pub fn first(v: Idx, tr: &Retree) -> i32 {
    let kind = tr.get(v).kind;
    if LEAF_KINDS.contains(&kind) {
        let lp = tr.get(v).info as usize; // C b.c:521
        // C b.c:522-524: high-water marks (guessing here!)
        loop {
            let (sc, m) = (*setcnt(), *maxsetvec());
            if (sc as usize) < m && lp < m {
                break;
            }
            resizesetvec();
        }
        if kind == EMPTYRE {
            // C b.c:525-528: an empty-string leaf never starts a match
            setvec()[lp] = 0;
            return 0;
        }
        {
            let mut sv = setvec();
            let mut sc = setcnt();
            if sv[lp] != 1 {
                sv[lp] = 1;
                *sc += 1;
            }
        }
        if kind == CCL {
            // C b.c:533-534: `type(p) == CCL && *(int *) right(p) == 0`
            // → return 0 (an empty CCL matches empty, and nothing else).
            // right(p) is the class `int *` member array (cclenter-built,
            // terminated by a 0 member; an empty class is `{0}`), so the
            // C reads the FIRST INT member — the Oct-2023 fix for the old
            // `*(char *)` test, whose first-BYTE read misjudged any class
            // whose first member was a multiple of 256 as empty and
            // misread on big-endian systems.  Only a genuinely empty
            // class ({0}) reads empty now.
            if let RRight::Runes(v) = &tr.get(v).right
                && v.first().is_none_or(|&m| m == 0)
            {
                return 0;
            }
        }
        return 1;
    }
    match kind {
        PLUS => {
            // C b.c:536-539
            if first(tr.get(v).left, tr) == 0 {
                return 0;
            }
            1
        }
        STAR | QUEST => {
            // C b.c:540-543
            first(tr.get(v).left, tr);
            0
        }
        CAT => {
            // C b.c:544-546
            let l = tr.get(v).left;
            if first(l, tr) == 0 {
                let r = match tr.get(v).right {
                    RRight::Node(x) => x,
                    _ => NIL,
                };
                if r != NIL && first(r, tr) == 0 {
                    return 0;
                }
            }
            1
        }
        OR => {
            // C b.c:547-550: note right is evaluated BEFORE left
            let r = match tr.get(v).right {
                RRight::Node(x) => x,
                _ => NIL,
            };
            let b = first(r, tr);
            if first(tr.get(v).left, tr) == 0 || b == 0 {
                return 0;
            }
            1
        }
        ZERO => 0, // C b.c:551-552
        _ => {
            crate::lib::FATAL(
                b"can't happen: unknown type %d in first",
                &[MsgArg::D(kind as i64)],
            );
        }
    }
}

/// C `follow(v)` (b.c:496-525): collect the leaves that can follow `v`
/// into setvec, climbing parent links.  The C switch has no default: an
/// unmatched parent kind falls out silently.
pub fn follow(v: Idx, tr: &Retree) {
    if tr.get(v).kind == FINAL {
        return; // C b.c:500-501
    }
    let p = tr.get(v).parent;
    if p == NIL {
        // Unreachable for mkdfa-built trees: the root is a CAT whose right
        // child is FINAL, and first(FINAL) != 0 stops every climb before
        // the root (see the case analysis at plan §6.2).  C would
        // dereference NULL here; keep the port defined.
        return;
    }
    let pk = tr.get(p).kind;
    match pk {
        STAR | PLUS => {
            // C b.c:504-508
            first(v, tr);
            follow(p, tr);
        }
        OR | QUEST => {
            // C b.c:510-513
            follow(p, tr);
        }
        CAT => {
            // C b.c:515-523
            if v == tr.get(p).left {
                let r = match tr.get(p).right {
                    RRight::Node(x) => x,
                    _ => NIL,
                };
                if r != NIL && first(r, tr) == 0 {
                    follow(p, tr);
                }
            } else {
                follow(p, tr);
            }
        }
        _ => {} // C: no default case — fall out
    }
}

/// C `member(c, s)` (b.c:586-594): is rune `c` in the 0-terminated rune
/// array `s`?  The scan stops AT a 0 member without testing it (C
/// `while (*s) if (c == *s++)`), so 0 itself is never a member.
pub fn member(c: i32, s: &[i32]) -> bool {
    for &m in s {
        if m == 0 {
            break;
        }
        if c == m {
            return true;
        }
    }
    false
}

// ---------------------------------------------------------------------------
// gototab row accessors (b.c:599-695) + the matchers (b.c:697-942)
// ---------------------------------------------------------------------------

/// C static `entry_cmp(l, r)` (b.c:631-639): `return left->ch -
/// right->ch;` — unsigned subtraction converted to int, of which only the
/// sign is consumed by bsearch/qsort.  Two's-complement wrapping matches
/// the C arithmetic for every real rune pair (differences < 2^31 — runes
/// beyond 0x10FFFF never reach the DFA cache).
fn entry_cmp_ch(a: u32, b: u32) -> i32 {
    a.wrapping_sub(b) as i32
}

/// C static `resize_gototab(f, state)` (b.c:599-612): double the entries
/// array of row `state`.  C reallocs (`overflo(__func__)` on NULL —
/// unreachable here: Vec allocation aborts), then — per 1c424b1
/// "Initialize realloced memory to zero" — memsets the NEW tail to zero:
/// `orig_size = allocated`, `memset(p + orig_size, 0, orig_size *
/// sizeof(gtte))`, i.e. entries `[allocated, 2*allocated)`.  The mirror's
/// `Vec::resize(new_size, Gtt::default())` zero-extends exactly that
/// range (`entries.len() == allocated` is an invariant, so the extension
/// starts at the same offset C memsets); the old "indeterminate realloc
/// garbage" divergence note no longer applies — head C zeroes the same
/// entries the mirror does.
fn resize_gototab(f: &mut DfaInner, state: i32) {
    let row = &mut f.gototab[state as usize];
    let new_size = row.allocated * 2;
    row.entries.resize(new_size, Gtt::default());
    row.allocated = new_size;
}

/// C static `get_gototab(f, state, ch)` (b.c:614-629): glibc bsearch of
/// the key {ch, state:0} over the row's live range `entries[0..inuse)`
/// (bsearch on `inuse` entries, entry_cmp on ch): hit → the entry's
/// cached target state, miss → 0 ("not computed").  Mirrors the glibc
/// loop exactly: `l = 0; u = inuse; while (l < u) { idx = (l+u)/2; ... }`.
fn get_gototab(f: &DfaInner, state: i32, ch: i32) -> i32 {
    let row = &f.gototab[state as usize];
    let ch = ch as u32;
    let (mut l, mut u) = (0usize, row.inuse);
    while l < u {
        let idx = (l + u) / 2;
        let e = &row.entries[idx];
        if e.ch < ch {
            l = idx + 1;
        } else if e.ch > ch {
            u = idx;
        } else {
            return e.state as i32;
        }
    }
    0
}

/// C static `set_gototab(f, state, ch, val)` (b.c:641-688): insert or
/// update {ch → val} in row `state`.  All four C branches are mirrored
/// verbatim.  NOTE: the Nov-24-2023 rewrite's two off-by-one quirks
/// (append-after-max OVERWROTE `entries[inuse-1]`, losing the last live
/// entry; a missed-bsearch insert `++inuse`d BEFORE its write, orphaning
/// the fresh pair one PAST the live range) were fixed upstream by commit
/// ae724691 ("fixed a gototab bug that caused unnecessary reallocation",
/// Apr-22-2024) — repeated recomputes of an orphaned rune grew the live
/// count without bound.  The mirror below follows the FIXED head C:
/// (the later May-3-2024 g++ warning cleanup, commit d11704b3, only
/// re-cast the b.c:648 tail-compare to `(unsigned)ch > ...` —
/// semantically void: `gtte.ch` is `unsigned int` (awk.h:249-251), and
/// the mirror's entry `ch as u32` (b.rs:982) makes the parent and head
/// forms the same u32 comparison):
///
/// 1. `inuse == 0` → `entries[0] = {ch,val}`, `inuse = 1`.
/// 2. `ch > entries[inuse-1].ch` (larger than the live max) → grow when
///    `inuse + 1 >= allocated`, then APPEND `entries[inuse]` and
///    `inuse += 1`.  No sort: the array stays sorted.
/// 3. else bsearch the live range; on a hit update `item->state = val`.
/// 4. miss → grow when `inuse + 1 >= allocated`, write
///    `entries[inuse]` (the pre-increment index, i.e. the last slot of
///    the NEW live range `[0..inuse+1)`), then `++inuse` and qsort
///    (stable, like glibc mergesort) the live `entries[..inuse]` by ch —
///    the fresh pair sorts into place and is immediately visible.
///
/// Returns val exactly as C.  Every index write is within
/// `entries.len() == allocated` under the C resize conditions (rows start
/// at NCHARS ≥ 2 allocated and double on growth).
fn set_gototab(f: &mut DfaInner, state: i32, ch: i32, val: i32) -> i32 {
    let ch = ch as u32;
    let val = val as u32;
    let inuse = f.gototab[state as usize].inuse;
    // Row invariants, documented as debug-only (cannot fire in correct
    // runs): entries.len() == allocated is kept by both row-creating
    // sites (resize_state b.c:172-176 and resize_gototab b.c:599-612),
    // and inuse <= allocated because every inuse advance is preceded by
    // the C grow guard `inuse + 1 >= allocated` (the 0 → 1 first-entry
    // advance is safe since rows start at NCHARS ≥ 2).
    debug_assert!(f.gototab[state as usize].entries.len() == f.gototab[state as usize].allocated);
    debug_assert!(inuse <= f.gototab[state as usize].allocated);
    if inuse == 0 {
        // C b.c:643-647
        let row = &mut f.gototab[state as usize];
        row.entries[0] = Gtt { ch, state: val };
        row.inuse = 1;
    } else if ch > f.gototab[state as usize].entries[inuse - 1].ch {
        // C b.c:648-657: not seen yet (larger than the live max), insert
        // at the end and return — entries[inuse] then inuse++.
        if inuse + 1 >= f.gototab[state as usize].allocated {
            resize_gototab(f, state);
        }
        let row = &mut f.gototab[state as usize];
        row.entries[inuse] = Gtt { ch, state: val };
        row.inuse = inuse + 1;
    } else {
        // C b.c:653-663: maybe we have it, maybe we don't — bsearch.
        let hit = {
            let row = &f.gototab[state as usize];
            let (mut l, mut u) = (0usize, row.inuse);
            let mut found = None;
            while l < u {
                let idx = (l + u) / 2;
                let e = &row.entries[idx];
                if e.ch < ch {
                    l = idx + 1;
                } else if e.ch > ch {
                    u = idx;
                } else {
                    found = Some(idx);
                    break;
                }
            }
            found
        };
        if let Some(idx) = hit {
            // C b.c:669-672: we have it, update state and return.
            f.gototab[state as usize].entries[idx].state = val;
        } else {
            // C b.c:674-685: otherwise fall through to insert and
            // reallocate: write entries[inuse] FIRST (the pre-increment
            // index — the entry lands as the last slot of the new live
            // range), THEN ++inuse, and qsort the whole live range
            // (stable, glibc mergesort-equivalent) so the fresh pair
            // sorts into place and is immediately visible to get/set.
            let grow = {
                let row = &f.gototab[state as usize];
                row.inuse + 1 >= row.allocated
            };
            if grow {
                resize_gototab(f, state);
            }
            let row = &mut f.gototab[state as usize];
            // C-mandated write index: the pre-increment inuse.  Without
            // growth the guard above (pre-increment inuse + 1 <
            // allocated) leaves the write at inuse ≤ allocated - 1; with
            // growth the row was doubled first.
            debug_assert!(row.inuse < row.entries.len());
            row.entries[row.inuse] = Gtt { ch, state: val };
            row.inuse += 1;
            let live = &mut row.entries[..row.inuse];
            // qsort consumes only the comparator's sign; .cmp(&0) turns
            // the C int back into an Ordering with identical semantics.
            live.sort_by(|a, b| entry_cmp_ch(a.ch, b.ch).cmp(&0));
        }
    }
    val as i32
}

/// C static `clear_gototab(f, state)` (b.c:690-695): `memset(entries, 0,
/// allocated * sizeof(gtte)); inuse = 0;` — zero the WHOLE allocation
/// (all `allocated` entries, not just the live ones) and reset the live
/// count.  All `entries.len() == allocated` slots are zeroed here.
fn clear_gototab(f: &mut DfaInner, state: i32) {
    let row = &mut f.gototab[state as usize];
    row.entries.fill(Gtt::default());
    row.inuse = 0;
}

/// Read the accept flag of state `s`.
#[inline]
fn dfa_out(f: &Dfa, s: i32) -> u8 {
    f.borrow().out[s as usize]
}

/// C `(ns = get_gototab(f, s, c)) != 0 ? ns : cgoto(f, s, c)` (b.c:639-642)
/// — one DFA transition on rune `c` with the computed-transition cache.
fn trans(f: &Dfa, s: i32, c: i32) -> i32 {
    let ns = {
        let fi = f.borrow();
        get_gototab(&fi, s, c)
    };
    if ns != 0 { ns } else { cgoto(f, s, c) }
}

/// Byte at string position `i`; past the end reads the C string's implicit
/// NUL terminator.
#[inline]
fn byte_at(s: &[u8], i: usize) -> u8 {
    s.get(i).copied().unwrap_or(0)
}

/// C `match(f, p0)` (b.c:622-650) — "shortest match?" boolean matcher used
/// for `~`/`!~` with unanchored DFAs.  The ALL* wrapper keeps the
/// automaton alive across the whole string, so no position retry loop is
/// needed; the first accepting state ends the scan.  Does NOT touch
/// patbeg/patlen (C has no writes either).  Input is decoded as utf-8
/// runes at every position including the trailing NUL (which decodes as
/// rune 0 — the C `u8_rune(&rune, p)` runs before the `*p == 0` break).
pub fn r#match(f: &Dfa, p0: &[u8]) -> i32 {
    let mut s = f.borrow().initstat;
    // C b.c:634-635
    if dfa_out(f, s) != 0 {
        return 1;
    }
    let mut i = 0usize;
    loop {
        // C b.c:638-642: decode the rune at i, then get-or-compute the
        // transition (the empty tail decodes as (0, 1): the NUL rune).
        let (rune, n) = u8_rune(&p0[i..]);
        s = trans(f, s, rune);
        if dfa_out(f, s) != 0 {
            return 1;
        }
        // C b.c:645-647: if (*p == 0) break; p += n;
        if byte_at(p0, i) == 0 {
            break;
        }
        i += n;
    }
    0
}

/// C `pmatch(f, p0)` (b.c:652-706) — longest match within each start
/// position, leftmost start position wins (awk's match()/sub/gsub/split
/// matcher, always used with `anchor == true` DFAs).  Reports the match in
/// the g globals: patbeg = byte offset of the match start in `p0`, patlen =
/// its BYTE length (-1 while no match has been found, exactly like C; the
/// rune conversion happens in run.c matchop).  Structure mirrors C
/// exactly: the `q++` after the inner loop counts the NUL byte, and the
/// s == 1 "no transition" path skips straight to `nextin`.
pub fn pmatch(f: &Dfa, p0: &[u8]) -> i32 {
    let mut s = f.borrow().initstat;
    // C b.c:663-664: patbeg = p (offset 0); patlen = -1
    *patbeg() = 0;
    *patlen() = -1;
    let mut p = 0usize;
    loop {
        // attempt a match starting at position p (C: q = p)
        let mut q = p;
        let mut dead = false; // C: s == 1 → goto nextin
        loop {
            if dfa_out(f, s) != 0 {
                // C b.c:668-669: final state → length of the match so far
                *patlen() = (q - p) as i32;
            }
            // C b.c:671-675: decode rune at q; get-or-compute transition
            let (rune, rn) = u8_rune(&p0[q..]);
            s = trans(f, s, rune);
            if s == 1 {
                // C b.c:679-685: no transition
                if *patlen() >= 0 {
                    *patbeg() = p as i32;
                    return 1;
                }
                // C: goto nextin — no match from this origin
                dead = true;
                break;
            }
            if byte_at(p0, q) == 0 {
                break; // C b.c:687-688: NUL decoded, q not advanced past it
            }
            q += rn;
        }
        if !dead {
            // C b.c:691-693: q++ counts the NUL byte; don't count $
            q += 1;
            if dfa_out(f, s) != 0 {
                *patlen() = (q - p) as i32 - 1;
            }
            // C b.c:694-697
            if *patlen() >= 0 {
                *patbeg() = p as i32;
                return 1;
            }
        }
        // nextin: C b.c:698-703 — s = 2; if (*p == 0) break; p += n
        s = 2;
        if byte_at(p0, p) == 0 {
            break;
        }
        let (_, rn) = u8_rune(&p0[p..]);
        p += rn;
    }
    0
}

/// C `nematch(f, p0)` (b.c:708-755) — like pmatch but only non-empty
/// matches count (`patlen > 0`) and the final NUL position is never tried
/// (`while (*p)`), so the empty string can never match.  The outer retry
/// advances p by ONE BYTE (C `p++`, not a rune step).
pub fn nematch(f: &Dfa, p0: &[u8]) -> i32 {
    let n = p0.len();
    let mut s = f.borrow().initstat;
    // C b.c:719-720
    *patbeg() = 0;
    *patlen() = -1;
    let mut p = 0usize;
    while p < n {
        // C: while (*p)
        let mut q = p;
        let mut dead = false; // C: s == 1 → goto nnextin
        loop {
            if dfa_out(f, s) != 0 {
                *patlen() = (q - p) as i32;
            }
            let (rune, rn) = u8_rune(&p0[q..]);
            s = trans(f, s, rune);
            if s == 1 {
                // C b.c:732-737: no transition
                if *patlen() > 0 {
                    *patbeg() = p as i32;
                    return 1;
                }
                dead = true;
                break;
            }
            if byte_at(p0, q) == 0 {
                break;
            }
            q += rn;
        }
        if !dead {
            // C b.c:743-745: don't count $
            q += 1;
            if dfa_out(f, s) != 0 {
                *patlen() = (q - p) as i32 - 1;
            }
            // C b.c:746-749
            if *patlen() > 0 {
                *patbeg() = p as i32;
                return 1;
            }
        }
        // nnextin: C b.c:750-752 — s = 2; p++
        s = 2;
        p += 1;
    }
    0
}

/// C `fnematch(fa *pfa, FILE *f, char **pbuf, int *pbufsize, int quantum)`
/// (b.c:848-948) — the Nov-20-2023 rewrite (commit 345f907, FIXES:
/// "rewrite of fnematch to fix a number of issues, including extraneous
/// output, out-of-bounds access, number of bytes to push back after a
/// failed match etc. thanks to Miguel Pineiro Jr."), with the Mar-10-2024
/// use-after-free fix (commit 77c8ffa7: "fix for fnematch use-after-free
/// bug resulting from adjbuf invalidating the pointers to buf"; the C
/// relocates its i/j/k/patbeg cursors after a MOVING adjbuf and
/// `MAX_UTF_BYTES` was replaced by `awk_mb_cur_max`).  Stream-fed RS-regexp
/// record matcher: reads raw bytes from the stream into the record window
/// in `awk_mb_cur_max` refills, decodes one utf-8 rune per step with
/// `u8_rune`, runs the DFA, and on a match pushes every buffered byte
/// after the matched text back on the stream and NUL-terminates the
/// buffer at patbeg+patlen; readrec then cuts the record at g::patbeg.
/// The old getrune/Runedata helper pair (rewrite c78a04e) was deleted by
/// this commit.
///
/// Cursor invariants (C comment b.c:857-863): buf <= i <= j <= k <=
/// buf+bufsize — i: origin of the active substring, j: current character,
/// k: destination of the next getc.  In the mirror i/j/k are Vec byte
/// offsets (they stay valid across adjbuf relocations — C had to be
/// FIXED to make its pointers do the same; see the module CONTRACT-NOTE).
///
/// Mirror notes (see also the module CONTRACT-NOTE):
/// * Refill (b.c:872-899): while k - j < awk_mb_cur_max the loop first
///   grows the window via `adjbuf` when k + awk_mb_cur_max > bufsize
///   (b.c:873-889; C records obuf and re-anchors i/j/k/patbeg when the
///   buffer moves — offsets here never move), then getc's up to
///   awk_mb_cur_max bytes storing `c == EOF ? 0 : c` (b.c:890); EOF
///   stores a NUL byte and stops the refill after the `ferror` FATAL
///   check (b.c:892-896).  After EOF every further refill writes exactly
///   one NUL (getc keeps returning EOF), so the scan consumes the NULs
///   one per outer iteration.  Refill depth only shifts HOW MANY stream
///   bytes each getc burst consumes — the window's written bytes are
///   always the same sequential stream prefix (plus trailing EOF NULs),
///   so the refill-size change from MAX_UTF_BYTES (4) to awk_mb_cur_max
///   (1 under LC_ALL=C, 6 under glibc's C.utf8) alters no observable
///   layout.  Provenance: commit d11704b3 (the May-3-2024 g++ warning
///   cleanup) re-cast the refill test to `k - j < (int)awk_mb_cur_max`
///   (b.c:872) — semantically void: the b.c:857-863 cursor invariant
///   keeps k - j non-negative, so a signed compare of that non-negative
///   ptrdiff_t against the small positive int has the same truth table
///   as the mirror's usize-vs-usize test (b.rs:1336).
/// * Decode (b.c:900): `j += u8_rune(&buf[j..])` — the C decode is
///   strlen-bounded over the NUL-terminated window; the mirror's
///   slice-bounded call decodes identically because readrec's window
///   memset (lib.c:239) and the Vec's zeroed tail put zeros exactly where
///   C's first NUL sits, and zeros fail every u8_rune continuation check.
///   j never exceeds k: a refill always precedes a decode that could
///   reach the written end (b.c:872), and a multi-byte decode needs
///   continuation bytes the zeroed tail cannot supply.
/// * Final state (b.c:907-912): on every visit patbeg/patlen are
///   re-recorded (`patbeg = i; patlen = j - i;`) and the `don't count $`
///   decrement fires for c == 0 (EOF NUL or a real NUL data byte) — the
///   last visit wins.  On the found=false path no final state was ever
///   visited, so patbeg is left untouched (C's stale/NULL pointer).
/// * Loop control (b.c:914-925): a viable origin continues; a recorded
///   match breaks; a dead origin advances i by ONE rune
///   (`i += u8_rune(&buf[i..])`, b.c:920) and ends the scan when that
///   rune is 0; `j = i; s = 2` restarts the automaton.
/// * Return (b.c:927-947): when patlen is nonzero, bytes k-1 down to
///   patbeg+patlen are popped and every NONZERO byte is ungetc'd in LIFO
///   order (zero bytes — real NUL data bytes and EOF NULs — are dropped,
///   not pushed back), then the buffer is NUL-terminated at patbeg+patlen
///   (b.c:943).  The C FATAL texts are kept for parity: "fnematch: getc
///   error" on a read error (b.c:893-894) and "unable to ungetc '%c'" for
///   a popped 0xFF, whose signed-char read is -1 == EOF and fails glibc's
///   ungetc (b.c:940-941).  The pre-fix trailing `*pbuf = buf;
///   *pbufsize = bufsize` (which C moved into the adjbuf branch) has no
///   mirror equivalent: the Vec is the same object across relocations
///   and `*pbufsize` tracks buf.len() through every adjbuf.
pub fn fnematch(
    f: &Dfa,
    inf: &mut AwkFile,
    buf: &mut Vec<u8>,
    pbufsize: &mut usize,
    quantum: usize,
) -> bool {
    // C b.c:850-851: s = pfa->initstat; patlen = 0
    let mut s = f.borrow().initstat;
    *patlen() = 0;
    // C reads the `awk_mb_cur_max` global (main.c:56/121) at every
    // refill; it is fixed for the process lifetime, so one capture here
    // is equivalent.  Locale gating is what changed the refill depth:
    // the C used the constant MAX_UTF_BYTES (4) until commit 77c8ffa7.
    let mbmax = *crate::g::awk_mb_cur_max();
    // C b.c:865: i = j = k = buf
    let mut i: usize = 0;
    let mut j: usize = 0;
    let mut k: usize = 0;
    loop {
        // C b.c:872-899: refill — keep at least awk_mb_cur_max decodable
        // ahead of j (u8_rune may read up to awk_mb_cur_max bytes).
        if k - j < mbmax {
            if k + mbmax > buf.len() {
                // C b.c:873-889: adjbuf(&buf, &bufsize, bufsize +
                // awk_mb_cur_max, quantum, 0, "fnematch").  Vec::resize
                // zero-fills the extension while C realloc leaves garbage
                // there, but that region is unreachable by any decode (a
                // NUL cut always precedes it) — capacity-only difference,
                // never a content one.  The C FATAL "out of memory in
                // fnematch" (run.c:124-126) is unreachable in Rust.
                crate::run::adjbuf(
                    buf,
                    pbufsize,
                    buf.len() + mbmax,
                    quantum,
                    None,
                    Some("fnematch"),
                );
            }
            // C b.c:890-898: for (n = awk_mb_cur_max; n > 0; n--) {
            //     *k++ = (c = getc(f)) != EOF ? c : 0;
            //     if (c == EOF) { if (ferror(f))
            //         FATAL("fnematch: getc error"); break; } }
            for _ in 0..mbmax {
                let c = inf.getc();
                buf[k] = if c == -1 { 0 } else { c as u8 };
                k += 1;
                if c == -1 {
                    if inf.ferror() {
                        crate::lib::FATAL(b"fnematch: getc error", &[]);
                    }
                    break;
                }
            }
        }
        // C b.c:900: j += u8_rune(&c, j) — the decode runs over
        // the window FROM j, NUL-bounded in C; the mirror passes the tail
        // slice, whose zeroed region beyond the written data (window
        // memset + Vec zero tail, buf.len() == *pbufsize) ends the decode
        // at the same rune C's strlen does.
        let (c, n) = crate::run::u8_rune(&buf[j..]);
        j += n;
        // C b.c:902-905: s = get_gototab/cgoto on the rune c
        s = trans(f, s, c);
        // C b.c:907-912: final state → record the match so far (patbeg/
        // patlen re-recorded at EVERY final-state visit — the last one
        // wins); a rune 0 (EOF NUL or a real NUL data byte) is not
        // counted — don't count $
        if dfa_out(f, s) != 0 {
            *patbeg() = i as i32;
            *patlen() = (j - i) as i32;
            if c == 0 {
                *patlen() -= 1;
            }
        }
        // C b.c:914-917: origin i still viable → next rune; a recorded
        // match ends the scan (patlen is a C int, so a NEGATIVE value
        // would also break, but patlen can never go below 0 here:
        // j >= i+1 after the decode, and the c==0 decrement happens at
        // most once per recording).
        if c != 0 && s != 1 {
            continue;
        }
        if *patlen() != 0 {
            break;
        }
        // C b.c:919-924: no match at origin i — advance i past ONE rune
        // (reading at i is bounded like the j-decode) and start over.
        let (c2, n2) = crate::run::u8_rune(&buf[i..]);
        i += n2;
        if c2 == 0 {
            break; // C b.c:921-922: no match
        }
        j = i;
        s = 2;
    }
    // C head deleted its old trailing write-back (`*pbuf = buf;
    // *pbufsize = bufsize` — moved into the adjbuf relocation branch by
    // commit 77c8ffa7): the Vec is the same object across relocations
    // and *pbufsize tracks buf.len() through every adjbuf, so there is
    // nothing to write back either way.
    if *patlen() != 0 {
        // C b.c:939-942: do { if (*--k && ungetc(*k, f) == EOF)
        //     FATAL("unable to ungetc '%c'", *k); }
        // while (k > patbeg + patlen);
        // *k = '\0';
        // The entry k > patbeg + patlen is guaranteed: the recorded match
        // end is patbeg + patlen = j_visit (or j_visit - 1 for a c == 0
        // visit) with the scan having buffered past it, so the mirror's
        // while-form pops the same bytes C's do-while does.  Zero bytes
        // (real NUL data bytes and EOF NULs) are dropped, not pushed
        // back; a 0xFF pops as -1 through C's signed char and fails
        // glibc's ungetc → FATAL, reproduced byte-for-byte here
        // (AwkFile::ungetc itself only fails outside 0..=255).
        let pbeg = *patbeg() as usize;
        let plen = *patlen() as usize;
        let end = pbeg + plen;
        while k > end {
            k -= 1;
            let b = buf[k];
            if b != 0 {
                if b == 0xFF {
                    crate::lib::FATAL(b"unable to ungetc '%c'", &[MsgArg::C(0xFF)]);
                }
                inf.ungetc(i32::from(b));
            }
        }
        buf[k] = 0; // C b.c:943: the terminating NUL
        return true;
    }
    false // C b.c:946-947
}

// ---------------------------------------------------------------------------
// regexp parser (b.c:734-856) over the arena (§6.2)
// ---------------------------------------------------------------------------

/// Byte of `basestr` at offset `at` (C `*prestr` reads; past the end is the
/// implicit NUL).
#[inline]
fn base_byte(at: usize) -> u8 {
    byte_at(&basestr(), at)
}

/// C relex `c = *prestr++` — read the current lexer byte and advance past
/// it (the NUL terminator is not advanced past; C reads it, then backs
/// up: b.c:1045).
#[inline]
fn next_byte() -> u8 {
    let p = *prestr();
    let c = base_byte(p);
    if c != 0 {
        *prestr() = p + 1;
    }
    c
}

/// C `reparse(p)` (b.c:734-750): parse the regexp text of `p` with the
/// relex grammar into the arena; returns the tree root.
///
/// CONTRACT-NOTE: takes `&mut Retree` (see module doc) — C threads the
/// tree through the parse by return value; the arena index is that value.
pub fn reparse(p: &[u8], tr: &mut Retree) -> Idx {
    // C b.c:739: lastre = prestr = p — prestr cursor starts at 0.
    *lastre() = p.to_vec();
    *prestr() = 0;
    dprintf!("reparse <{}>\n", String::from_utf8_lossy(p));
    *rtok() = relex();
    // C b.c:741-745: GNU compatibility: an empty regexp matches anything
    if *rtok() == 0 {
        return tr.node(EMPTYRE, NIL, RRight::None);
    }
    let np = regexp(tr);
    if *rtok() != 0 {
        fatal_syntax_error();
    }
    np
}

/// C `FATAL("syntax error in regular expression %s at %s", lastre,
/// prestr)` (b.c:748, 809) — prestr is a C-string pointer into the current
/// basestr, so the second %s is the tail of basestr from the cursor.
fn fatal_syntax_error() -> ! {
    let (lr, rest) = {
        let bs = basestr();
        let p = *prestr();
        (lastre().clone(), bs[p.min(bs.len())..].to_vec())
    };
    crate::lib::FATAL(
        b"syntax error in regular expression %s at %s",
        &[MsgArg::S(lr), MsgArg::S(rest)],
    )
}

/// C `regexp()` (b.c:752-755).
pub fn regexp(tr: &mut Retree) -> Idx {
    alt(concat(primary(tr), tr), tr)
}

/// C `primary()` (b.c:998-1055).
pub fn primary(tr: &mut Retree) -> Idx {
    let tok = *rtok();
    match tok {
        CHAR => {
            // C b.c:763-767
            *lastatom() = Some(*starttok());
            let np = tr.node(CHAR, NIL, RRight::Ch(*rlxval()));
            *rtok() = relex();
            unary(np, tr)
        }
        ALL => {
            // C b.c:768-770
            *rtok() = relex();
            unary(tr.node(ALL, NIL, RRight::None), tr)
        }
        EMPTYRE => {
            // C b.c:771-773
            *rtok() = relex();
            unary(tr.node(EMPTYRE, NIL, RRight::None), tr)
        }
        DOT => {
            // C b.c:774-777
            *lastatom() = Some(*starttok());
            *rtok() = relex();
            unary(tr.node(DOT, NIL, RRight::None), tr)
        }
        CCL | NCCL => {
            // C b.c:926-935: rlxstr → cclenter (rune member array)
            let np = tr.node(tok, NIL, RRight::Runes(cclenter(&rlxstr())));
            *lastatom() = Some(*starttok());
            *rtok() = relex();
            unary(np, tr)
        }
        TOK_CARET => {
            // C b.c:788-790: ^ is a CHAR leaf whose value is HAT
            *rtok() = relex();
            unary(tr.node(CHAR, NIL, RRight::Ch(HAT)), tr)
        }
        TOK_DOLLAR => {
            // C b.c:791-793: $ is a CHAR leaf with a NIL right (value 0 —
            // only the end-of-string NUL matches it)
            *rtok() = relex();
            unary(tr.node(CHAR, NIL, RRight::None), tr)
        }
        TOK_LPAREN => {
            // C b.c:794-809
            *lastatom() = Some(*starttok());
            let savelastatom = *starttok(); // starttok - basestr == offset
            *rtok() = relex();
            if *rtok() == TOK_RPAREN {
                // C b.c:1040-1042: special pleading for () — an empty class
                // built with `cclenter("")` (Oct-2023: was tostring("")):
                // as an int* class view the empty string's rune array is
                // `{0}`, which first()'s `*(int *)right(p) == 0` test reads
                // as the empty CCL.
                *rtok() = relex();
                return unary(tr.node(CCL, NIL, RRight::Runes(vec![0])), tr);
            }
            let np = regexp(tr);
            if *rtok() == TOK_RPAREN {
                // C b.c:804: lastatom = basestr + savelastatom (Restore)
                *lastatom() = Some(savelastatom);
                *rtok() = relex();
                return unary(np, tr);
            }
            fatal_syntax_error();
        }
        _ => {
            // C b.c:810-811: illegal primary
            let (lr, rest) = {
                let bs = basestr();
                let p = *prestr();
                (lastre().clone(), bs[p.min(bs.len())..].to_vec())
            };
            crate::lib::FATAL(
                b"illegal primary in regular expression %s at %s",
                &[MsgArg::S(lr), MsgArg::S(rest)],
            );
        }
    }
}

/// C `concat(np)` (b.c:1057-1068) — gather the concatenation chain.
pub fn concat(np: Idx, tr: &mut Retree) -> Idx {
    let tok = *rtok();
    match tok {
        CHAR | DOT | ALL | CCL | NCCL | TOK_DOLLAR | TOK_LPAREN => {
            let right = primary(tr);
            let cat = tr.node(CAT, np, RRight::Node(right));
            concat(cat, tr)
        }
        EMPTYRE => {
            // C b.c:1063-1065 (dead code: relex never returns EMPTYRE; kept
            // for structural fidelity) — `op2(CCL, NIL, cclenter(""))`
            // padding (Oct-2023: was tostring("")): the empty class as an
            // int* rune-array view is `{0}`
            *rtok() = relex();
            let empty = tr.node(CCL, NIL, RRight::Runes(vec![0]));
            let right = primary(tr);
            let cat = tr.node(CAT, empty, RRight::Node(right));
            concat(tr.node(CAT, np, RRight::Node(cat)), tr)
        }
        _ => np,
    }
}

/// C `alt(np)` (b.c:829-836).
pub fn alt(np: Idx, tr: &mut Retree) -> Idx {
    if *rtok() == OR {
        *rtok() = relex();
        let right = concat(primary(tr), tr);
        let or = tr.node(OR, np, RRight::Node(right));
        alt(or, tr)
    } else {
        np
    }
}

/// C `unary(np)` (b.c:838-856) — postfix `*`, `+`, `?`, and the `{0}`
/// ZERO token.
pub fn unary(np: Idx, tr: &mut Retree) -> Idx {
    let tok = *rtok();
    match tok {
        STAR | PLUS | QUEST | ZERO => {
            *rtok() = relex();
            let u = tr.node(tok, np, RRight::None);
            unary(u, tr)
        }
        _ => np,
    }
}

// ---------------------------------------------------------------------------
// character escapes, classes (b.c:300-410, 858-910)
// ---------------------------------------------------------------------------

/// C `hexstr(pp, max)` (b.c:339-355): eval up to `max` hex digits at the
/// cursor, advancing it past them; stops (without advancing) at the first
/// non-hex digit.  `s` is the string the cursor indexes into (the C
/// `const uschar **pp` is unbounded; here a byte past the end reads as 0,
/// which isxdigit rejects).  C `int` accumulation semantics are mirrored
/// with wrapping arithmetic (`\u` values up to 0xFFFFFFFF wrap exactly
/// like the C int overflow).
pub fn hexstr(pp: &mut usize, s: &[u8], max: usize) -> i32 {
    let mut n: i32 = 0;
    for _ in 0..max {
        let c = s.get(*pp).copied().unwrap_or(0);
        if !cenv::isxdigit(c) {
            break;
        }
        *pp += 1;
        n = n.wrapping_mul(16).wrapping_add(if cenv::isdigit(c) {
            // C b.c:346-347 uses isdigit() for the digit branch
            c as i32 - b'0' as i32
        } else if (b'a'..=b'f').contains(&c) {
            c as i32 - b'a' as i32 + 10
        } else {
            c as i32 - b'A' as i32 + 10
        });
    }
    n
}

/// C `quoted(pp)` (b.c:361-401): pick up the next thing after a `\\` and
/// advance the cursor past it.  `s` is the string the cursor indexes into.
/// Escape values are full `int`s (the C `c`); the 8-bit truncation now
/// happens where C stores them (the rune class buffer / CHAR leaf), not
/// here — so `\u` up to 0xFFFFFFFF and `\777` = 511 pass through as such.
pub fn quoted(pp: &mut usize, s: &[u8]) -> i32 {
    // C b.c:367: BUG: should advance by utf-8 char even if makes no sense
    // — the escape machinery below stays byte-based, exactly like C.
    let p = *pp;
    let Some(&c0) = s.get(p) else {
        // past the end: C would read the byte after the NUL; treat as NUL
        return 0;
    };
    *pp = p + 1;
    let c: i32 = match c0 {
        b't' => b'\t' as i32,
        b'n' => b'\n' as i32,
        b'f' => 0x0c,
        b'r' => b'\r' as i32,
        b'b' => 0x08,
        b'v' => 0x0b,
        b'a' => 0x07,
        b'\\' => b'\\' as i32,
        b'x' => {
            // C b.c:385-386: 2 hex digits follow; this adds a null if the
            // number is invalid
            hexstr(pp, s, 2)
        }
        b'u' => {
            // C b.c:387-388: unicode char number up to 8 hex digits
            hexstr(pp, s, 8)
        }
        _ if (b'0'..=b'7').contains(&c0) => {
            // C b.c:389-396: \d \dd \ddd
            let mut n = (c0 - b'0') as i32;
            if (b'0'..=b'7').contains(&s.get(*pp).copied().unwrap_or(0)) {
                n = 8 * n + s.get(*pp).copied().unwrap_or(0) as i32 - b'0' as i32;
                *pp += 1;
                if (b'0'..=b'7').contains(&s.get(*pp).copied().unwrap_or(0)) {
                    n = 8 * n + s.get(*pp).copied().unwrap_or(0) as i32 - b'0' as i32;
                    *pp += 1;
                }
            }
            n
        }
        // C: /* else */ c = c
        _ => c0 as i32,
    };
    c
}

/// C `cclenter(argp)` (b.c:403-464): decode a character-class body
/// (brackets already stripped by relex) into a 0-terminated RUNE array:
/// utf-8-decode each source rune, process `\\` escapes (with C's
/// byte-based `quoted`), expand `lo-c2` ranges on the utf-32 values, and
/// return the members plus the trailing 0 terminator (C: `*bp = 0` and
/// the retp copy of buf[0..=bp]).
///
/// C's `static int *buf / bufsz` scratch (b.c:409-410) is NOT mirrored —
/// each call builds a fresh Vec, which is behavior-identical (the static
/// only avoided realloc; its FATAL growth texts "out of space for
/// character class [%.10s...] 1|2", b.c:413/438/451, are unreachable for
/// a Vec).  `bp`/`i`/`buf.len()` are one cursor (each write bumps both).
pub fn cclenter(arg: &[u8]) -> Vec<i32> {
    let mut buf: Vec<i32> = Vec::new(); // members written; len == C bp-buf
    let mut i: i32 = 0; // C b.c:415 `i` — count of members written
    let mut p: usize = 0; // cursor into arg (C `const uschar *p`)
    loop {
        // C b.c:415: for (i = 0; *p != 0; ) — one rune per pass
        if p >= arg.len() || arg[p] == 0 {
            break;
        }
        let (mut c, n) = crate::run::u8_rune(&arg[p..]);
        p += n;
        if c == b'\\' as i32 {
            // C b.c:418-419
            c = quoted(&mut p, arg);
        } else if c == b'-' as i32 && i > 0 && buf[(i - 1) as usize] != 0 {
            // C b.c:420: c == '-' && i > 0 && bp[-1] != 0
            if p < arg.len() && arg[p] != 0 {
                // C b.c:421-427: c = bp[-1]; c2 = rune at p (escape-decoded)
                let lo = buf[(i - 1) as usize];
                let (mut c2, n2) = crate::run::u8_rune(&arg[p..]);
                p += n2;
                if c2 == b'\\' as i32 {
                    // C b.c:426-427: BUG: sets p, has to be u8 size — the
                    // escape decode advances by bytes, mirroring C
                    c2 = quoted(&mut p, arg);
                }
                if lo > c2 {
                    // C b.c:428-432: empty range; ignore the '-': bp--; i--
                    // — the slot lo occupied is handed to the next member
                    // (Vec pop ≡ C's in-place overwrite)
                    buf.pop();
                    i -= 1;
                    continue;
                }
                // C b.c:433-443: while (c < c2) *bp++ = ++c — appends
                // lo+1 ..= c2; c2 itself stays in the source text
                let mut x = lo;
                while x < c2 {
                    x += 1;
                    buf.push(x);
                    i += 1;
                }
                continue;
            }
        }
        // A '-' at the class end (A && !B above) falls through here and is
        // written literally, exactly like C (b.c:420-456).
        // C b.c:447-455: *bp++ = c; i++
        buf.push(c);
        i += 1;
    }
    // C b.c:457: *bp = 0 — the terminator travels with the class (member
    // scans stop at it); C's DPRINTF of the result was removed upstream
    // (b.c:458: "BUG: can't print array of int")
    buf.push(0);
    buf
}

/// C `overflo(s)` (b.c:466-469).
pub fn overflo(s: &[u8]) -> ! {
    crate::lib::FATAL(
        b"regular expression too big: out of space in %.30s...",
        &[MsgArg::S(s.to_vec())],
    );
}

/// C `(xisblank)(c)` (b.c:1029-1033) — "blank" class membership: C's headers
/// do not reliably provide isblank, so this is defined here.
pub fn xisblank(c: u8) -> bool {
    c == b' ' || c == b'\t'
}

/// C `static const struct charclass charclasses[]` (b.c:1036-1058) — POSIX
/// character class names and membership predicates (locale-driven via the
/// types::cenv ctype shim, matching C's isalpha & Co. under LC_CTYPE).
struct Charclass {
    name: &'static [u8],
    func: fn(u8) -> bool,
}

const CHARCLASSES: [Charclass; 12] = [
    Charclass {
        name: b"alnum",
        func: cenv::isalnum,
    },
    Charclass {
        name: b"alpha",
        func: cenv::isalpha,
    },
    Charclass {
        name: b"blank",
        func: xisblank,
    },
    Charclass {
        name: b"cntrl",
        func: cenv::iscntrl,
    },
    Charclass {
        name: b"digit",
        func: cenv::isdigit,
    },
    Charclass {
        name: b"graph",
        func: cenv::isgraph,
    },
    Charclass {
        name: b"lower",
        func: cenv::islower,
    },
    Charclass {
        name: b"print",
        func: cenv::isprint,
    },
    Charclass {
        name: b"punct",
        func: cenv::ispunct,
    },
    Charclass {
        name: b"space",
        func: cenv::isspace,
    },
    Charclass {
        name: b"upper",
        func: cenv::isupper,
    },
    Charclass {
        name: b"xdigit",
        func: cenv::isxdigit,
    },
];

// ---------------------------------------------------------------------------
// {n,m} repetition rewriting (b.c:912-1020)
// ---------------------------------------------------------------------------

// C REPEAT_* special_case codes (b.c:912-915)
const REPEAT_SIMPLE: i32 = 0;
const REPEAT_PLUS_APPENDED: i32 = 1;
const REPEAT_WITH_Q: i32 = 2;
const REPEAT_ZERO: i32 = 3;

/// C `replace_repeat(reptok, reptoklen, atom, atomlen, firstnum, secondnum,
/// special_case)` (b.c:917-981) — rewrite the current regexp source so the
/// `{n,m}` specifier becomes an equivalent plain ERE string: the atom
/// before the repetition is repeated (firstnum - 1 extra copies), with `?`
/// (REPEAT_WITH_Q), `+` (REPEAT_PLUS_APPENDED) or `()` (REPEAT_ZERO)
/// suffixes as needed.  `basestr` is replaced by the new text and
/// `prestr` is moved to just past the surviving first atom copy, so relex
/// rescans the generated text as ordinary tokens.  Returns the number of
/// characters of the specifier the caller must additionally account for
/// (1 normally, 2 for REPEAT_ZERO whose text shrinks).
///
/// All offsets are into the current basestr.
fn replace_repeat(
    reptok: usize,
    reptoklen: usize,
    atom: usize,
    atomlen: usize,
    firstnum: i32,
    secondnum: i32,
    special_case: i32,
) -> i32 {
    // C b.c:924-925
    let init_q = firstnum == 0;
    // C b.c:925: n_q_reps = secondnum - firstnum  (m > n)
    let n_q_reps = secondnum.wrapping_sub(firstnum);
    let prefix_length = reptok; // C b.c:926: reptok - basestr
    let bs_len = basestr().len();
    // C b.c:927: suffix_length = strlen(reptok) - reptoklen
    let suffix_length = bs_len - reptok - reptoklen;

    // C b.c:928-941 size accounting, in i64 to stay defined where C's int
    // arithmetic would overflow on absurd repetition counts.
    let mut size: i64 = (prefix_length + suffix_length) as i64;
    if firstnum > 1 {
        size += atomlen as i64 * (firstnum as i64 - 1);
    }
    match special_case {
        REPEAT_PLUS_APPENDED => size += 1,
        REPEAT_WITH_Q => {
            size += init_q as i64 + (atomlen as i64 + 1) * (n_q_reps as i64 - init_q as i64);
        }
        REPEAT_ZERO => size += 2,
        _ => {}
    }
    if size > isize::MAX as i64 / 2 {
        // C: malloc of the (overflowed/negative → huge) size fails →
        // FATAL "out of space in reg expr %.10s.." (b.c:942-943)
        out_of_space_in_reg_expr();
    }
    let mut buf: Vec<u8> = Vec::with_capacity(size as usize + 1);
    // C b.c:944-945: copy the prefix — everything before the {n,m}
    // specifier, i.e. the surviving first atom copy included.  The Vec
    // length tracks C's `j` write cursor.
    let bs = basestr();
    buf.extend_from_slice(&bs[..prefix_length]);
    if special_case == REPEAT_ZERO {
        // C b.c:946-950: back over the atom and write () in its place
        // (j -= atomlen; buf[j++] = '('; buf[j++] = ')') — the atom's own
        // bytes after `at` are overwritten/truncated away.
        let at = prefix_length - atomlen;
        buf.truncate(at);
        buf.push(b'(');
        buf.push(b')');
    }
    // C b.c:951-954: copy the atom (firstnum - 1) more times
    let mut i = 1i32;
    while i < firstnum {
        buf.extend_from_slice(&bs[atom..atom + atomlen]);
        i += 1;
    }
    match special_case {
        REPEAT_PLUS_APPENDED => {
            // C b.c:955-956: the trailing +
            buf.push(b'+');
        }
        REPEAT_WITH_Q => {
            // C b.c:957-964: an optional lead ? then (atom ?) pairs
            if init_q {
                buf.push(b'?');
            }
            let mut i2 = init_q as i32;
            while i2 < n_q_reps {
                buf.extend_from_slice(&bs[atom..atom + atomlen]);
                buf.push(b'?');
                i2 += 1;
            }
        }
        _ => {}
    }
    // C b.c:966-968: the suffix (text after the {n,m} specifier)
    buf.extend_from_slice(&bs[reptok + reptoklen..]);
    drop(bs);
    // C b.c:970-973: free the old basestr (only when it was a rewritten
    // buffer — never the caller's original) — moot in Rust.
    *basestr() = buf;
    *prestr() = prefix_length;
    if special_case == REPEAT_ZERO {
        // C b.c:976-977: prestr -= atomlen — the next token starts at the
        // '(' of the rewritten ()
        *prestr() = prefix_length - atomlen;
        return 2; // C b.c:978-979: ret++
    }
    1
}

/// C `FATAL("out of space in reg expr %.10s..", lastre)` (b.c:943, 1068).
fn out_of_space_in_reg_expr() -> ! {
    crate::lib::FATAL(
        b"out of space in reg expr %.10s..",
        &[MsgArg::S(lastre().clone())],
    );
}

/// C `repeat(reptok, reptoklen, atom, atomlen, firstnum, secondnum)`
/// (b.c:983-1020) — dispatch of the {n} / {n,} / {n,m} / {0} rewrites.
fn repeat(
    reptok: usize,
    reptoklen: usize,
    atom: Option<usize>,
    atomlen: usize,
    firstnum: i32,
    secondnum: i32,
) -> i32 {
    let Some(atom) = atom else { return 0; }; // C b.c:1215-1216: atom == NULL → no rewrite
    if secondnum < 0 {
        // C b.c:993-1000: {n,} → repeat n-1 times followed by PLUS
        if firstnum < 2 {
            crate::lib::FATAL(b"internal error", &[]); // C b.c:996
        }
        replace_repeat(
            reptok,
            reptoklen,
            atom,
            atomlen,
            firstnum,
            secondnum,
            REPEAT_PLUS_APPENDED,
        )
    } else if firstnum == secondnum {
        // C b.c:1001-1011: {n} or {n,n} → repeat n-1 times
        if firstnum == 0 {
            // C b.c:1003-1007: {0}/{0,0} — the replacement can be SMALLER
            // than the original ERE
            replace_repeat(
                reptok,
                reptoklen,
                atom,
                atomlen,
                firstnum,
                secondnum,
                REPEAT_ZERO,
            )
        } else {
            replace_repeat(
                reptok,
                reptoklen,
                atom,
                atomlen,
                firstnum,
                secondnum,
                REPEAT_SIMPLE,
            )
        }
    } else if firstnum < secondnum {
        // C b.c:1012-1015: {n,m} → repeat n-1 times then x?x?…x?
        replace_repeat(
            reptok,
            reptoklen,
            atom,
            atomlen,
            firstnum,
            secondnum,
            REPEAT_WITH_Q,
        )
    } else {
        // C b.c:1016-1018: error — shouldn't be here (n > m)
        crate::lib::FATAL(b"internal error", &[]);
    }
}

// ---------------------------------------------------------------------------
// relex (b.c:1172-1400) — the regexp lexer
// ---------------------------------------------------------------------------

/// Capacity guard for the class-text buffer (`relex_buf`).  C sizes it
/// once at `5 * strlen(prestr) + 1` (b.c:1232-1234; "BUG: was 2. what
/// value?") and grows inside the POSIX-class member loop (b.c:1265,
/// whatrtn "relex2"); a multi-byte tail after a large POSIX expansion can
/// outgrow the pre-size in C (a latent overflow, admitted by the comment
/// upstream), so every class-text write below goes through this same
/// relex2-shaped adjbuf first — growth is unobservable except where C is
/// out of bounds.
fn relex_grow(bp: usize, need: usize) {
    let mut b = relex_buf();
    let mut bsz = relex_bufsz();
    if !crate::run::adjbuf(&mut b, &mut bsz, bp + need, 100, None, Some("relex2")) {
        drop(b);
        drop(bsz);
        out_of_space_for_reg_expr();
    }
}

/// C `relex()` (b.c:1172-1400): lexical analyzer for reparse.  Reads from
/// basestr at prestr; a multi-byte utf-8 rune is one CHAR token (b.c:1189-
/// 1193); handles char classes (including POSIX `[[:alpha:]]`, collating
/// `[[.c.]]` and equivalence `[[=c=]]` elements, copying multi-byte class
/// runes RAW, b.c:1236-1240), escapes, and `{n,m}` repetitions — which
/// REWRITE basestr and rescan.
pub fn relex() -> i32 {
    'rescan: loop {
        // C b.c:1187: starttok = prestr
        *starttok() = *prestr();
        // C b.c:1189-1193: a utf-8 rune (2+ bytes) is a single CHAR token
        // (the slice past the end decodes as the NUL rune with n == 1)
        let p = *prestr();
        let (rune, n) = crate::run::u8_rune(&basestr()[p..]);
        if n > 1 {
            *rlxval() = rune;
            let np = p + n; // C: prestr += n; starttok = prestr
            *prestr() = np;
            *starttok() = np;
            return CHAR;
        }
        let c = next_byte();
        match c {
            b'|' => return OR,
            b'*' => return STAR,
            b'+' => return PLUS,
            b'?' => return QUEST,
            b'.' => return DOT,
            0 => return 0, // C b.c:1045: prestr--; return '\0'
            b'^' | b'$' => return c as i32,
            b'(' => {
                *parens() += 1; // C b.c:1049-1051
                return b'(' as i32;
            }
            b')' => {
                if *parens() != 0 {
                    *parens() -= 1;
                    return b')' as i32;
                }
                // C b.c:1057-1059: unmatched close parenthesis; per POSIX,
                // treat as literal
                *rlxval() = b')' as i32;
                return CHAR;
            }
            b'\\' => {
                // C b.c:1060-1062
                *rlxval() = quoted(&mut prestr(), &basestr());
                return CHAR;
            }
            b'[' => {
                // C b.c:1066-1167 — character class
                if relex_buf().is_empty() {
                    // C b.c:1067-1068: lazy first allocation (infallible)
                    let sz = *relex_bufsz();
                    relex_buf().resize(sz, 0);
                }
                let mut bp: usize = 0;
                let cflag = if base_byte(*prestr()) == b'^' {
                    // C b.c:1070-1073
                    *prestr() += 1;
                    true
                } else {
                    false
                };
                // C b.c:1232-1234: n = 5 * strlen(prestr) + 1 ("BUG: was
                // 2. what value?") — headroom for 4-byte rune copies.
                let bs = basestr();
                let p = *prestr();
                let n = 5 * (bs.len() - p.min(bs.len())) + 1;
                drop(bs);
                {
                    let mut b = relex_buf();
                    let mut bsz = relex_bufsz();
                    if !crate::run::adjbuf(&mut b, &mut bsz, n, n, Some(&mut bp), Some("relex1")) {
                        drop(b);
                        drop(bsz);
                        out_of_space_for_reg_expr();
                    }
                }
                loop {
                    // C b.c:1236-1240: a multi-byte utf-8 rune inside the
                    // class is copied into the text RAW (rlxval is set
                    // there but unused, exactly like C)
                    let (class_rune, rn) = crate::run::u8_rune(&basestr()[*prestr()..]);
                    if rn > 1 {
                        *rlxval() = class_rune;
                        relex_grow(bp, rn);
                        let from = *prestr();
                        {
                            let mut b = relex_buf();
                            for k in 0..rn {
                                // C: for (i = 0; i < n; i++) *bp++ = *prestr++
                                b[bp + k] = basestr()[from + k];
                            }
                        }
                        bp += rn;
                        *prestr() = from + rn;
                        continue;
                    }
                    let c = next_byte();
                    if c == b'\\' {
                        // C b.c:1241-1245: copy the escape RAW (decoded
                        // later by cclenter)
                        relex_grow(bp, 2);
                        relex_buf()[bp] = b'\\';
                        bp += 1;
                        let c = next_byte();
                        if c == 0 {
                            // C b.c:1243: FATAL nonterminated (with ...)
                            nonterminated_class_ellipsis();
                        }
                        relex_buf()[bp] = c;
                        bp += 1;
                    } else if c == b'[' && base_byte(*prestr()) == b':' {
                        // C b.c:1087-1118: POSIX char class names
                        let mut cc: Option<&Charclass> = None;
                        {
                            let bs = basestr();
                            let p = *prestr();
                            for cand in &CHARCLASSES {
                                let after = &bs[p + 1..];
                                if after.len() >= cand.name.len()
                                    && after[..cand.name.len()] == *cand.name
                                {
                                    cc = Some(cand);
                                    break;
                                }
                            }
                        }
                        let complete = cc.is_some_and(|cand| {
                            let bs = basestr();
                            let p = *prestr();
                            byte_at(&bs, p + 1 + cand.name.len()) == b':'
                                && byte_at(&bs, p + 2 + cand.name.len()) == b']'
                        });
                        if let (Some(cand), true) = (cc, complete) {
                            // C b.c:1094: prestr += namelen + 3
                            *prestr() += cand.name.len() + 3;
                            // C b.c:1103-1116: expand members 1..=255 (the
                            // comment notes NUL can't be represented)
                            for v in 1u16..=255 {
                                let v = v as u8;
                                let mut b = relex_buf();
                                let mut bsz = relex_bufsz();
                                if !crate::run::adjbuf(
                                    &mut b,
                                    &mut bsz,
                                    bp + 2,
                                    100,
                                    Some(&mut bp),
                                    Some("relex2"),
                                ) {
                                    drop(b);
                                    drop(bsz);
                                    out_of_space_for_reg_expr();
                                }
                                if (cand.func)(v) {
                                    if v == b'\\' {
                                        // C b.c:1108-1111: escape backslash
                                        b[bp] = b'\\';
                                        bp += 1;
                                    }
                                    b[bp] = v;
                                    bp += 1;
                                }
                            }
                        } else {
                            // C b.c:1278-1279: *bp++ = c
                            relex_grow(bp, 1);
                            relex_buf()[bp] = c;
                            bp += 1;
                        }
                    } else if c == b'[' && base_byte(*prestr()) == b'.' {
                        // C b.c:1119-1135: collating element [[.c.]]
                        *prestr() += 1;
                        let collate_char = next_byte();
                        if base_byte(*prestr()) == b'.' && base_byte(*prestr() + 1) == b']' {
                            *prestr() += 2;
                            // C b.c:1130-1134: if the class ends right
                            // after, this whole "class" is a literal char
                            if base_byte(*prestr()) == b']' {
                                *prestr() += 1;
                                *rlxval() = collate_char as i32;
                                return CHAR;
                            }
                        }
                    } else if c == b'[' && base_byte(*prestr()) == b'=' {
                        // C b.c:1136-1152: equivalence class [[=c=]]
                        *prestr() += 1;
                        let equiv_char = next_byte();
                        if base_byte(*prestr()) == b'=' && base_byte(*prestr() + 1) == b']' {
                            *prestr() += 2;
                            if base_byte(*prestr()) == b']' {
                                *prestr() += 1;
                                *rlxval() = equiv_char as i32;
                                return CHAR;
                            }
                        }
                    } else if c == 0 {
                        // C b.c:1314-1315: FATAL nonterminated (no "...")
                        nonterminated_class();
                    } else if bp == 0 {
                        // C b.c:1316-1317: 1st char is special (a leading
                        // ']' is a literal member)
                        relex_grow(bp, 1);
                        relex_buf()[bp] = c;
                        bp += 1;
                    } else if c == b']' {
                        // C b.c:1318-1324: close the class
                        relex_grow(bp, 1);
                        relex_buf()[bp] = 0;
                        bp += 1;
                        *rlxstr() = relex_buf()[..bp - 1].to_vec();
                        return if cflag { NCCL } else { CCL };
                    } else {
                        relex_grow(bp, 1);
                        relex_buf()[bp] = c;
                        bp += 1;
                    }
                }
            }
            b'{' => {
                // C b.c:1168-1237 — repetition specifier or literal {
                if !cenv::isdigit(base_byte(*prestr())) {
                    // C b.c:1176-1179: just a { char, not a repetition
                    *rlxval() = b'{' as i32;
                    return CHAR;
                }
                let mut num: i32 = 0;
                let mut n: i32 = -1;
                let mut m: i32 = -1;
                let mut commafound = false;
                let mut digitfound = false;
                // C b.c:1174-1175: startreptok = prestr - 1 (the '{')
                let startreptok = *prestr() - 1;
                loop {
                    let c = next_byte();
                    if c == b'}' {
                        if commafound {
                            if digitfound {
                                // C b.c:1183-1190: {n,m}
                                m = num;
                                if m < n {
                                    illegal_repetition();
                                }
                                if n == 0 && m == 1 {
                                    return QUEST;
                                }
                            } else if n == 0 {
                                // C b.c:1191-1196: {n,}
                                return STAR;
                            } else if n == 1 {
                                return PLUS;
                            }
                        } else if digitfound {
                            // C b.c:1197-1200: {n} same as {n,n}
                            n = num;
                            m = num;
                        } else {
                            // C b.c:1201-1204: {} — empty
                            illegal_repetition();
                        }
                        // C b.c:1449-1450: rewrite the source text.  `la`
                        // is None when C's lastatom is NULL (no atom token
                        // parsed yet since process start) — repeat's
                        // NULL-guard returns 0 first, atomlen's value is
                        // unused then, and the {...} falls through to the
                        // PLUS below (which then fails downstream as an
                        // illegal primary in the regular expression).
                        let (st, pr, la) = (*starttok(), *prestr(), *lastatom());
                        if repeat(st, pr - st, la, startreptok - la.unwrap_or(0), n, m) > 0 {
                            if n == 0 && m == 0 {
                                return ZERO;
                            }
                            // must rescan input for next token
                            continue 'rescan;
                        }
                        // C b.c:1456-1459: failed to replace: eat up the
                        // {...} characters and treat like just PLUS.  The
                        // only path that returns 0 here is repeat's
                        // atom == NULL guard (C b.c:1215-1216); every
                        // replace_repeat outcome is > 0, so this is also
                        // the route that makes a leading `{n}` (no atom)
                        // fail downstream as an illegal primary.
                        return PLUS;
                    } else if c == 0 {
                        // C b.c:1217-1219
                        nonterminated_class();
                    } else if cenv::isdigit(c) {
                        // C b.c:1463-1468: {n,m} digit accumulation; the
                        // multiply-add is wrapping like 32-bit C int
                        // overflow (UB in C; defined here) but the count
                        // ceiling FATAL below supersedes any overflow.
                        num = num.wrapping_mul(10).wrapping_add(c as i32 - b'0' as i32);
                        if num > 255 {
                            // C b.c:1465-1467: POSIX ceiling on repetition
                            // counts (Allard/Millert fix)
                            repetition_count_too_large();
                        }
                        digitfound = true;
                    } else if c == b',' {
                        // C b.c:1223-1231
                        if commafound {
                            illegal_repetition();
                        }
                        commafound = true;
                        n = num;
                        digitfound = false;
                        num = 0;
                    } else {
                        // C b.c:1232-1235
                        illegal_repetition();
                    }
                }
            }
            // C b.c:1063-1065: default — literal char
            _ => {
                *rlxval() = c as i32;
                return CHAR;
            }
        }
    }
}

/// C `FATAL("nonterminated character class %.20s...", lastre)` (b.c:1083)
/// — the class text ends right after a backslash.
fn nonterminated_class_ellipsis() -> ! {
    crate::lib::FATAL(
        b"nonterminated character class %.20s...",
        &[MsgArg::S(lastre().clone())],
    );
}

/// C `FATAL("nonterminated character class %.20s", lastre)` (b.c:1154,
/// 1218) — no "..." on these two sites.
fn nonterminated_class() -> ! {
    crate::lib::FATAL(
        b"nonterminated character class %.20s",
        &[MsgArg::S(lastre().clone())],
    );
}

/// C `FATAL("illegal repetition expression: class %.20s", lastre)`
/// (b.c:1347, 1363, 1386, 1394).
fn illegal_repetition() -> ! {
    crate::lib::FATAL(
        b"illegal repetition expression: class %.20s",
        &[MsgArg::S(lastre().clone())],
    );
}

/// C `FATAL("repetition count %.20s too large", lastre)` (b.c:1465-1467) —
/// a {n}/{n,m} bound above the POSIX ceiling 255.
fn repetition_count_too_large() -> ! {
    crate::lib::FATAL(
        b"repetition count %.20s too large",
        &[MsgArg::S(lastre().clone())],
    );
}

/// C `FATAL("out of space for reg expr %.10s...", lastre)` (b.c:1234,
/// 1266) — adjbuf-failure sites in relex.
fn out_of_space_for_reg_expr() -> ! {
    crate::lib::FATAL(
        b"out of space for reg expr %.10s...",
        &[MsgArg::S(lastre().clone())],
    );
}

// ---------------------------------------------------------------------------
// cgoto (b.c:1495-1571) — the DFA transition engine
// ---------------------------------------------------------------------------

/// C `cgoto(f, s, c)` (b.c:1495-1571): compute (and cache) the transition
/// of state `s` on rune `c`.  Returns the target state — 1 (the empty
/// position set) means "no transition".  `c == HAT` (1261) is the virtual
/// `^` character consumed exactly once at makeinit; other `c` values are
/// utf-32 runes of real input (up to 0x10FFFF and beyond).  Cache writes
/// go through `set_gototab` (sorted rows, binary-searched); C's old dense
/// `assert(c == HAT || c < NCHARS)` is commented out upstream (b.c:1500).
pub fn cgoto(f: &Dfa, s: i32, c: i32) -> i32 {
    let accept = f.borrow().accept;
    // C b.c:1501-1503: accept must index setvec (guessing here!)
    while (accept as usize) >= *maxsetvec() {
        resizesetvec();
    }
    // C b.c:1504-1506
    {
        let mut sv = setvec();
        for i in 0..=(accept as usize) {
            sv[i] = 0;
        }
    }
    *setcnt() = 0;
    // C b.c:1507: resize_state(f, s) — ensure the source row exists
    {
        let mut fi = f.borrow_mut();
        resize_state(&mut fi, s);
    }
    // C b.c:1508-1537: compute the positions of gototab[s,c] into setvec
    {
        let fi = f.borrow();
        let p = &fi.posns[s as usize];
        let cnt = p[0] as usize;
        for &pos in p.iter().skip(1).take(cnt) {
            let pos = pos as usize;
            let r = &fi.re[pos];
            let k = r.ltype;
            if k != FINAL {
                let matched = match k {
                    CHAR => {
                        // C b.c:1512: k == CHAR && c == ptoi(lval.np)
                        c == match r.lval {
                            Rval::I(v) => v,
                            Rval::R(_) => 0, // cannot happen
                        }
                    }
                    DOT => c != 0 && c != HAT,
                    ALL => c != 0,
                    EMPTYRE => c != 0,
                    CCL => match &r.lval {
                        Rval::R(s) => member(c, s),
                        Rval::I(_) => false,
                    },
                    NCCL => match &r.lval {
                        Rval::R(s) => !member(c, s) && c != 0 && c != HAT,
                        Rval::I(_) => false,
                    },
                    _ => false,
                };
                if matched {
                    let q = &r.lfollow;
                    let qcnt = q[0] as usize;
                    for &qj in q.iter().skip(1).take(qcnt) {
                        let qj = qj as usize;
                        // C b.c:1519-1527
                        if qj >= *maxsetvec() {
                            resizesetvec();
                        }
                        let mut sv = setvec();
                        let mut sc = setcnt();
                        if sv[qj] == 0 {
                            sv[qj] = 1;
                            *sc += 1;
                        }
                    }
                }
            }
        }
    }
    // C b.c:1531-1537: determine if setvec is a previous state — build
    // tmpset = [count, positions descending]
    {
        let mut ts = tmpset();
        let sc = *setcnt();
        ts[0] = sc;
        let mut j = 1usize;
        {
            let sv = setvec();
            for i in (0..=(accept as usize)).rev() {
                if sv[i] != 0 {
                    ts[j] = i as i32;
                    j += 1;
                }
            }
        }
    }
    // C b.c:1538: both rows must exist
    {
        let curstat = f.borrow().curstat;
        let mut fi = f.borrow_mut();
        resize_state(&mut fi, if curstat > s { curstat } else { s });
    }
    // C b.c:1539-1552: tmpset == previous state?
    let found = {
        let fi = f.borrow();
        let ts = tmpset();
        let k = ts[0];
        let mut i = 1;
        while i <= fi.curstat {
            let p = &fi.posns[i as usize];
            let mut same = k == p[0];
            if same {
                for j in 1..=(k as usize) {
                    if ts[j] != p[j] {
                        same = false;
                        break;
                    }
                }
            }
            if same {
                break;
            }
            i += 1;
        }
        if i <= fi.curstat { Some(i) } else { None }
    };
    if let Some(st) = found {
        // C b.c:1547-1549: cache the transition (never for HAT)
        if c != HAT {
            set_gototab(&mut f.borrow_mut(), s, c, st);
        }
        return st;
    }
    // C b.c:1554-1570: add tmpset to the current set of states
    let new_list: Vec<i32> = {
        let ts = tmpset();
        let sc = *setcnt();
        ts[..=(sc as usize)].to_vec()
    };
    let out_bit = {
        let sv = setvec();
        sv[accept as usize]
    };
    {
        let mut fi = f.borrow_mut();
        fi.curstat += 1; // C b.c:1555
        let cs = fi.curstat;
        resize_state(&mut fi, cs); // C b.c:1556
        // C b.c:1557: clear_gototab(f, f->curstat) — zero row `cs` and
        // reset inuse (replaces the pre-head loop that wrote
        // set_gototab(f, f->curstat, 0, 0) NCHARS times).  The row is
        // fresh when resize_state just grew; when headroom from an
        // earlier resize already allocated it, the clear still wipes
        // whatever the row holds (it has never been a source state, so
        // that is zeros — the C call is unconditional either way).
        clear_gototab(&mut fi, cs);
        // C b.c:1558-1561: xfree(posns[curstat]); posns[curstat] = p
        fi.posns[cs as usize] = new_list;
        // C b.c:1562-1563
        if c != HAT {
            set_gototab(&mut fi, s, c, cs);
        }
        // C b.c:1566-1569
        fi.out[cs as usize] = if out_bit != 0 { 1 } else { 0 };
        cs
    }
}

// ---------------------------------------------------------------------------
// freefa (b.c:1574-1595)
// ---------------------------------------------------------------------------

/// C `freefa(f)` (b.c:1574-1595) — free a finite automaton.
///
/// In the port every `fa` allocation is an `Rc<RefCell<DfaInner>>` whose
/// contents are owned Vecs; dropping the last reference does all of C's
/// xfree calls.  The public name is kept because the fa-cache eviction
/// path calls it (b.c:178); here it is a deliberate no-op — the caller
/// drops its cache reference, and DFAs still referenced from parse-tree
/// `Slot::Dfa`s stay alive (strictly safer than C's use-after-free, plan
/// §6.3).  At the head C frees each row's `entries` array first
/// (`for (i = 0; i < f->state_count; i++) xfree(f->gototab[i].entries);`
/// b.c:1580-1581, then `xfree(f->gototab)` b.c:1582 — the free the head
/// commit added).  The later `xfree(f->gototab)` at b.c:1593 is a no-op:
/// xfree (awk.h:40) frees then NULLs its argument, so by then the
/// pointer is already NULL and free(NULL) is legal.  All of it vanishes
/// into Vec drops here.
pub fn freefa(_f: &Dfa) {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::awfile::AwkFile;
    use std::io::Cursor;

    /// Matcher state after a call: (patbeg, patlen) offsets.
    fn last() -> (i32, i32) {
        (*patbeg(), *patlen())
    }

    /// Arm the process-global multibyte gate the way C main does
    /// (setlocale(LC_CTYPE,"") then `awk_mb_cur_max = MB_CUR_MAX`,
    /// main.c:119-121): in the C.UTF-8 test process this yields > 1, so
    /// the u8_rune/u8_nextlen decoding this module drives over pattern
    /// and data bytes behaves multibyte-aware — what these tests'
    /// C-verified expectations assume.  Without it awk_mb_cur_max stays
    /// at its C file-scope initializer 1 (single-byte-locale semantics).
    fn arm_utf8() {
        crate::types::cenv::setlocale_ctype();
        *crate::g::awk_mb_cur_max() = crate::types::cenv::mb_cur_max();
    }

    #[test]
    fn pmatch_leftmost_longest_mirrors_match_builtin() {
        // awk: match("abc123", /[0-9]+/) → RSTART 4 RLENGTH 3
        let f = makedfa(b"[0-9]+", true);
        assert_eq!(pmatch(&f, b"abc123"), 1);
        assert_eq!(last(), (3, 3));
    }

    #[test]
    fn anchored_caret_binds_at_string_start() {
        // awk: match("xabc", /^abc/) → 0 0 -1
        let f = makedfa(b"^abc", true);
        assert_eq!(pmatch(&f, b"xabc"), 0);
        assert_eq!(last(), (0, -1));
        // awk: match("abc", /^abc/) → 1 1 3
        let f = makedfa(b"^abc", true);
        assert_eq!(pmatch(&f, b"abc"), 1);
        assert_eq!(last(), (0, 3));
        // ~ (unanchored match()) also enforces ^ (t1 probe)
        let f = makedfa(b"^abc", false);
        assert_eq!(r#match(&f, b"xabc"), 0);
        assert_eq!(r#match(&f, b"abc"), 1);
    }

    #[test]
    fn dollar_matches_at_end() {
        // awk: match("abc", /abc$/) → 1 1 3
        let f = makedfa(b"abc$", true);
        assert_eq!(pmatch(&f, b"abc"), 1);
        assert_eq!(last(), (0, 3));
        // awk: match("abc", /$/) → 4 4 0 — empty match at the NUL position
        let f = makedfa(b"$", true);
        assert_eq!(pmatch(&f, b"abc"), 1);
        assert_eq!(last(), (3, 0));
        // awk: match("ab\n", /\n$/) via sub → RSTART 3 (patbeg 2, len 1)
        let f = makedfa(b"\n$", true);
        assert_eq!(pmatch(&f, b"ab\n"), 1);
        assert_eq!(last(), (2, 1));
    }

    #[test]
    fn empty_matching_patterns_report_length_zero() {
        // awk: match("", //) → 1 1 0; match("abc", //) → 1 1 0
        let f = makedfa(b"", true);
        assert_eq!(pmatch(&f, b""), 1);
        assert_eq!(last(), (0, 0));
        let f = makedfa(b"", true);
        assert_eq!(pmatch(&f, b"abc"), 1);
        assert_eq!(last(), (0, 0));
        // awk: match("abc", /()/) → 1 1 0; match("xabc", /()/) → 1 1 0
        let f = makedfa(b"()", true);
        assert_eq!(pmatch(&f, b"xabc"), 1);
        assert_eq!(last(), (0, 0));
        // awk: match("bbb", /a*/) → 1 1 0
        let f = makedfa(b"a*", true);
        assert_eq!(pmatch(&f, b"bbb"), 1);
        assert_eq!(last(), (0, 0));
        // awk: match("abc", /a*/) → 1 1 1
        let f = makedfa(b"a*", true);
        assert_eq!(pmatch(&f, b"abc"), 1);
        assert_eq!(last(), (0, 1));
        // awk: match("aaa", /a{2}/) → 1 1 2
        let f = makedfa(b"a{2}", true);
        assert_eq!(pmatch(&f, b"aaa"), 1);
        assert_eq!(last(), (0, 2));
    }

    #[test]
    fn zero_repetition_drops_the_atom() {
        // awk: match("bbb", /a{0}b/) → 1 1 1; match("ab", /a{0}b/) → 2 2 1
        let f = makedfa(b"a{0}b", true);
        assert_eq!(pmatch(&f, b"bbb"), 1);
        assert_eq!(last(), (0, 1));
        let f = makedfa(b"a{0}b", true);
        assert_eq!(pmatch(&f, b"ab"), 1);
        assert_eq!(last(), (1, 1));
        let f = makedfa(b"a{0}b", true);
        assert_eq!(pmatch(&f, b""), 0);
    }

    #[test]
    fn repetition_rewrites_lex_into_concat_chains() {
        // awk: match("aab", /a{2}b/) → 1 1 3; on "ab" → 0
        let f = makedfa(b"a{2}b", true);
        assert_eq!(pmatch(&f, b"aab"), 1);
        assert_eq!(last(), (0, 3));
        let f = makedfa(b"a{2}b", true);
        assert_eq!(pmatch(&f, b"ab"), 0);
        // awk: match("aaaaab", /a{2,5}b/) → 1 1 6; on "b" → 0
        let f = makedfa(b"a{2,5}b", true);
        assert_eq!(pmatch(&f, b"aaaaab"), 1);
        assert_eq!(last(), (0, 6));
        let f = makedfa(b"a{2,5}b", true);
        assert_eq!(pmatch(&f, b"b"), 0);
        // awk: match("aaaaab", /a{2,}b/) → 1 1 6
        let f = makedfa(b"a{2,}b", true);
        assert_eq!(pmatch(&f, b"aaaaab"), 1);
        assert_eq!(last(), (0, 6));
        // awk: match("aaaab", /a{3}b/) → 2 2 4 (leftmost)
        let f = makedfa(b"a{3}b", true);
        assert_eq!(pmatch(&f, b"aaaab"), 1);
        assert_eq!(last(), (1, 4));
        // (x){0}: group atom zero times
        let f = makedfa(b"(x){0}y", true);
        assert_eq!(pmatch(&f, b"axa"), 0);
        let f = makedfa(b"(x){0}y", true);
        assert_eq!(pmatch(&f, b"y"), 1);
        assert_eq!(last(), (0, 1));
    }

    #[test]
    fn alternation_and_groups() {
        // awk: match("ab", /a|b/) → 1 1 1; on "xb" → 2 2 1
        let f = makedfa(b"a|b", true);
        assert_eq!(pmatch(&f, b"ab"), 1);
        assert_eq!(last(), (0, 1));
        let f = makedfa(b"a|b", true);
        assert_eq!(pmatch(&f, b"xb"), 1);
        assert_eq!(last(), (1, 1));
        // (ab|cd)+ longest: match("abcd", ...) → 1 1 4
        let f = makedfa(b"(ab|cd)+", true);
        assert_eq!(pmatch(&f, b"abcd"), 1);
        assert_eq!(last(), (0, 4));
        let f = makedfa(b"(ab|cd)+$", true);
        assert_eq!(pmatch(&f, b"zzabcd"), 1);
        assert_eq!(last(), (2, 4));
    }

    #[test]
    fn escapes_classes_and_posix_classes() {
        // awk: match("a.c", /a\.c/) → 1 1 3
        let f = makedfa(b"a\\.c", true);
        assert_eq!(pmatch(&f, b"a.c"), 1);
        assert_eq!(last(), (0, 3));
        // awk: match("a\tc", /a\tc/) → 1 1 3
        let f = makedfa(b"a\\tc", true);
        assert_eq!(pmatch(&f, b"a\tc"), 1);
        assert_eq!(last(), (0, 3));
        // octal escape \101 == 'A'
        let f = makedfa(b"\\101", true);
        assert_eq!(pmatch(&f, b"A"), 1);
        // hex escape \x41 == 'A'
        let f = makedfa(b"\\x41", true);
        assert_eq!(pmatch(&f, b"A"), 1);
        // awk: match("a1b", /[[:digit:]]/) → 2 2 1
        let f = makedfa(b"[[:digit:]]", true);
        assert_eq!(pmatch(&f, b"a1b"), 1);
        assert_eq!(last(), (1, 1));
        // awk: match("aXbYc", /[[:alpha:]]/) → 1 1 1
        let f = makedfa(b"[[:alpha:]]", true);
        assert_eq!(pmatch(&f, b"aXbYc"), 1);
        assert_eq!(last(), (0, 1));
        // negated class
        let f = makedfa(b"[^0-9]+", true);
        assert_eq!(pmatch(&f, b"123abc"), 1);
        assert_eq!(last(), (3, 3));
        // range and leading-] literal: []a] matches ']' or 'a'
        let f = makedfa(b"[]a]+", true);
        assert_eq!(pmatch(&f, b"xx]a"), 1);
        assert_eq!(last(), (2, 2));
        // collating element [[.x.]] behaves like the literal char
        let f = makedfa(b"[[.x.]]", true);
        assert_eq!(pmatch(&f, b"x"), 1);
        let f = makedfa(b"[[.x.]]", true);
        assert_eq!(pmatch(&f, b"y"), 0);
        // equivalence class [[=x=]]
        let f = makedfa(b"[[=x=]]", true);
        assert_eq!(pmatch(&f, b"x"), 1);
    }

    #[test]
    fn dot_star_and_specials() {
        // unanchored `~` style: dot matches any byte except NUL
        let f = makedfa(b"a.c", false);
        assert_eq!(r#match(&f, b"xaxcx"), 1);
        let f = makedfa(b"a.c", false);
        assert_eq!(r#match(&f, b"xacx"), 0); // no char between a and c
        let f = makedfa(b"a.c", false);
        assert_eq!(r#match(&f, b"xabcx"), 1);
        // `~ /^/` matches everything (empty accept at the start state)
        let f = makedfa(b"^", false);
        assert_eq!(r#match(&f, b""), 1);
        let f = makedfa(b"^", false);
        assert_eq!(r#match(&f, b"xyz"), 1);
        // unanchored $ matches only at the end of the string
        let f = makedfa(b"c$", false);
        assert_eq!(r#match(&f, b"abcc"), 1);
        let f = makedfa(b"c$", false);
        assert_eq!(r#match(&f, b"cabc"), 1); // cabc ends with c
        let f = makedfa(b"b$", false);
        assert_eq!(r#match(&f, b"cabc"), 0); // reference: 0
    }

    #[test]
    fn nematch_requires_nonempty() {
        // nematch is used by sub/gsub/split paths (anchored dfas):
        let f = makedfa(b"b+", true);
        assert_eq!(nematch(&f, b"abbbc"), 1);
        assert_eq!(last(), (1, 3));
        // non-empty gate: an empty-capable pattern must not match empty
        let f = makedfa(b"a*", true);
        assert_eq!(nematch(&f, b"bbb"), 0);
        let f = makedfa(b"a*", true);
        assert_eq!(nematch(&f, b"aab"), 1);
        assert_eq!(last(), (0, 2));
    }

    fn cursor_file(data: &[u8]) -> AwkFile {
        AwkFile {
            w: None,
            w_err: false,
            r: Some(Box::new(Cursor::new(data.to_vec()))),
            r_err: false,
            r_eof: false,
            unget: Vec::new(),
            is_pipe: false,
            child: None,
            stdio: None,
            devnull: false,
        }
    }

    #[test]
    fn fnematch_splits_records_on_rs_regexp() {
        // awk 'BEGIN{RS="x+"}' over "abxcdxef" → records ab / cd / ef
        let rs = makedfa(b"x+", true);
        let mut inf = cursor_file(b"abxcdxef");
        let mut buf: Vec<u8> = vec![0; 8];
        let mut bufsize = 8usize;
        // record 1: "ab", match at offset 2, len 1, "cd" pushed back
        assert!(fnematch(&rs, &mut inf, &mut buf, &mut bufsize, 8));
        assert_eq!(last(), (2, 1));
        let rec1: Vec<u8> = buf[..last().0 as usize].to_vec();
        assert_eq!(rec1, b"ab");
        // record 2: "cd"
        let mut inf2_tail = Vec::new();
        let mut c = inf.getc();
        while c != -1 {
            inf2_tail.push(c as u8);
            c = inf.getc();
        }
        assert_eq!(inf2_tail, b"cdxef");
    }

    #[test]
    fn fnematch_eof_without_separator_keeps_whole_buffer() {
        let rs = makedfa(b"\n+", true);
        let mut inf = cursor_file(b"abc");
        let mut buf: Vec<u8> = vec![0; 16];
        let mut bufsize = 16usize;
        assert!(!fnematch(&rs, &mut inf, &mut buf, &mut bufsize, 16));
        assert_eq!(*patlen(), 0);
        // all input was consumed into the buffer (EOF NUL marker at end)
        assert_eq!(&buf[..4], b"abc\0");
    }

    #[test]
    fn fnematch_grows_the_buffer_via_adjbuf() {
        // 40 chars with no "z" (pattern z can never match): fnematch must
        // keep reading to EOF and grow the 4-byte buffer via adjbuf
        // (quantum 8) — C readrec semantics for an unmatched RS regexp.
        let rs = makedfa(b"z", true);
        let data: Vec<u8> = (0..40u8).map(|i| b'a' + (i % 25)).collect();
        let mut inf = cursor_file(&data);
        let mut buf: Vec<u8> = vec![0; 4];
        let mut bufsize = 4usize;
        assert!(!fnematch(&rs, &mut inf, &mut buf, &mut bufsize, 8));
        assert!(bufsize > 4, "buffer must have grown");
        assert_eq!(*patlen(), 0);
    }

    #[test]
    fn makedfa_cache_roundtrip() {
        // at RUNNING time the same (anchor, restr) is cached; the Dfa Rc
        // identity is preserved and the use stamp bumps.
        *compile_time() = CompileTime::Running;
        let f1 = makedfa(b"abc", true);
        let f2 = makedfa(b"abc", true);
        assert!(Rc::ptr_eq(&f1, &f2));
        assert_eq!(f1.borrow().use_, 2);
        let f3 = makedfa(b"abc", false);
        assert!(!Rc::ptr_eq(&f1, &f3));
        let f4 = makedfa(b"abd", true);
        assert!(!Rc::ptr_eq(&f1, &f4));
        // cache never grows past NFA entries
        for i in 0..(NFA * 2) {
            makedfa(format!("pat{}", i).as_bytes(), true);
        }
        assert_eq!(fatab().len(), NFA);
        *compile_time() = CompileTime::ErrorPrinting;
        // compile-time makedfa never consults the cache
        let g1 = makedfa(b"abc", true);
        assert!(!Rc::ptr_eq(&f1, &g1));
    }

    #[test]
    fn empty_ccl_matches_nothing_but_empty_string() {
        // a{0} rewrites the source to () plus a ZERO wrapper: the resulting
        // automaton matches the empty string, and "b" alone (no 'a').
        let f = makedfa(b"a{0}", true);
        assert_eq!(pmatch(&f, b"b"), 1);
        assert_eq!(last(), (0, 0));
    }

    // ----- the utf-8/utf-32 migration (b.c:84-112, awk.h:230 NCHARS) -----

    #[test]
    fn utf8_patterns_match_on_runes() {
        // awk C: match("aβγz", /γ/) → 3 3 1 (RSTART/RLENGTH in CHARS —
        // the conversion is run.c matchop's job).  Raw pmatch offsets are
        // BYTES: β occupies 1..3, γ 3..5.
        arm_utf8();
        let f = makedfa("γ".as_bytes(), true);
        assert_eq!(pmatch(&f, "aβγz".as_bytes()), 1);
        assert_eq!(last(), (3, 2));
        // the same pattern must not match a plain-ASCII lookalike
        let f = makedfa("γ".as_bytes(), true);
        assert_eq!(pmatch(&f, "abgz".as_bytes()), 0);
        assert_eq!(last(), (0, -1));
        // a multibyte member inside a class
        let f = makedfa("[βγ]".as_bytes(), true);
        assert_eq!(pmatch(&f, "aβγz".as_bytes()), 1);
        assert_eq!(last(), (1, 2));
        // γ must not be matched by the half-β continuation byte alone
        let f = makedfa("[β]".as_bytes(), true);
        assert_eq!(pmatch(&f, b"z\xb3z"), 0); // 0xB3 alone
        // multi-byte runes step by rune: an anchored tail pattern
        let f = makedfa("βz".as_bytes(), true);
        assert_eq!(pmatch(&f, "aβγz".as_bytes()), 0);
        let f = makedfa("γz".as_bytes(), true);
        assert_eq!(pmatch(&f, "aβγz".as_bytes()), 1);
        assert_eq!(last(), (3, 3));
    }

    #[test]
    fn unicode_escapes_in_patterns() {
        // C: match("Ωx", /\u03a9/) → 1 1 1 — \u feeds an 8-hex-digit
        // hexstr; Ω = U+03A9 = CE A9 in utf-8
        arm_utf8();
        let f = makedfa(b"\\u03a9", true);
        assert_eq!(pmatch(&f, "Ωx".as_bytes()), 1);
        assert_eq!(last(), (0, 2));
        // \u inside a class and a \u range (α-ω)
        let f = makedfa(b"[\\u03b1-\\u03c9]", true);
        assert_eq!(pmatch(&f, "β".as_bytes()), 1);
        assert_eq!(last(), (0, 2));
        let f = makedfa(b"[\\u03b1-\\u03c9]", true);
        assert_eq!(pmatch(&f, "A".as_bytes()), 0);
        // \x stays capped at 2 digits; \u may use many (value > 0xFFFF)
        let f = makedfa(b"\\u01d166", true); // U+01D166 = F0 9D 85 A6
        assert_eq!(pmatch(&f, "\u{1d166}".as_bytes()), 1);
        assert_eq!(last(), (0, 4));
    }

    #[test]
    fn empty_range_classes_mirror_c() {
        // C probe: /[z-a]/ is an EMPTY class (the C drops the endpoint and
        // the next class char overwrites the range base): it matches the
        // empty string like /()/; /[z-aq]/ == /[q]/.
        let f = makedfa(b"[z-a]", true);
        assert_eq!(pmatch(&f, b"x"), 1);
        assert_eq!(last(), (0, 0)); // empty match at 0, like /()/
        let f = makedfa(b"[z-aq]", true);
        assert_eq!(pmatch(&f, b"q"), 1);
        assert_eq!(last(), (0, 1));
        let f = makedfa(b"[z-aq]", true);
        assert_eq!(pmatch(&f, b"x"), 0);
        // [z-a]b == ()b: matches the trailing b
        let f = makedfa(b"[z-a]b", true);
        assert_eq!(pmatch(&f, b"ab"), 1);
        assert_eq!(last(), (1, 1));
        let f = makedfa(b"[z-aq]b", true);
        assert_eq!(pmatch(&f, b"xb"), 0);
    }

    #[test]
    fn first_member_int_zero_is_empty_class() {
        // C first() (b.c:530-531) tests `*(int *) right(p) == 0` — the
        // FIRST INT member of the class array (empty class = {0}); the
        // Oct-2023 fix replaced the old `*(char *)` first-BYTE read that
        // misjudged classes whose first member is a multiple of 256 (e.g.
        // Ā = U+0100) as empty.  C probes (LC_ALL=C.utf8):
        //   match("x", /[\u0100]/)  → 0 0 -1  ([\u0100] is a REAL class)
        //   match("Āx", /[\u0100]/) → 1 1 1
        // and the genuinely empty class [z-a] still matches the empty
        // string: match("x", /[z-a]/) → 1 1 0.
        arm_utf8();
        let f = makedfa("[\\u0100]".as_bytes(), true);
        assert_eq!(pmatch(&f, "x".as_bytes()), 0, "not empty: no match on x");
        assert_eq!(last(), (0, -1));
        let f = makedfa("[\\u0100]".as_bytes(), true);
        assert_eq!(pmatch(&f, "Āx".as_bytes()), 1, "the Ā member still matches");
        assert_eq!(last(), (0, 2));
        // a rune whose low byte is nonzero never read empty — unchanged
        let f = makedfa("[\\u03b3]".as_bytes(), true);
        assert_eq!(pmatch(&f, "x".as_bytes()), 0);
        assert_eq!(last(), (0, -1));
        // a genuinely empty class still reads empty (first member 0)
        let f = makedfa(b"[z-a]", true);
        assert_eq!(pmatch(&f, b"x"), 1);
        assert_eq!(last(), (0, 0));
    }

    #[test]
    fn member_stops_at_the_zero_rune() {
        // C member (b.c:586-594): while (*s) if (c == *s++) — the scan
        // stops AT a 0 member without testing it.
        assert!(member(65, &[65, 66, 0]));
        assert!(member(66, &[65, 66, 0]));
        assert!(!member(0, &[65, 66, 0]), "0 is never a member");
        assert!(!member(67, &[65, 66, 0]));
        assert!(member(0x3b3, &[0x3b1, 0x3b3, 0]));
        // members after the terminator are never seen (C's scan stops at
        // the 0 the same way)
        assert!(!member(65, &[1, 0, 65, 66]));
        assert!(member(1, &[1, 0, 65, 66]));
    }

    #[test]
    fn gototab_sparse_rows_roundtrip() {
        let f = makedfa(b"abc", true);
        // row 0 exists after mkdfa as a fresh empty row: inuse 0,
        // entries all zero, allocated == NCHARS (C resize_state calloc's
        // NCHARS gtte per new row, b.c:172-176).
        {
            let fi = f.borrow();
            let row = &fi.gototab[0];
            assert_eq!(row.inuse, 0);
            assert_eq!(row.allocated, NCHARS);
            assert_eq!(row.entries.len(), NCHARS);
            assert!(row.entries.iter().all(|e| e.ch == 0 && e.state == 0));
        }
        {
            // C Scenario A (validated against a standalone simulation of
            // the head-C functions b.c:599-695 compiled from this view,
            // /tmp/chorus/b44/gt_sim.c, output "A: allocated=1259
            // inuse=2 [0]=(41,3) [1]=(3b3,9)"): fresh row.
            let mut fi = f.borrow_mut();
            // inuse == 0 branch: entries[0] = {ch, val}
            assert_eq!(set_gototab(&mut fi, 0, 0x3b3, 7), 7);
            assert_eq!(get_gototab(&fi, 0, 0x3b3), 7);
            assert_eq!(get_gototab(&fi, 0, 0x3b2), 0, "β not cached");
            assert_eq!(get_gototab(&fi, 0, 0), 0, "no {{ch:0}} entry yet");
            // re-set of the same ch: bsearch hit updates the entry
            assert_eq!(set_gototab(&mut fi, 0, 0x3b3, 9), 9);
            assert_eq!(get_gototab(&fi, 0, 0x3b3), 9);
            // ch below the live max with no hit: fallthrough insert —
            // the pair is written at index inuse (pre-increment), inuse
            // bumps, and the qsort of the live range sorts it into place
            // (visible to get/set immediately; the Apr-22-2024 fix
            // ae724691 removed the old one-PAST-the-live-range orphan).
            assert_eq!(set_gototab(&mut fi, 0, 0x41, 3), 3);
            let row = &fi.gototab[0];
            assert_eq!(row.inuse, 2);
            assert_eq!(row.allocated, NCHARS, "no growth needed");
            // live [0..2) after the qsort: (0x41, 3) then (0x3b3, 9)
            assert_eq!((row.entries[0].ch, row.entries[0].state), (0x41, 3));
            assert_eq!((row.entries[1].ch, row.entries[1].state), (0x3b3, 9));
            // the insert is live and found by the binary search
            assert_eq!(get_gototab(&fi, 0, 0x41), 3);
            assert_eq!(get_gototab(&fi, 0, 0x3b3), 9);
            assert_eq!(get_gototab(&fi, 0, 0x3b2), 0);
            assert_eq!(get_gototab(&fi, 0, 0), 0);
        }
    }

    #[test]
    fn gototab_row_grows_beyond_nchars() {
        let f = makedfa(b"abc", true);
        let mut fi = f.borrow_mut();
        // C Scenario B (machine-verified against the standalone head-C
        // simulation /tmp/chorus/b44/gt_sim.c: ascending sets on a row
        // whose initial allocation is NCHARS (== 1259)).  Every set takes
        // the ch > entries[inuse-1].ch branch: it APPENDS entries[inuse]
        // (fix ae724691 — the old code OVERWROTE entries[inuse-1], losing
        // the previous max) and bumps inuse, so entries[k-1] == (k,1) for
        // k in 1..=1300.  The resize condition (inuse + 1 >= allocated)
        // fires once, at k = 1259, doubling 1259 → 2518.
        for k in 1..=1300 {
            assert_eq!(set_gototab(&mut fi, 0, k, 1), 1);
        }
        let row = &fi.gototab[0];
        assert_eq!(row.allocated, 2 * NCHARS, "exactly one doubling");
        assert_eq!(row.inuse, 1300);
        assert_eq!(
            (row.entries[0].ch, row.entries[0].state),
            (1, 1),
            "k=1 survives: the append no longer overwrites the live max"
        );
        assert_eq!((row.entries[1].ch, row.entries[1].state), (2, 1));
        // every entry k sits at index k-1 — including the slots around
        // the 1259→2518 doubling and the last slot of the live range
        assert_eq!((row.entries[1257].ch, row.entries[1257].state), (1258, 1));
        assert_eq!((row.entries[1258].ch, row.entries[1258].state), (1259, 1));
        assert_eq!((row.entries[1299].ch, row.entries[1299].state), (1300, 1));
        for k in 1..=1300 {
            assert_eq!(get_gototab(&fi, 0, k), 1, "k = {}", k);
        }
        assert_eq!(get_gototab(&fi, 0, 1301), 0);
    }

    #[test]
    fn fnematch_reads_multibyte_rs() {
        // RS = "γ" (CE B3) over "aγbγ".  C-verified at commit 345f907
        // (the Nov-20-2023 fnematch rewrite) via a harness built from the
        // C view objects AT THIS COMMIT that calls fnematch directly
        // (makedfa("\316\263", 1) over an fmemopen input, quantum 8;
        // rebuilt 2026-09-05 as /tmp/chorus/awkbuild-345f907/fne_harness
        // from the awkbuild-345f907 objects, run under LC_ALL=C.utf8):
        //   call 1: found=1 patbeg_off=1 patlen=2,
        //           raw buf = 61 ce b3 00 ce b3 00 00 ...
        //           (the match ends at buf+3 — pop-back NUL at 3; the
        //           refill window ahead of the match already holds the
        //           next record "bγ": the over-read ce b3 at 4..5 was
        //           pushed back, and the EOF NUL of refill #2 sits at 6)
        //   call 2: found=1 patbeg_off=1 patlen=2,
        //           raw buf = 62 ce b3 00 00 00 00 00 ...
        //   call 3: found=0 patlen=0, raw buf = 00 ce b3 00 ...
        //           (the immediate-EOF refill wrote the NUL at buf[0];
        //           patbeg keeps call 2's stale offset 1).
        // The Nov-20 rewrite drops the getrune/runedata machinery and the
        // c625b97 origin-drift: the scan now refills raw bytes, decodes
        // runes at j with u8_rune, records patbeg=i/patlen=j-i at every
        // final-state visit, and pushes back everything after
        // patbeg+patlen.  The γ match still spans its full 2 bytes
        // (patbeg = buf+1, patlen = 2), so the record prefix buf[..patbeg]
        // is the clean "a".  The CLI on the identical input
        // (`printf 'aγbγ' | awk -v RS=γ '{print NR ":[" $0 "]"}'`)
        // prints records "1:[a]\n2:[b]\n" against the C a.out at 345f907.
        arm_utf8(); // multibyte RS pattern + stream decoding (main.c:119-121)
        let rs = makedfa("γ".as_bytes(), true);
        let mut inf = cursor_file("aγbγ".as_bytes());
        let mut buf: Vec<u8> = vec![0; 16];
        let mut bufsize = 16usize;
        // record "a": patbeg 1, patlen 2 — the whole γ is consumed
        assert!(fnematch(&rs, &mut inf, &mut buf, &mut bufsize, 8));
        assert_eq!(last(), (1, 2));
        assert_eq!(&buf[..1], b"a");
        assert_eq!(&buf[1..3], "\u{3b3}".as_bytes(), "full 2-byte γ window");
        assert_eq!(buf[3], 0, "pop-back NUL terminates at patbeg+patlen");
        assert_eq!(
            &buf[4..6], "\u{3b3}".as_bytes(),
            "refill already holds the over-read second γ (pushed back)"
        );
        assert_eq!(buf[6], 0, "EOF NUL of the second refill");
        // record "b": the same shape on the second γ (the over-read bytes
        // were pushed back by call 1, so call 2 re-reads "bγ" from the
        // stream)
        assert!(fnematch(&rs, &mut inf, &mut buf, &mut bufsize, 8));
        assert_eq!(last(), (1, 2));
        assert_eq!(&buf[..1], b"b");
        assert_eq!(&buf[1..3], "\u{3b3}".as_bytes());
        assert_eq!(buf[3], 0);
        // EOF: nothing left to match — found=0, patlen 0, patbeg stale 1
        // (C sets patbeg only on the found path).  The immediate-EOF
        // refill writes a NUL at buf[0] (new design — the getrune-era
        // fnematch appended nothing at EOF and left call 2's stale 'b'
        // at buf[0]).
        assert!(!fnematch(&rs, &mut inf, &mut buf, &mut bufsize, 8));
        assert_eq!(last(), (1, 0));
        assert_eq!(buf[0], 0);
        assert_eq!(&buf[1..3], "\u{3b3}".as_bytes(), "stale window from call 2");
    }

    #[test]
    fn fnematch_multibyte_pushback_residue() {
        // The bytes fnematch over-read past a match are pushed back onto
        // the stream.  For RS = γ over "aγbγ", call 1 over-reads "bγ"
        // (the second refill ran ahead of the scan), pops it back, and
        // drains into the record window up to the match end — so a drain
        // of the stream right after the call yields exactly "bγ".
        // C-verified at 345f907: the awk CLI on
        // `printf 'aγbγ' | awk -v RS=γ ...` reads record 2 = "b" on the
        // next call (the same mechanism, exercised end-to-end).
        arm_utf8(); // multibyte RS pattern + stream decoding (main.c:119-121)
        let rs = makedfa("γ".as_bytes(), true);
        let mut inf = cursor_file("aγbγ".as_bytes());
        let mut buf: Vec<u8> = vec![0; 16];
        let mut bufsize = 16usize;
        assert!(fnematch(&rs, &mut inf, &mut buf, &mut bufsize, 8));
        assert_eq!(last(), (1, 2));
        let mut tail = Vec::new();
        let mut c = inf.getc();
        while c != -1 {
            tail.push(c as u8);
            c = inf.getc();
        }
        assert_eq!(tail, "bγ".as_bytes());
    }

    #[test]
    fn fnematch_trailing_multibyte_separator() {
        // "xγ" with RS = γ.  C-verified at commit 345f907 via the same
        // harness (rebuilt from the awkbuild-345f907 objects, run under
        // LC_ALL=C.utf8): call 1 found=1 patbeg_off=1 patlen=2,
        // raw buf = 78 ce b3 00 00 ... — the input ends right after the
        // γ, so the refill read x,γ,EOF-NUL (k=4) and the pop-back stops
        // at patbeg+patlen=3 with nothing to push; the record prefix
        // buf[..patbeg] is the clean "x".  Call 2 found=0 patlen=0 with
        // raw buf = 00 ce b3 00 ... (the EOF refill NUL at buf[0] — the
        // caller clears buf[0] to detect EOF; bare fnematch leaves the
        // stale γ window).  The CLI on the identical input prints exactly
        // "1:[x]\n" at 345f907.
        arm_utf8(); // multibyte RS pattern + stream decoding (main.c:119-121)
        let rs = makedfa("γ".as_bytes(), true);
        let mut inf = cursor_file("xγ".as_bytes());
        let mut buf: Vec<u8> = vec![0; 16];
        let mut bufsize = 16usize;
        assert!(fnematch(&rs, &mut inf, &mut buf, &mut bufsize, 8));
        assert_eq!(last(), (1, 2));
        let rec1: Vec<u8> = buf[..last().0 as usize].to_vec();
        assert_eq!(rec1, b"x");
        assert_eq!(&buf[1..3], "\u{3b3}".as_bytes());
        assert_eq!(buf[3], 0);
        assert!(!fnematch(&rs, &mut inf, &mut buf, &mut bufsize, 8));
        assert_eq!(last(), (1, 0));
        assert_eq!(buf[0], 0, "EOF refill NUL at buf[0]");
        assert_eq!(&buf[1..3], "\u{3b3}".as_bytes(), "stale γ window");
    }
}
