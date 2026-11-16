//! lex.rs — the awk program lexer (C file `lex.c`, 610 lines), ported per
//! the CHORUS plan §7.5/§7.6/§13/§14.1.
//!
//! Module map (C function → Rust item, all names kept verbatim; C line
//! numbers from the lex.c of commit 240201426090):
//!
//! | C (lex.c:line) | Rust | notes |
//! |---|---|---|
//! | `keywords[]` (46) | `const KEYWORDS` | sorted keyword table (binary-searched) |
//! | `RET` (92) | — | debug-only `tokname` print dropped (plan §16.7: dbg output not byte-compared); the `return` it performs is written out at each site |
//! | `peek` (94) | `fn peek()` | static in C → private |
//! | `gettok` (101) | `fn gettok(buf: &mut Vec<u8>, sz: &mut usize) -> i32` | static in C → private; buffer shape CONTRACT-NOTE below |
//! | `yylex` (170) | `pub fn yylex() -> i32` | token codes per crate::tables; sets `g::yylval` |
//! | `string` (373) | `pub fn string()` | `string` is not a Rust keyword; C refs from the csv-merge tree (escapes incl. the `\u` arm, lex.c:446-465) |
//! | `binsearch` (454) | `fn binsearch(w, kw) -> i32` | static in C → private |
//! | `word` (472) | `pub fn word(w: &[u8]) -> i32` | keyword lookup + VAR/IVAR/CALL/ARG/VARNF classification |
//! | `startreg` (515) | `pub fn startreg()` | |
//! | `regexpr` (520) | `pub fn regexpr() -> i32` | |
//! | `input` (561) | `pub fn input() -> i32` | yysbuf pushback → `g::lexprog` cursor → `main::pgetc`; writes the `g::ebuf_ring` |
//! | `unput` (584) | `pub fn unput(c: i32)` | pushback + `g::ebuf_backstep` (commit a212ffa4 dropped the `\n` `lineno` adjust) |
//! | `unputstr` (595) | `pub fn unputstr(s: &[u8])` | |
//!
//! Globals: `lineno`/`bracecnt`/`brackcnt`/`parencnt`/`safe`/`infunc`/
//! `yylval`/`lexprog`(+`lexprog_pos`)/`symtab`/ebuf ring live in
//! `crate::g` (plan §4); `yysbuf[100]` pushback, `sc`, `reg` and the
//! gettok token buffer are lex-private (g.rs:704-706).
//!
//! CONTRACT-NOTE (signature deltas vs C, all lex-internal):
//! * `gettok` takes `(&mut Vec<u8>, &mut usize)` for the C `char **pbuf,
//!   int *psz` pair: the Vec length mirrors the C allocated size `*psz`
//!   (invariant kept by `run::adjbuf`, b.rs:955 pattern), so the C
//!   `bp-buf >= sz` capacity tests are `bp >= *sz`.  yylex keeps the
//!   buffer as a local instead of a C function-static: every gettok call
//!   rewrites it from `buf[0]`, so no content survives across yylex
//!   calls (initial `vec![0; 5]` replaces the `malloc(5)` of lex.c:176 —
//!   the C FATAL "out of space in yylex" is unreachable in Rust).
//! * `string()`/`regexpr()` likewise use per-call buffers for the C
//!   function-statics (lex.c:375-379, 523-527); nothing reads those
//!   buffers between calls.  Their initial-malloc FATALs ("out of space
//!   for strings", "out of space for reg expr") are unreachable in Rust.
//!   At this commit (merge ddfd88a5 of mpinjr's fix-re-clobbering
//!   branch, 4236e5a "Fix regular expression clobbering in the lexer")
//!   the C `regexpr()` again hands the grammar an owned copy —
//!   `yylval.s = tostring(buf)` (lex.c:557) — reverting the 577a67cc
//!   no-copy handoff (`yylval.s = buf`) that let a later regexpr()
//!   scan clobber a still-stacked earlier pattern; the grammar actions
//!   now free the copies after makedfa (awkgram.y).  The port's token
//!   value owns the same copy semantics (the per-call buffer dies at
//!   return, so SemVal::S(tostring) is the required ownership
//!   transfer) — see `regexpr()`'s doc comment.
//! * C `*bp = 0` NUL-termination writes are guarded by a growth call
//!   when `bp` sits exactly at the buffer end (only reachable when EOF
//!   ends a scan that filled the buffer; C writes one byte past the
//!   allocation there — lex.c:174 `/* BUG: setting this small causes
//!   core dump! */`).  The C-string content is identical either way.
//! * `strtod(buf, &rem)` (lex.c:148) is implemented by the private
//!   `strtod_end` prefix scanner: the scan buffer only ever contains
//!   bytes from {digit e E . + -} (lex.c:139-141), and LC_NUMERIC is
//!   pinned to "C" (main.c:114), so the C99 decimal grammar is exact for
//!   glibc strtod on this alphabet (no hex/ws/inf/nan can reach it).
//!   The NUMBER-token validity check is `lib::is_number` exactly as C
//!   (lex.c:196).
//! * The `\x` hex escape (lex.c:420-448, Nov 23 2023 Issue #169) first
//!   peeks at the next character: if it is not a hex digit the 'x'
//!   itself is pushed back via `unput(c)` and re-read as a plain
//!   literal (`"\xG..."` → "xG...", `"\x"` → "x").  Otherwise at most
//!   TWO following hex characters are accumulated into `n` (commit
//!   5e49ea4d "Limit \x to two following characters", Dec 15 2022) and
//!   the byte is stored when at least ONE digit was consumed
//!   (`if (i)`, lex.c:445-446) — even when `n == 0`, so `"\x00"` and
//!   `"\x0<nonhex>"` store a NUL byte (truncating the literal, whose
//!   content after it is still re-read as text).  A non-hex stopper
//!   found after a digit is pushed back and re-read (`"\x1z"` → 0x01 +
//!   'z', `"\xfg"` → 0x0f + 'g'), and EOF inside the digit run emits
//!   nothing and pushes nothing back (quirks preserved exactly, see
//!   `string()`).
//! * The `\u` escape (lex.c:446-465, csv merge) accumulates up to EIGHT
//!   following hex digits into `n` (wrapping 32-bit arithmetic mirrors
//!   the C `int` overflow), then emits the utf-8 encoding of the rune
//!   via `runetochar` and ALWAYS pushes the stopping character back
//!   (`unput(c)`, lex.c:462 — unlike `\x`, a zero `n` still emits the
//!   NUL encoding and the stopper is never swallowed).  `"\u"` and
//!   `"\u0"` therefore produce an empty literal (the rune-NUL truncates
//!   it); `"\uZZ"` re-reads `Z` as literal text after the empty rune.
//! * The dead store `*bp++ = ' '; *bp++ = '\0';` (lex.c:447) is
//!   dropped: it writes into the function-static string buffer after the
//!   value was copied out (never read again; writes past the 500-byte
//!   allocation when the literal fills it).
//! * The `RET` debug print (`if (dbg) printf("lex %s\n", tokname(x))`,
//!   lex.c:92) is dropped — it needs `awkgram::tokname` (batch 5) and
//!   dbg output is out of the byte-comparison scope (plan §16.7).  The
//!   return it performs is explicit at every call site.

use crate::g::{
    bracecnt, brackcnt, ebuf_backstep, ebuf_put, infunc, lexprog, lexprog_pos, lineno, parencnt,
    safe, symtab, yylval,
};
use crate::lib::{FATAL, SYNTAX};
use crate::tables::{
    ADDEQ, AND, APPEND, ARG, ASGNOP, ASSIGN, BLTIN, BOR, BREAK, CALL, CLOSE, CONTINUE, DECR,
    DELETE, DO, ELSE, EQ, EXIT, FOR, FUNC, GE, GETLINE, GSUB, GT, IF, IN, INCR, INDEX, INDIRECT,
    IVAR, LE, LT, MATCH, MATCHFCN, MATCHOP, MODEQ, MULTEQ, NE, NEXT, NEXTFILE, NL, NOT, NOTMATCH,
    NUMBER, POWEQ, POWER, PRINT, PRINTF, REGEXPR, RETURN, SPLIT, SPRINTF, STRING, SUB, SUBEQ,
    SUBSTR, VAR, VARNF, WHILE, XBEGIN, XEND,
};
use crate::tran;
use crate::types::cenv;
use crate::types::cmsg::MsgArg;
use crate::types::{CON, Cell, DONTFREE, NUM, STR, SemVal, cstr_cmp, cstr_len};

// ---------------------------------------------------------------------------
// Keyword table (lex.c:40-90) — keep sorted: binary searched
// ---------------------------------------------------------------------------

/// C `typedef struct Keyword { const char *word; int sub; int type; }
/// Keyword` (lex.c:40-44).  `sub` is the token sub-code carried in
/// `yylval.i` (for BLTIN keywords the FLENGTH..FFLUSH function code, for
/// MATCHFCN/VARNF/… the token itself); `typ` is the token returned.
/// `typ` avoids the Rust keyword `type`.
#[derive(Clone, Copy)]
struct Keyword {
    word: &'static [u8],
    sub: i32,
    typ: i32,
}

/// C `const Keyword keywords[]` (lex.c:46-90), entries verbatim and in
/// C order (sorted by strcmp — asserted in tests).
const KEYWORDS: &[Keyword] = &[
    Keyword {
        word: b"BEGIN",
        sub: XBEGIN,
        typ: XBEGIN,
    },
    Keyword {
        word: b"END",
        sub: XEND,
        typ: XEND,
    },
    Keyword {
        word: b"NF",
        sub: VARNF,
        typ: VARNF,
    },
    Keyword {
        word: b"atan2",
        sub: crate::types::FATAN,
        typ: BLTIN,
    },
    Keyword {
        word: b"break",
        sub: BREAK,
        typ: BREAK,
    },
    Keyword {
        word: b"close",
        sub: CLOSE,
        typ: CLOSE,
    },
    Keyword {
        word: b"continue",
        sub: CONTINUE,
        typ: CONTINUE,
    },
    Keyword {
        word: b"cos",
        sub: crate::types::FCOS,
        typ: BLTIN,
    },
    Keyword {
        word: b"delete",
        sub: DELETE,
        typ: DELETE,
    },
    Keyword {
        word: b"do",
        sub: DO,
        typ: DO,
    },
    Keyword {
        word: b"else",
        sub: ELSE,
        typ: ELSE,
    },
    Keyword {
        word: b"exit",
        sub: EXIT,
        typ: EXIT,
    },
    Keyword {
        word: b"exp",
        sub: crate::types::FEXP,
        typ: BLTIN,
    },
    Keyword {
        word: b"fflush",
        sub: crate::types::FFLUSH,
        typ: BLTIN,
    },
    Keyword {
        word: b"for",
        sub: FOR,
        typ: FOR,
    },
    Keyword {
        word: b"func",
        sub: FUNC,
        typ: FUNC,
    },
    Keyword {
        word: b"function",
        sub: FUNC,
        typ: FUNC,
    },
    Keyword {
        word: b"getline",
        sub: GETLINE,
        typ: GETLINE,
    },
    Keyword {
        word: b"gsub",
        sub: GSUB,
        typ: GSUB,
    },
    Keyword {
        word: b"if",
        sub: IF,
        typ: IF,
    },
    Keyword {
        word: b"in",
        sub: IN,
        typ: IN,
    },
    Keyword {
        word: b"index",
        sub: INDEX,
        typ: INDEX,
    },
    Keyword {
        word: b"int",
        sub: crate::types::FINT,
        typ: BLTIN,
    },
    Keyword {
        word: b"length",
        sub: crate::types::FLENGTH,
        typ: BLTIN,
    },
    Keyword {
        word: b"log",
        sub: crate::types::FLOG,
        typ: BLTIN,
    },
    Keyword {
        word: b"match",
        sub: MATCHFCN,
        typ: MATCHFCN,
    },
    Keyword {
        word: b"next",
        sub: NEXT,
        typ: NEXT,
    },
    Keyword {
        word: b"nextfile",
        sub: NEXTFILE,
        typ: NEXTFILE,
    },
    Keyword {
        word: b"print",
        sub: PRINT,
        typ: PRINT,
    },
    Keyword {
        word: b"printf",
        sub: PRINTF,
        typ: PRINTF,
    },
    Keyword {
        word: b"rand",
        sub: crate::types::FRAND,
        typ: BLTIN,
    },
    Keyword {
        word: b"return",
        sub: RETURN,
        typ: RETURN,
    },
    Keyword {
        word: b"sin",
        sub: crate::types::FSIN,
        typ: BLTIN,
    },
    Keyword {
        word: b"split",
        sub: SPLIT,
        typ: SPLIT,
    },
    Keyword {
        word: b"sprintf",
        sub: SPRINTF,
        typ: SPRINTF,
    },
    Keyword {
        word: b"sqrt",
        sub: crate::types::FSQRT,
        typ: BLTIN,
    },
    Keyword {
        word: b"srand",
        sub: crate::types::FSRAND,
        typ: BLTIN,
    },
    Keyword {
        word: b"sub",
        sub: SUB,
        typ: SUB,
    },
    Keyword {
        word: b"substr",
        sub: SUBSTR,
        typ: SUBSTR,
    },
    Keyword {
        word: b"system",
        sub: crate::types::FSYSTEM,
        typ: BLTIN,
    },
    Keyword {
        word: b"tolower",
        sub: crate::types::FTOLOWER,
        typ: BLTIN,
    },
    Keyword {
        word: b"toupper",
        sub: crate::types::FTOUPPER,
        typ: BLTIN,
    },
    Keyword {
        word: b"while",
        sub: WHILE,
        typ: WHILE,
    },
];

// ---------------------------------------------------------------------------
// lex-private module state (plan §4 owner column: g.rs:704-706)
// ---------------------------------------------------------------------------

/// lex-local global idiom: like `crate::awk_global!` but generates a
/// private accessor fn (the C file/function-scope state of lex.c stays
/// module-private).
macro_rules! lstatic {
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

// C `bool sc = false; bool reg = false;` (lex.c:167-168) — lexer mode
// flags: sc means "return a } right now" (set by the `}` case of yylex,
// which itself returns ';'), reg means "return a REGEXPR now" (set by
// awkgram.y's `startreg()` action).
lstatic!(SC_TLS, sc: bool = false);
lstatic!(REG_TLS, reg: bool = false);

// C `char yysbuf[100]; char *yysptr = yysbuf;` (lex.c:557-558) — the
// pushback stack consulted first by input().  Stored bytes are the
// lexical characters 0..=255; `Vec` capacity is capped at YYSBUF_SIZE by
// unput (C FATALs "pushed back too much" when full, lex.c:588-589).
const YYSBUF_SIZE: usize = 100;
lstatic!(YYSBUF_TLS, yysbuf: Vec<u8> = Vec::new());

// ---------------------------------------------------------------------------
// Low-level lexical stuff (lex.c:553-601)
// ---------------------------------------------------------------------------

/// C `int input(void)` (lex.c:561-582): get the next lexical input
/// character: 0..=255, or 0 at EOF.  Source order: the yysbuf pushback
/// stack, else the inline `'program'` text (`g::lexprog` cursor, see the
/// accessor docs), else `main::pgetc()` (`-f` files).  Every returned
/// character (EOF already mapped to 0) is stored in the g::ebuf_ring
/// error-context ring with the C wrap/advance rules (g.rs `ebuf_put`).
pub fn input() -> i32 {
    let c: i32 = if !yysbuf().is_empty() {
        yysbuf().pop().unwrap() as i32 // C: c = (uschar)*--yysptr (lex.c:566-567)
    } else if lexprog().is_some() {
        // C lex.c:568-571: awk '...' — read the byte at the cursor and
        // advance past it while it is non-NUL (the cursor discipline is
        // documented on g::lexprog).
        let byte = {
            let p = lexprog();
            let pos = *lexprog_pos();
            match p.as_deref() {
                Some(s) if pos < s.len() => s[pos],
                _ => 0,
            }
        };
        if byte != 0 {
            *lexprog_pos() += 1; // C: lexprog++ only past non-NUL
        }
        byte as i32
    } else {
        crate::main::pgetc() // C lex.c:572: awk -f ...
    };
    // C lex.c:573-574: pgetc() returns EOF (-1) at end of all -f files.
    let c = if c == -1 { 0 } else { c };
    // C lex.c:575-580: ring store with wrap; NULs overwrite but do not
    // advance (EbufRing::put, g.rs).
    ebuf_put(c as u8);
    c
}

/// C `void unput(int c)` (lex.c:615-622): put one lexical character back
/// on the input (yysbuf pushback, LIFO) and step the ebuf ring cursor
/// back one slot.  `lineno` is NOT touched: commit a212ffa4 removed the
/// old `if (c == '\n') lineno--` (lex.c:586-587 in this module's baseline
/// C, 240201426090 — lex.c:622-623 at the C parent 91f35d2) together
/// with yylex's compensating increment in the `#` case, so a pushed-back
/// newline is counted exactly once — by the `case '\n'` NL token when it
/// is re-read.
pub fn unput(c: i32) {
    // C lex.c:617-618: yysptr >= yysbuf + sizeof(yysbuf) → FATAL with the
    // pushed-back bytes as the %.20s argument (content up to the first
    // NUL, C-string semantics).
    if yysbuf().len() >= YYSBUF_SIZE {
        let text = {
            let sb = yysbuf();
            sb[..cstr_len(&sb)].to_vec()
        };
        FATAL(b"pushed back too much: %.20s...", &[MsgArg::S(text)]);
    } else {
        yysbuf().push(c as u8); // C: *yysptr++ = c (lex.c:619)
    }
    // C lex.c:620-621: if (--ep < ebuf) ep = ebuf + sizeof(ebuf) - 1.
    ebuf_backstep();
}

/// C `void unputstr(const char *s)` (lex.c:595-601): push a whole
/// C-string back, last character first (so it is re-read in order).
pub fn unputstr(s: &[u8]) {
    // C: for (i = strlen(s)-1; i >= 0; i--) unput(s[i]);  (lex.c:599-600)
    for i in (0..cstr_len(s)).rev() {
        unput(s[i] as i32);
    }
}

// ---------------------------------------------------------------------------
// Token scanner (lex.c:94-162)
// ---------------------------------------------------------------------------

/// C `static int peek(void)` (lex.c:94-99): look at the next input
/// character without consuming it.
fn peek() -> i32 {
    let c = input();
    unput(c);
    c
}

/// C `static int gettok(char **pbuf, int *psz)` (lex.c:101-162): read
/// one input token into `buf` and classify it.  Returns 0 at EOF, `'a'`
/// for a name, `'0'` for a number, and the character itself (0..=255)
/// for any other single-char token.  On return the token text is the
/// NUL-terminated C string at `buf[0..]` (read via `cstr_len`).
///
/// `buf.len() == *sz` mirrors the C allocated size, kept in sync by
/// `run::adjbuf`; `bp` (the C `char *bp`) is a plain index — stable
/// across resizes.
fn gettok(buf: &mut Vec<u8>, sz: &mut usize) -> i32 {
    let c = input(); // C lex.c:108
    if c == 0 {
        return 0; // C lex.c:109-110
    }
    // C lex.c:111-112: buf[0] = c; buf[1] = 0; (capacity >= 5 always)
    buf[0] = c as u8;
    buf[1] = 0;
    if !cenv::isalnum(c as u8) && c != b'.' as i32 && c != b'_' as i32 {
        return c; // C lex.c:113-114
    }
    let mut bp: usize = 1; // C: bp = buf; *bp++ = c (lex.c:116)

    if cenv::isalpha(c as u8) || c == b'_' as i32 {
        // C lex.c:117-131 — it's a varname
        loop {
            let c = input();
            if c == 0 {
                break;
            }
            if bp >= *sz {
                // C lex.c:120-121.  adjbuf cannot return false here (the
                // run.rs port FATALs "out of memory in gettok" itself),
                // so this FATAL is unreachable; kept for catalog parity.
                if !crate::run::adjbuf(buf, sz, bp + 2, 100, None, Some("gettok")) {
                    let text = buf[..cstr_len(buf)].to_vec();
                    FATAL(b"out of space for name %.10s...", &[MsgArg::S(text)]);
                }
            }
            if cenv::isalnum(c as u8) || c == b'_' as i32 {
                buf[bp] = c as u8; // C: *bp++ = c (lex.c:122-123)
                bp += 1;
            } else {
                // C lex.c:124-127: *bp = 0; unput(c); break;
                buf[bp] = 0;
                unput(c);
                break;
            }
        }
        // C lex.c:130: *bp = 0.  When EOF ends the scan exactly at the
        // buffer end C writes one byte past the allocation (lex.c:174
        // BUG comment); grow first so the NUL always lands in bounds —
        // the C-string view is identical.
        if bp >= buf.len() {
            crate::run::adjbuf(buf, sz, bp + 1, 100, None, Some("gettok"));
        }
        buf[bp] = 0;
        return b'a' as i32; // C: retc = 'a' (lex.c:131)
    }

    // C lex.c:132-158 — "maybe it's a number, but could be ."
    loop {
        let c = input();
        if c == 0 {
            break;
        }
        if bp >= *sz {
            // C lex.c:137-138; unreachable FATAL, see the name branch.
            if !crate::run::adjbuf(buf, sz, bp + 2, 100, None, Some("gettok")) {
                let text = buf[..cstr_len(buf)].to_vec();
                FATAL(b"out of space for number %.10s...", &[MsgArg::S(text)]);
            }
        }
        if cenv::isdigit(c as u8)
            || c == b'e' as i32
            || c == b'E' as i32
            || c == b'.' as i32
            || c == b'+' as i32
            || c == b'-' as i32
        {
            buf[bp] = c as u8; // C lex.c:139-141: *bp++ = c
            bp += 1;
        } else {
            unput(c); // C lex.c:142-144
            break;
        }
    }
    if bp >= buf.len() {
        crate::run::adjbuf(buf, sz, bp + 1, 100, None, Some("gettok"));
    }
    buf[bp] = 0; // C lex.c:147: *bp = 0

    // C lex.c:148: strtod(buf, &rem) — find the end of the numeric part.
    let rem = strtod_end(&buf[..bp]);
    if rem == 0 {
        // C lex.c:149-152: it wasn't a valid number at all (only
        // reachable when buf[0] == '.' with no digits anywhere) —
        // return one character as its own token.  Note the read-ahead
        // bytes are clobbered by buf[1] = 0 before the unputstr(rem+1),
        // which therefore pushes nothing back (strlen(buf+1) == 0) —
        // C drops them, and so do we.
        buf[1] = 0;
        return buf[0] as i32; // C: retc = (uschar)buf[0]
    }
    // C lex.c:153-157: some prefix was a number.
    unputstr(&buf[rem..bp]); // C: unputstr(rem)
    buf[rem] = 0; // C: rem[0] = 0 — truncate buf after the number part
    b'0' as i32 // C: retc = '0' (lex.c:156)
}

/// End offset of the longest C99-decimal prefix of `buf`, or 0 when the
/// buffer does not begin with a number (C `strtod(buf, &rem)` with
/// `rem == buf`).  Exact for glibc strtod on the gettok scan alphabet
/// {digit e E . + -}: no whitespace, hex (`0x` needs `x`), `inf`/`nan`
/// or locale decimal points can appear in `buf` (LC_NUMERIC is "C").
fn strtod_end(buf: &[u8]) -> usize {
    // subject: digits [. digits] | . digits, then e|E [+|-] digits.
    let mut i = 0;
    let mut ndigits = 0;
    while i < buf.len() && buf[i].is_ascii_digit() {
        i += 1;
        ndigits += 1;
    }
    if i < buf.len() && buf[i] == b'.' {
        i += 1;
        while i < buf.len() && buf[i].is_ascii_digit() {
            i += 1;
            ndigits += 1;
        }
    }
    if ndigits == 0 {
        return 0; // no conversion (e.g. "..", ".e5"); C: rem == buf
    }
    if i < buf.len() && (buf[i] == b'e' || buf[i] == b'E') {
        // an exponent is only consumed when it has at least one digit
        let mut j = i + 1;
        if j < buf.len() && (buf[j] == b'+' || buf[j] == b'-') {
            j += 1;
        }
        let mut edigits = 0;
        while j < buf.len() && buf[j].is_ascii_digit() {
            j += 1;
            edigits += 1;
        }
        if edigits > 0 {
            i = j;
        }
    }
    i
}

// ---------------------------------------------------------------------------
// yylex — the token state machine (lex.c:170-369)
// ---------------------------------------------------------------------------

/// C `int yylex(void)` (lex.c:170-369): return the next token — 0 at
/// EOF, ASCII single-char tokens as their byte value, multi-char tokens
/// as the crate::tables codes (258..352).  Sets the global `g::yylval`
/// exactly where lex.c does:
///   NUMBER/STRING/VAR/IVAR/VARNF/CALL → SemVal::Cp(symtab cell);
///   ARG/BLTIN/MATCHOP/rel-op/assign-op/incr-decr tokens → SemVal::I;
///   REGEXPR → SemVal::S(pattern bytes).
/// `sc`/`reg` mode flags are consumed first (lex.c:178-185).
pub fn yylex() -> i32 {
    if *sc() {
        // C lex.c:178-181: sc = false; RET('}')
        *sc() = false;
        return b'}' as i32;
    }
    if *reg() {
        // C lex.c:182-185: reg = false; return regexpr()
        *reg() = false;
        return regexpr();
    }
    // C lex.c:173-177: static buf (malloc(bufsize)) — per-call local;
    // initial capacity 5, grown by gettok through run::adjbuf.  The
    // malloc-failure FATAL "out of space in yylex" is unreachable.
    let mut buf: Vec<u8> = vec![0; 5];
    let mut bufsize: usize = 5;
    loop {
        let c = gettok(&mut buf, &mut bufsize);
        if c == 0 {
            return 0; // C lex.c:188-189
        }
        if cenv::isalpha(c as u8) || c == b'_' as i32 {
            // C lex.c:190-191: word(buf)
            let w = buf[..cstr_len(&buf)].to_vec();
            return word(&w);
        }
        if cenv::isdigit(c as u8) {
            // C lex.c:192-203: a number token; cp = tostring(buf), then
            // setsymtab(buf, cp, result, CON|NUM|STR, symtab) per the
            // is_number() outcome.
            let cp = tran::tostring(&buf[..cstr_len(&buf)]);
            let mut result: f64 = 0.0;
            let cell = if crate::lib::is_number(&cp, &mut result) {
                intern(&cp, &cp, result, CON | NUM)
            } else {
                intern(&cp, &cp, 0.0, STR)
            };
            *yylval() = SemVal::Cp(cell);
            return NUMBER;
        }

        // C lex.c:205: yylval.i = c
        *yylval() = SemVal::I(c);
        match c as u8 {
            b'\n' => {
                // C lex.c:207-209: {EOL}
                *lineno() += 1;
                return NL;
            }
            // C lex.c:210-213: '\r' (assume \n is coming), ' ', '\t' —
            // whitespace: loop for the next token
            b'\r' | b' ' | b'\t' => {}
            b'#' => {
                // C lex.c:214-218: #.* strip comments — swallow up to
                // (and including) the '\n' / EOF and push the terminator
                // back; the re-read '\n' is then counted by the NL case
                // above.  Commit a212ffa4 removed the old lineno++
                // "hack" here (it had compensated for unput's former
                // '\n' decrement).
                let mut c = input();
                while c != b'\n' as i32 && c != 0 {
                    c = input();
                }
                unput(c);
            }
            b';' => return b';' as i32, // C lex.c:224-225
            b'\\' => {
                // C lex.c:226-236: backslash-newline continuation
                if peek() == b'\n' as i32 {
                    input();
                    *lineno() += 1;
                } else if peek() == b'\r' as i32 {
                    input();
                    input(); // the assumed \n
                    *lineno() += 1;
                } else {
                    return b'\\' as i32; // C: RET(c)
                }
            }
            b'&' => {
                // C lex.c:237-241
                if peek() == b'&' as i32 {
                    input();
                    return AND;
                }
                return b'&' as i32;
            }
            b'|' => {
                // C lex.c:242-246
                if peek() == b'|' as i32 {
                    input();
                    return BOR;
                }
                return b'|' as i32;
            }
            b'!' => {
                // C lex.c:247-253
                if peek() == b'=' as i32 {
                    input();
                    *yylval() = SemVal::I(NE);
                    return NE;
                }
                if peek() == b'~' as i32 {
                    input();
                    *yylval() = SemVal::I(NOTMATCH);
                    return MATCHOP;
                }
                return NOT;
            }
            b'~' => {
                // C lex.c:254-256
                *yylval() = SemVal::I(MATCH);
                return MATCHOP;
            }
            b'<' => {
                // C lex.c:257-262
                if peek() == b'=' as i32 {
                    input();
                    *yylval() = SemVal::I(LE);
                    return LE;
                }
                *yylval() = SemVal::I(LT);
                return LT;
            }
            b'=' => {
                // C lex.c:263-268
                if peek() == b'=' as i32 {
                    input();
                    *yylval() = SemVal::I(EQ);
                    return EQ;
                }
                *yylval() = SemVal::I(ASSIGN);
                return ASGNOP;
            }
            b'>' => {
                // C lex.c:269-276
                if peek() == b'=' as i32 {
                    input();
                    *yylval() = SemVal::I(GE);
                    return GE;
                }
                if peek() == b'>' as i32 {
                    input();
                    *yylval() = SemVal::I(APPEND);
                    return APPEND;
                }
                *yylval() = SemVal::I(GT);
                return GT;
            }
            b'+' => {
                // C lex.c:277-283
                if peek() == b'+' as i32 {
                    input();
                    *yylval() = SemVal::I(INCR);
                    return INCR;
                }
                if peek() == b'=' as i32 {
                    input();
                    *yylval() = SemVal::I(ADDEQ);
                    return ASGNOP;
                }
                return b'+' as i32;
            }
            b'-' => {
                // C lex.c:284-290
                if peek() == b'-' as i32 {
                    input();
                    *yylval() = SemVal::I(DECR);
                    return DECR;
                }
                if peek() == b'=' as i32 {
                    input();
                    *yylval() = SemVal::I(SUBEQ);
                    return ASGNOP;
                }
                return b'-' as i32;
            }
            b'*' => {
                // C lex.c:291-302: *= ; ** or **= ; *
                if peek() == b'=' as i32 {
                    input();
                    *yylval() = SemVal::I(MULTEQ);
                    return ASGNOP;
                }
                if peek() == b'*' as i32 {
                    input(); // eat 2nd *
                    if peek() == b'=' as i32 {
                        input();
                        *yylval() = SemVal::I(POWEQ);
                        return ASGNOP;
                    }
                    return POWER;
                }
                return b'*' as i32;
            }
            b'/' => return b'/' as i32, // C lex.c:303-304
            b'%' => {
                // C lex.c:305-309
                if peek() == b'=' as i32 {
                    input();
                    *yylval() = SemVal::I(MODEQ);
                    return ASGNOP;
                }
                return b'%' as i32;
            }
            b'^' => {
                // C lex.c:310-314
                if peek() == b'=' as i32 {
                    input();
                    *yylval() = SemVal::I(POWEQ);
                    return ASGNOP;
                }
                return POWER;
            }
            b'$' => {
                // C lex.c:316-337: field reference / indirect
                let c = gettok(&mut buf, &mut bufsize);
                if cenv::isalpha(c as u8) {
                    // C lex.c:319-330 — the token is a name in buf
                    if buf[..cstr_len(&buf)] == *b"NF" {
                        // C lex.c:320-323: "$NF" — very special
                        unputstr(b"(NF)");
                        return INDIRECT;
                    }
                    let c = peek();
                    if c == b'(' as i32
                        || c == b'[' as i32
                        || (*infunc() && crate::parse::isarg(&buf[..cstr_len(&buf)]) >= 0)
                    {
                        // C lex.c:325-328: $(expr) style — re-lex the name
                        unputstr(&buf[..cstr_len(&buf)]);
                        return INDIRECT;
                    }
                    // C lex.c:329-330: yylval.cp = setsymtab(buf, "", 0.0,
                    // STR|NUM, symtab); RET(IVAR)
                    let w = buf[..cstr_len(&buf)].to_vec();
                    let cp = intern(&w, b"", 0.0, STR | NUM);
                    *yylval() = SemVal::Cp(cp);
                    return IVAR;
                }
                if c == 0 {
                    // C lex.c:331-333
                    SYNTAX(b"unexpected end of input after $", &[]);
                    return b';' as i32;
                }
                // C lex.c:334-337: a number or other char after $ —
                // push it back and return INDIRECT ($<expr>)
                unputstr(&buf[..cstr_len(&buf)]);
                return INDIRECT;
            }
            b'}' => {
                // C lex.c:339-343: return ';' now, '}' on the next call
                *bracecnt() -= 1;
                if *bracecnt() < 0 {
                    SYNTAX(b"extra }", &[]);
                }
                *sc() = true;
                return b';' as i32;
            }
            b']' => {
                // C lex.c:344-347
                *brackcnt() -= 1;
                if *brackcnt() < 0 {
                    SYNTAX(b"extra ]", &[]);
                }
                return b']' as i32;
            }
            b')' => {
                // C lex.c:348-351
                *parencnt() -= 1;
                if *parencnt() < 0 {
                    SYNTAX(b"extra )", &[]);
                }
                return b')' as i32;
            }
            b'{' => {
                *bracecnt() += 1; // C lex.c:352-354
                return b'{' as i32;
            }
            b'[' => {
                *brackcnt() += 1; // C lex.c:355-357
                return b'[' as i32;
            }
            b'(' => {
                *parencnt() += 1; // C lex.c:358-360
                return b'(' as i32;
            }
            b'"' => return string(), // C lex.c:362-363
            _ => return c,           // C lex.c:365-366: RET(c)
        }
    }
}

// ---------------------------------------------------------------------------
// String literal scanner (lex.c:373-483)
// ---------------------------------------------------------------------------

/// C `int string(void)` (lex.c:373-483): scan a `"..."` string literal
/// (entered with the opening quote already consumed), processing the
/// backslash escapes.  The literal text (name and value) is interned in
/// the symbol table as a CON|STR|DONTFREE cell and returned as the
/// STRING token via `g::yylval` (SemVal::Cp).
pub fn string() -> i32 {
    let mut buf: Vec<u8> = vec![0; 500]; // C: static buf = malloc(500) (lex.c:375-379)
    let mut bufsz: usize = 500; // C: static bufsz = 500
    let mut bp: usize = 0; // C: char *bp
    // C lex.c:380: for (bp = buf; (c = input()) != '"'; )
    loop {
        let c = input();
        if c == b'"' as i32 {
            break;
        }
        // C lex.c:381-382 — adjbuf cannot return false here (run.rs
        // FATALs "out of memory in string" first); unreachable FATAL
        // kept for catalog parity.
        if !crate::run::adjbuf(&mut buf, &mut bufsz, bp + 2, 500, None, Some("string")) {
            let text = buf[..cstr_len(&buf)].to_vec();
            FATAL(b"out of space for string %.10s...", &[MsgArg::S(text)]);
        }
        match c as u8 {
            // C lex.c:384-392: newline / CR / EOF inside a literal
            b'\n' | b'\r' | 0 => {
                buf[bp] = 0; // C: *bp = '\0'
                SYNTAX(
                    b"non-terminated string %.10s...",
                    &[MsgArg::S(buf[..cstr_len(&buf)].to_vec())],
                );
                if c == 0 {
                    FATAL(b"giving up", &[]); // C lex.c:389-390: hopeless
                } else {
                    // C lex.c:391: lineno++ and keep scanning (the
                    // newline itself is not part of the value)
                    *lineno() += 1;
                }
            }
            b'\\' => {
                let c = input(); // C lex.c:394: c = input()
                match c as u8 {
                    b'\n' => {} // C lex.c:396: backslash-newline: no content
                    b'"' => {
                        buf[bp] = b'"';
                        bp += 1;
                    }
                    b'n' => {
                        buf[bp] = b'\n';
                        bp += 1;
                    }
                    b't' => {
                        buf[bp] = b'\t';
                        bp += 1;
                    }
                    b'f' => {
                        buf[bp] = 0x0c; // \f
                        bp += 1;
                    }
                    b'r' => {
                        buf[bp] = b'\r';
                        bp += 1;
                    }
                    b'b' => {
                        buf[bp] = 0x08; // \b
                        bp += 1;
                    }
                    b'v' => {
                        buf[bp] = 0x0b; // \v
                        bp += 1;
                    }
                    b'a' => {
                        buf[bp] = 0x07; // \a
                        bp += 1;
                    }
                    b'\\' => {
                        buf[bp] = b'\\';
                        bp += 1;
                    }
                    // C lex.c:407-416: octal \d \dd \ddd (up to 3 digits,
                    // 0..=7; the C `int n` is truncated to a byte)
                    b'0'..=b'7' => {
                        let mut n = c - b'0' as i32; // lex.c:409: n = c - '0'
                        if peek() >= b'0' as i32 && peek() < b'8' as i32 {
                            n = 8 * n + input() - b'0' as i32;
                            if peek() >= b'0' as i32 && peek() < b'8' as i32 {
                                n = 8 * n + input() - b'0' as i32;
                            }
                        }
                        buf[bp] = n as u8; // C: *bp++ = n (low byte)
                        bp += 1;
                    }
                    // C lex.c:420-448 (Nov 23 2023, Issue #169): hex
                    // \x0-9a-fA-F — at most TWO following hex characters
                    // (commit 5e49ea4d "Limit \x to two following
                    // characters", Dec 15 2022: internal consistency
                    // with the regex scanner and with gawk).  The
                    // characters are accumulated case-insensitively
                    // into n (isxdigit + tolower + isdigit, lex.c:433-439).
                    // Issue-#169 semantics: if the character after \x is
                    // NOT a hex digit (peek, lex.c:424-427), the 'x'
                    // itself is pushed back (unput(c)) and re-read by
                    // the outer loop as a plain literal — "\xG..." yields
                    // "xG..." and "\x\"" yields "x" (before, the 'x' was
                    // silently dropped).  Otherwise the scan consumes up
                    // to two hex digits; the byte is emitted iff at least
                    // ONE digit was consumed (if (i), lex.c:445-446) — so
                    // "\x00" and "\x0<nonhex>" store a NUL byte (which
                    // truncates the literal) — and a non-hex stopper read
                    // after a digit is pushed back (unput(c), lex.c:441)
                    // and re-read as literal text: "\x1z" → 0x01 + 'z',
                    // "\xfg" → 0x0f + 'g', "\xF\"" no longer swallows the
                    // closing quote.  EOF (c == 0, lex.c:431-432) breaks
                    // with i unchanged: nothing emitted, nothing pushed
                    // back.  n ≤ 0xff (two digits max), so the C
                    // `*bp++ = n` int→char store is lossless.
                    b'x' => {
                        if !cenv::isxdigit(peek() as u8) {
                            // C lex.c:424-427: the char after \x is not a
                            // hex digit → push the 'x' itself back.  The
                            // C `break` exits the escape switch and the
                            // outer loop re-reads the pushed-back 'x' as
                            // a plain character; falling off this arm
                            // does the same.
                            unput(c);
                        } else {
                            let mut n: i32 = 0;
                            // C: shared outer int c — assigned by input()
                            // before every read; never read after the loop
                            let mut c: i32;
                            let mut i: i32 = 0; // C lex.c:429: for (i = 0; i < 2; i++)
                            while i < 2 {
                                // C lex.c:429-444
                                c = input();
                                if c == 0 {
                                    break; // EOF: i unchanged, nothing pushed back
                                }
                                if cenv::isxdigit(c as u8) {
                                    c = cenv::tolower(c as u8) as i32; // C lex.c:434
                                    n *= 16;
                                    if cenv::isdigit(c as u8) {
                                        n += c - b'0' as i32; // C lex.c:436-437
                                    } else {
                                        n += 10 + (c - b'a' as i32); // C lex.c:438-439 (c is a..f after tolower)
                                    }
                                    i += 1; // C for-increment (lex.c:429)
                                } else {
                                    unput(c); // C lex.c:441: push the non-hex stopper back
                                    break;
                                }
                            }
                            if i != 0 {
                                buf[bp] = n as u8; // C lex.c:445-446: *bp++ = n (≥ 1 digit read)
                                bp += 1;
                            }
                        }
                    }
                    // C lex.c:446-465: utf \u0-9a-fA-F (up to EIGHT hex
                    // digits) → one UTF-8 code point, emitted via
                    // runetochar (lex.c:463: bp += runetochar(bp, n)).
                    // Quirks vs the \x arm: the digit scan is stopped by
                    // a non-hex byte (or EOF = 0) and that byte is ALWAYS
                    // pushed back (lex.c:462) — even when it ended the
                    // scan after a full run of digits, and even when n is
                    // 0 (the "\u" case emits the rune 0's NUL, which then
                    // truncates the literal, and re-reads the stopper).
                    // `c` is lowercased in place before the accumulation,
                    // so on an 8-digit full run the pushed-back stopper
                    // is the *lowercased* last digit (probe-verified:
                    // "\uFFFFFFFF" → byte 0xFF + literal 'f').
                    b'u' => {
                        let mut n: i32 = 0;
                        let mut c: i32 = 0;
                        for _i in 0..8 {
                            // C lex.c:451-453
                            c = input();
                            if !cenv::isxdigit(c as u8) || c == 0 {
                                break;
                            }
                            c = cenv::tolower(c as u8) as i32; // C lex.c:455
                            // C lex.c:456-460: n = 16*n + digit.  Eight
                            // hex digits can exceed INT_MAX (C UB); the
                            // b.rs hexstr precedent mirrors C `int`
                            // accumulation with wrapping arithmetic.
                            n = n.wrapping_mul(16);
                            if cenv::isdigit(c as u8) {
                                n = n.wrapping_add(c - b'0' as i32);
                            } else {
                                n = n.wrapping_add(10 + (c - b'a' as i32));
                            }
                        }
                        unput(c); // C lex.c:462: always push the stopper back
                        let rune = crate::run::runetochar(n);
                        // C lex.c:463: bp += runetochar(bp, n) — a rune is
                        // up to 4 bytes but the outer loop only guarantees
                        // bp+2 headroom (C overruns its buffer at the
                        // boundary); grow explicitly, then append.
                        if bp + rune.len() + 1 > buf.len() {
                            crate::run::adjbuf(
                                &mut buf,
                                &mut bufsz,
                                bp + rune.len() + 1,
                                500,
                                None,
                                Some("string"),
                            );
                        }
                        buf[bp..bp + rune.len()].copy_from_slice(&rune);
                        bp += rune.len();
                    }
                    _ => {
                        buf[bp] = c as u8; // C lex.c:435-437: default
                        bp += 1;
                    }
                }
            }
            _ => {
                buf[bp] = c as u8; // C lex.c:440-442: default
                bp += 1;
            }
        }
    }
    if bp >= buf.len() {
        crate::run::adjbuf(&mut buf, &mut bufsz, bp + 1, 500, None, Some("string"));
    }
    buf[bp] = 0; // C lex.c:445: *bp = 0
    // C lex.c:446-448: s = tostring(buf); *bp++ = ' '; *bp++ = '\0';
    // yylval.cp = setsymtab(buf, s, 0.0, CON|STR|DONTFREE, symtab)
    // — the interning KEY is the content plus a trailing space (so a
    // constant "a" never collides with a variable named a), the VALUE is
    // the bare content.
    let text = buf[..cstr_len(&buf)].to_vec();
    let mut key = text.clone();
    key.push(b' ');
    let cp = intern(&key, &text, 0.0, CON | STR | DONTFREE);
    *yylval() = SemVal::Cp(cp);
    STRING // C: RET(STRING) (lex.c:450)
}

// ---------------------------------------------------------------------------
// keyword lookup (lex.c:454-513)
// ---------------------------------------------------------------------------

/// C `static int binsearch(char *w, const Keyword *kp, int n)`
/// (lex.c:454-470): strcmp binary search over the sorted keyword table;
/// returns the index or -1.
fn binsearch(w: &[u8], kw: &[Keyword]) -> i32 {
    let mut low: i32 = 0;
    let mut high: i32 = kw.len() as i32 - 1;
    while low <= high {
        let mid = (low + high) / 2;
        let cond = cstr_cmp(w, kw[mid as usize].word); // C: strcmp(w, kp[mid].word)
        if cond < 0 {
            high = mid - 1;
        } else if cond > 0 {
            low = mid + 1;
        } else {
            return mid;
        }
    }
    -1
}

/// C `int word(char *w)` (lex.c:472-513): classify an identifier.  Hits
/// in the keyword table return the table token (with legality SYNTAX
/// checks for system/func/return); other names become ARG (a function
/// parameter, inside a definition) or a symtab cell returned as CALL
/// (followed by `(`) or VAR.
pub fn word(w: &[u8]) -> i32 {
    let n = binsearch(w, KEYWORDS); // C lex.c:477
    if n != -1 {
        // C lex.c:478-500: found in table
        let kp = &KEYWORDS[n as usize];
        *yylval() = SemVal::I(kp.sub); // C lex.c:480: yylval.i = kp->sub
        match kp.typ {
            BLTIN => {
                if kp.sub == crate::types::FSYSTEM && *safe() {
                    SYNTAX(b"system is unsafe", &[]); // C lex.c:483-484
                }
                BLTIN
            }
            FUNC => {
                if *infunc() {
                    SYNTAX(b"illegal nested function", &[]); // C lex.c:487-488
                }
                FUNC
            }
            RETURN => {
                if !*infunc() {
                    SYNTAX(b"return not in function", &[]); // C lex.c:491-492
                }
                RETURN
            }
            VARNF => {
                // C lex.c:494-496: yylval.cp = setsymtab("NF", "", 0.0,
                // NUM, symtab); RET(VARNF)
                let cp = intern(b"NF", b"", 0.0, NUM);
                *yylval() = SemVal::Cp(cp);
                VARNF
            }
            _ => kp.typ, // C lex.c:497-498
        }
    } else {
        // C lex.c:501-512: not a keyword
        let c = peek(); // C lex.c:501: look for '('
        if c != b'(' as i32 && *infunc() {
            let n = crate::parse::isarg(w);
            if n >= 0 {
                // C lex.c:502-504: yylval.i = n; RET(ARG)
                *yylval() = SemVal::I(n);
                return ARG;
            }
        }
        // C lex.c:506: yylval.cp = setsymtab(w, "", 0.0, STR|NUM|DONTFREE, symtab)
        let cp = intern(w, b"", 0.0, STR | NUM | DONTFREE);
        *yylval() = SemVal::Cp(cp);
        if c == b'(' as i32 {
            CALL // C lex.c:507-508
        } else {
            VAR // C lex.c:509-510
        }
    }
}

// ---------------------------------------------------------------------------
// regular expression scanner (lex.c:515-551)
// ---------------------------------------------------------------------------

/// C `void startreg(void)` (lex.c:515-518): the next call to yylex will
/// return a regular expression (grammar action after a `/` that opens
/// one).
pub fn startreg() {
    *reg() = true;
}

/// C `int regexpr(void)` (lex.c:529-560): scan the regular expression
/// text up to the closing `/` (which is pushed back for the grammar),
/// handling `\/` escapes.  A newline inside the pattern is a SYNTAX
/// error and ends the scan (the `\n` is pushed back); EOF is a SYNTAX
/// error but still returns REGEXPR.  The pattern text goes to
/// `g::yylval` (SemVal::S): the C handoff line is now `yylval.s =
/// tostring(buf)` (lex.c:557, merge ddfd88a5 of 4236e5a "Fix regular
/// expression clobbering in the lexer"), handing the grammar an owned
/// heap copy that the grammar actions free after their makedfa calls
/// (awkgram.y).  That replaced the 577a67cc-era `yylval.s = buf`
/// static-buffer handoff, which allowed a later regexpr() scan to
/// clobber an earlier pattern still stacked in the parser (e.g.
/// `sub(/a/, "b" ~ /b/)`).  This port transfers an owned copy because
/// the scanned bytes live in a per-call buffer here (CONTRACT-NOTE
/// above): the SemVal::S(tran::tostring(...)) assignment below is
/// byte-identical to the C content at consumption time — exactly the
/// C behavior at this commit.
pub fn regexpr() -> i32 {
    let mut buf: Vec<u8> = vec![0; 500]; // C: static buf = malloc(500) (lex.c:523-527)
    let mut bufsz: usize = 500;
    let mut bp: usize = 0;
    let mut c: i32;
    // C lex.c:530: for (; (c = input()) != '/' && c != 0; )
    loop {
        c = input();
        if c == b'/' as i32 || c == 0 {
            break;
        }
        // C lex.c:531-532 — unreachable FATAL kept for catalog parity
        if !crate::run::adjbuf(&mut buf, &mut bufsz, bp + 3, 500, None, Some("regexpr")) {
            let text = buf[..cstr_len(&buf)].to_vec();
            FATAL(b"out of space for reg expr %.10s...", &[MsgArg::S(text)]);
        }
        if c == b'\n' as i32 {
            // C lex.c:533-537
            buf[bp] = 0;
            SYNTAX(
                b"newline in regular expression %.10s...",
                &[MsgArg::S(buf[..cstr_len(&buf)].to_vec())],
            );
            unput(b'\n' as i32);
            break;
        } else if c == b'\\' as i32 {
            // C lex.c:538-540: copy the backslash and the next character
            // verbatim (even \n or EOF/NUL)
            buf[bp] = b'\\';
            bp += 1;
            let c2 = input();
            buf[bp] = c2 as u8;
            bp += 1;
        } else {
            buf[bp] = c as u8;
            bp += 1;
        }
    }
    if bp >= buf.len() {
        crate::run::adjbuf(&mut buf, &mut bufsz, bp + 1, 500, None, Some("regexpr"));
    }
    buf[bp] = 0; // C lex.c:545: *bp = 0
    if c == 0 {
        // C lex.c:546-547
        SYNTAX(
            b"non-terminated regular expression %.10s...",
            &[MsgArg::S(buf[..cstr_len(&buf)].to_vec())],
        );
    }
    // C lex.c:557-559 (merge ddfd88a5 of 4236e5a "Fix regular
    // expression clobbering in the lexer"): yylval.s = tostring(buf); —
    // the C lexer hands the grammar an owned heap copy of the pattern
    // text, which the grammar actions free after makedfa (awkgram.y).
    // This undoes the 577a67cc-era `yylval.s = buf` handoff, which
    // passed a pointer into the lexer's function-static buffer and let a
    // later regexpr() scan clobber an earlier pattern still stacked in
    // the parser (e.g. `sub(/a/, "b" ~ /b/)` — the /b/ scan rewrites the
    // buffer /a/ pointed into).  The port's per-call buffer
    // (CONTRACT-NOTE above) is dropped when this function returns, so
    // the REGEXPR value must own its bytes: the copy below is that
    // required ownership transfer, byte-identical to the C content at
    // consumption time — exactly the C behavior at this commit.
    // unput('/'); RET(REGEXPR)
    *yylval() = SemVal::S(tran::tostring(&buf[..cstr_len(&buf)]));
    unput(b'/' as i32);
    REGEXPR
}

// ---------------------------------------------------------------------------
// shared helper: interning into the global symbol table
// ---------------------------------------------------------------------------

/// C `setsymtab(name, sval, fval, tval, symtab)` — every lexer interning
/// goes into the global awk symbol table exactly as lex.c does
/// (lex.c:197-199, 329, 448, 495, 506).
fn intern(name: &[u8], sval: &[u8], fval: f64, tval: u32) -> Cell {
    let st = symtab(); // RefMut<Array>; borrow ends at the call's end
    tran::setsymtab(Some(name), Some(sval), fval, tval, &st)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::g::CompileTime;
    use crate::parse::{celltonode, linkum};
    use crate::tables::{XBEGIN, XEND};
    use crate::tran;
    use crate::types::{CVAR, NSYMTAB, Sval, cstr_eq};

    /// Reset every global the lexer touches so a test starts from the C
    /// initial state.  #[test]s run on separate threads, so the
    /// thread-local state is test-private; this makes runs repeatable
    /// within a thread anyway.
    fn reset() {
        *lineno() = 1; // lex.c:35
        *bracecnt() = 0; // lex.c:36
        *brackcnt() = 0; // lex.c:37
        *parencnt() = 0; // lex.c:38
        *sc() = false; // lex.c:167
        *reg() = false; // lex.c:168
        yysbuf().clear();
        *safe() = false;
        *infunc() = false;
        *crate::g::errorflag() = 0;
        // ErrorPrinting disables lib's eprint input-drain (C only drains
        // while COMPILING, lib.c eprint) so error paths stay fully
        // deterministic at the token level.
        *crate::g::compile_time() = CompileTime::ErrorPrinting;
        crate::g::ebuf_reset();
        *lexprog() = None;
        *lexprog_pos() = 0;
        *yylval() = SemVal::I(0);
        *crate::g::symtab() = tran::makesymtab(NSYMTAB as usize);
    }

    /// Point the lexer at an inline `'program'` source (g::lexprog).
    fn source(src: &[u8]) {
        *lexprog() = Some(src.to_vec());
        *lexprog_pos() = 0;
    }

    /// All tokens of `src` up to (not including) the EOF 0.
    fn toks(src: &[u8]) -> Vec<i32> {
        reset();
        source(src);
        let mut out = Vec::new();
        loop {
            let t = yylex();
            if t == 0 {
                return out;
            }
            out.push(t);
        }
    }

    /// The yylval cell for the most recent Cp-setting token.
    fn last_cell() -> Cell {
        match &*yylval() {
            SemVal::Cp(cp) => cp.clone(),
            other => panic!("yylval is not a Cp cell: {other:?}"),
        }
    }

    fn last_sval_bytes() -> Vec<u8> {
        let cell = last_cell();
        let b = cell.borrow();
        match &b.sval {
            Sval::Str(s) => s.clone(),
            _ => panic!("cell sval is not a string"),
        }
    }

    // -- input()/unput()/unputstr() -----------------------------------------

    #[test]
    fn input_reads_lexprog_then_eof() {
        // C lex.c:561-582 — the awk '...' source path
        reset();
        source(b"abc");
        assert_eq!(input(), b'a' as i32); // lex.c:568-571
        assert_eq!(input(), b'b' as i32);
        assert_eq!(input(), b'c' as i32);
        assert_eq!(*lexprog_pos(), 3);
        assert_eq!(input(), 0); // lex.c:573-574 maps EOF to 0; sticky
        assert_eq!(input(), 0);
        // every returned char went into the ebuf ring (lex.c:575-580);
        // NUL stores overwrite the slot but do not advance the cursor
        assert_eq!(crate::g::ebuf_ep(), 3); // a b c (the two 0s stay put)
        assert_eq!(crate::g::ebuf_byte_at_ep(), 0);
    }

    #[test]
    fn unput_pushes_back_and_steps_the_ebuf_ring() {
        // C lex.c:584-593
        reset();
        source(b"ab");
        assert_eq!(input(), b'a' as i32);
        assert_eq!(input(), b'b' as i32);
        assert_eq!(crate::g::ebuf_ep(), 2);
        unput(b'X' as i32);
        assert_eq!(input(), b'X' as i32); // pushback wins over lexprog
        assert_eq!(crate::g::ebuf_ep(), 2); // backstep + re-store cancel
        assert_eq!(input(), 0); // lexprog exhausted
    }

    #[test]
    fn unputstr_pushes_last_char_first() {
        // C lex.c:595-601 — e.g. lex.c:321 unputstr("(NF)")
        reset();
        source(b"z");
        unputstr(b"(NF)");
        assert_eq!(input(), b'(' as i32);
        assert_eq!(input(), b'N' as i32);
        assert_eq!(input(), b'F' as i32);
        assert_eq!(input(), b')' as i32);
        assert_eq!(input(), b'z' as i32);
        assert_eq!(input(), 0);
    }

    #[test]
    fn unput_of_newline_leaves_lineno_unchanged() {
        // C lex.c:615-622 (commit a212ffa4): the pre-2025-01-16 unput
        // decremented lineno for a '\n'; that was removed with the
        // compensating yylex hack, so a pushed-back newline is only
        // counted when it is re-read as an NL token.
        reset();
        assert_eq!(*lineno(), 1);
        unput(b'\n' as i32);
        assert_eq!(*lineno(), 1);
        assert_eq!(input(), b'\n' as i32); // pushed back
        // a lone lexprog source gives EOF now
        source(b"");
        assert_eq!(input(), 0);
    }

    #[test]
    fn unputstr_of_empty_string_is_a_noop() {
        // unputstr("") must not push anything (strlen 0)
        reset();
        unputstr(b"");
        assert!(yysbuf().is_empty());
        source(b"q");
        assert_eq!(input(), b'q' as i32);
    }

    // -- binsearch / keyword table ------------------------------------------

    #[test]
    fn keyword_table_is_sorted_for_binsearch() {
        // C lex.c:46 "keep sorted: binary searched"
        for pair in KEYWORDS.windows(2) {
            assert!(
                cstr_cmp(pair[0].word, pair[1].word) < 0,
                "{} should sort before {}",
                String::from_utf8_lossy(pair[0].word),
                String::from_utf8_lossy(pair[1].word)
            );
        }
        assert_eq!(binsearch(b"BEGIN", KEYWORDS), 0);
        assert_eq!(binsearch(b"while", KEYWORDS), KEYWORDS.len() as i32 - 1);
        assert_eq!(binsearch(b"zzz", KEYWORDS), -1);
        assert_eq!(binsearch(b"begi", KEYWORDS), -1); // strcmp, not prefix
        assert!(binsearch(b"if", KEYWORDS) >= 0);
    }

    /// SemVal comparison helper (SemVal has no PartialEq: Cell/Node are
    /// Rc — compare variant shape and payloads by hand).
    fn eq_semval(a: &SemVal, b: &SemVal) -> bool {
        match (a, b) {
            (SemVal::I(x), SemVal::I(y)) => x == y,
            (SemVal::Cp(x), SemVal::Cp(y)) => std::rc::Rc::ptr_eq(x, y),
            (SemVal::S(x), SemVal::S(y)) => x == y,
            (SemVal::P(x), SemVal::P(y)) => std::rc::Rc::ptr_eq(x, y),
            _ => false,
        }
    }

    // -- yylex token streams -------------------------------------------------

    #[test]
    fn simple_assignment_program() {
        // 'x=1\ny=2' — VAR ASGNOP NUMBER NL VAR ASGNOP NUMBER (lex.c:205-209)
        let t = toks(b"x=1\ny=2");
        assert_eq!(t, vec![VAR, ASGNOP, NUMBER, NL, VAR, ASGNOP, NUMBER]);
        // C lineno (commit a212ffa4): the number scan of "1" pushes the
        // following \n back (unput, lex.c:143) but unput no longer
        // decrements lineno, so the re-read \n NL token (lex.c:208)
        // counts the line — verified against the C binary: "x=1\ny=2\n)\n"
        // reports the extra ) at "source line 3".
        assert_eq!(*lineno(), 2);
        // the last NUMBER cell: name "2", value 2.0, CON|NUM (lex.c:197)
        let cell = last_cell();
        let b = cell.borrow();
        assert!(cstr_eq(&b.nval, b"2"));
        assert_eq!(b.fval, 2.0);
        assert_eq!(b.tval.0, CON | NUM);
        assert_eq!(*bracecnt(), 0);
        assert_eq!(*parencnt(), 0);
        assert_eq!(*brackcnt(), 0);
    }

    #[test]
    fn keyword_tokens() {
        // every table entry returns its typ token (lex.c:478-499), for
        // the context-free keywords; yylval.i holds the sub code
        let t = toks(
            b"BEGIN END NF if else do while for in print printf delete exit \
                       next nextfile getline gsub split sub substr index match close \
                       break continue cos sin exp log int sqrt rand srand atan2 \
                       tolower toupper fflush system length",
        );
        assert_eq!(
            t,
            vec![
                XBEGIN, XEND, VARNF, IF, ELSE, DO, WHILE, FOR, IN, PRINT, PRINTF, DELETE, EXIT,
                NEXT, NEXTFILE, GETLINE, GSUB, SPLIT, SUB, SUBSTR, INDEX, MATCHFCN, CLOSE, BREAK,
                CONTINUE, BLTIN, // cos
                BLTIN, // sin
                BLTIN, // exp
                BLTIN, // log
                BLTIN, // int
                BLTIN, // sqrt
                BLTIN, // rand
                BLTIN, // srand
                BLTIN, // atan2
                BLTIN, // tolower
                BLTIN, // toupper
                BLTIN, // fflush
                BLTIN, // system
                BLTIN, // length
            ]
        );
        assert_eq!(*crate::g::errorflag(), 0);
    }

    #[test]
    fn varnf_keyword_sets_nf_cell() {
        // C lex.c:494-496: yylval.cp = setsymtab("NF", "", 0.0, NUM, symtab)
        let t = toks(b"NF");
        assert_eq!(t, vec![VARNF]);
        let cell = last_cell();
        let b = cell.borrow();
        assert!(cstr_eq(&b.nval, b"NF"));
        assert_eq!(b.tval.0, NUM);
        assert_eq!(b.fval, 0.0);
    }

    #[test]
    fn return_keyword_needs_function() {
        // C lex.c:490-493: "return not in function" SYNTAX, token still
        // RETURN
        reset();
        source(b"return");
        assert_eq!(yylex(), RETURN);
        assert_eq!(*crate::g::errorflag(), 2);
        // inside a function it is legal
        reset();
        *infunc() = true;
        source(b"return");
        assert_eq!(yylex(), RETURN);
        assert_eq!(*crate::g::errorflag(), 0);
    }

    #[test]
    fn func_keyword_rejects_nesting() {
        // C lex.c:486-489: "illegal nested function"
        reset();
        source(b"function");
        assert_eq!(yylex(), FUNC);
        assert_eq!(*crate::g::errorflag(), 0);
        reset();
        *infunc() = true;
        source(b"function");
        assert_eq!(yylex(), FUNC);
        assert_eq!(*crate::g::errorflag(), 2);
    }

    #[test]
    fn system_keyword_unsafe_when_safe() {
        // C lex.c:482-485: "system is unsafe"
        reset();
        *safe() = true;
        source(b"system");
        assert_eq!(yylex(), BLTIN);
        assert_eq!(*crate::g::errorflag(), 2);
        *safe() = false;
        assert_eq!(yylex(), 0);
    }

    #[test]
    fn bltin_keyword_carries_function_code() {
        // C lex.c:480: yylval.i = kp->sub (the FLENGTH..FFLUSH code)
        reset();
        source(b"length");
        assert_eq!(yylex(), BLTIN);
        assert!(matches!(&*yylval(), SemVal::I(v) if *v == crate::types::FLENGTH));
        reset();
        source(b"atan2");
        assert_eq!(yylex(), BLTIN);
        assert!(matches!(&*yylval(), SemVal::I(v) if *v == crate::types::FATAN));
    }

    #[test]
    fn var_and_call_classification() {
        // C lex.c:501-511: '(' after the name → CALL, else VAR
        reset();
        source(b"foo");
        assert_eq!(yylex(), VAR); // no '(' follows: VAR
        let cell = last_cell();
        assert!(cstr_eq(&cell.borrow().nval, b"foo"));
        assert_eq!(cell.borrow().tval.0, STR | NUM | DONTFREE); // lex.c:506
        reset();
        source(b"bar(");
        assert_eq!(yylex(), CALL); // word() peeked the '(' (lex.c:507-508)
        let cell = last_cell();
        assert!(cstr_eq(&cell.borrow().nval, b"bar"));
        assert_eq!(yylex(), b'(' as i32);
        assert_eq!(yylex(), 0);
        // two plain names after each other are both VARs
        let t = toks(b"foo bar");
        assert_eq!(t, vec![VAR, VAR]);
    }

    #[test]
    fn function_arguments_are_arg_tokens() {
        // C lex.c:502-504: inside a function, names in the current
        // arglist lex as ARG with the 0-based index (isarg, parse.c)
        reset();
        *infunc() = true;
        let a = crate::types::cell_new();
        a.borrow_mut().nval = b"aa".to_vec();
        let bb = crate::types::cell_new();
        bb.borrow_mut().nval = b"bb".to_vec();
        let chain = linkum(Some(celltonode(&a, CVAR)), Some(celltonode(&bb, CVAR)));
        *crate::g::arglist() = chain;
        source(b"aa bb cc");
        assert_eq!(yylex(), ARG);
        assert!(matches!(&*yylval(), SemVal::I(0)));
        assert_eq!(yylex(), ARG);
        assert!(matches!(&*yylval(), SemVal::I(1)));
        assert_eq!(yylex(), VAR); // cc is not an argument
        assert_eq!(yylex(), 0);
        *crate::g::arglist() = None;
    }

    #[test]
    fn numbers_lex_as_number_tokens() {
        // C lex.c:192-203
        let t = toks(b"3.5 42 1e2 .5");
        assert_eq!(t, vec![NUMBER, NUMBER, NUMBER, NUMBER]);
        // last number .5
        let cell = last_cell();
        let b = cell.borrow();
        assert!(cstr_eq(&b.nval, b".5"));
        assert_eq!(b.fval, 0.5);
        assert_eq!(b.tval.0, CON | NUM);
        // check the first one too: 3.5
        reset();
        source(b"3.5");
        assert_eq!(yylex(), NUMBER);
        let cell = last_cell();
        assert_eq!(cell.borrow().fval, 3.5);
        assert!(cstr_eq(&cell.borrow().nval, b"3.5"));
    }

    #[test]
    fn number_scan_stops_at_non_number_chars() {
        // C lex.c:135-157: gettok reads the {digit e E . + -} superset,
        // strtod finds the numeric prefix and unputstr pushes the rest
        // back — "1-2" is NUMBER(1) '-' NUMBER(2)
        let t = toks(b"1-2");
        assert_eq!(t, vec![NUMBER, b'-' as i32, NUMBER]);
        // "1e" is NUMBER(1) then the identifier "e"
        let t = toks(b"1e ");
        assert_eq!(t, vec![NUMBER, VAR]);
        // "5." is a full strtod parse (digits + trailing dot)
        let t = toks(b"5.");
        assert_eq!(t, vec![NUMBER]);
        let cell = last_cell();
        assert_eq!(cell.borrow().fval, 5.0);
        // a lone '.' is not a number — it is its own character token
        // (strtod(".", &rem) has rem == buf; lex.c:149-152)
        let t = toks(b". ");
        assert_eq!(t, vec![b'.' as i32]);
    }

    #[test]
    fn dollar_field_and_specials() {
        // $NF: the "very special" unputstr("(NF)") + INDIRECT dance
        // (lex.c:316-323) — re-lexed as '(' VARNF ')'
        reset();
        source(b"$NF");
        assert_eq!(yylex(), INDIRECT);
        assert_eq!(yylex(), b'(' as i32);
        assert_eq!(yylex(), VARNF);
        let cell = last_cell(); // the NF cell of word() (lex.c:495)
        assert!(cstr_eq(&cell.borrow().nval, b"NF"));
        assert_eq!(yylex(), b')' as i32);
        assert_eq!(yylex(), 0);
        // $<name> is an IVAR cell (lex.c:329-330)
        reset();
        source(b"$abc");
        assert_eq!(yylex(), IVAR);
        let cell = last_cell();
        let b = cell.borrow();
        assert!(cstr_eq(&b.nval, b"abc"));
        assert_eq!(b.tval.0, STR | NUM);
        assert_eq!(yylex(), 0);
        // $<name>( re-lexes the name (lex.c:325-328): INDIRECT, then the
        // name is re-scanned — followed by '(' it lexes as CALL
        let t = toks(b"$f(x)");
        assert_eq!(t, vec![INDIRECT, CALL, b'(' as i32, VAR, b')' as i32]);
        // $<name>[ : '[' is not '(' so word() returns VAR before the
        // '[' token comes out (unlike the '(' case, where the peeked
        // '(' makes it CALL)
        let t = toks(b"$f[x]");
        assert_eq!(t, vec![INDIRECT, VAR, b'[' as i32, VAR, b']' as i32]);
        // $<number>: push the number back, INDIRECT, then NUMBER
        let t = toks(b"$1");
        assert_eq!(t, vec![INDIRECT, NUMBER]);
        // $ at EOF: SYNTAX "unexpected end of input after $" + ';'
        // (lex.c:331-333)
        reset();
        source(b"$");
        assert_eq!(yylex(), b';' as i32);
        assert_eq!(*crate::g::errorflag(), 2);
        assert_eq!(yylex(), 0);
    }

    #[test]
    fn two_char_operators() {
        // (lex.c:237-314) — each operator is the last token so yylval
        // still holds its value
        let cases: &[(&[u8], i32, SemVal)] = &[
            (b"a&&", AND, SemVal::I(b'&' as i32)),
            (b"a||", BOR, SemVal::I(b'|' as i32)),
            (b"a!=", NE, SemVal::I(NE)),
            (b"a!~", MATCHOP, SemVal::I(NOTMATCH)),
            (b"a~", MATCHOP, SemVal::I(MATCH)),
            (b"a<=", LE, SemVal::I(LE)),
            (b"a<", LT, SemVal::I(LT)),
            (b"a==", EQ, SemVal::I(EQ)),
            (b"a=", ASGNOP, SemVal::I(ASSIGN)),
            (b"a>=", GE, SemVal::I(GE)),
            (b"a>>", APPEND, SemVal::I(APPEND)),
            (b"a>", GT, SemVal::I(GT)),
            (b"a++", INCR, SemVal::I(INCR)),
            (b"a+=", ASGNOP, SemVal::I(ADDEQ)),
            (b"a--", DECR, SemVal::I(DECR)),
            (b"a-=", ASGNOP, SemVal::I(SUBEQ)),
            (b"a*=", ASGNOP, SemVal::I(MULTEQ)),
            (b"a**=", ASGNOP, SemVal::I(POWEQ)),
            (b"a**", POWER, SemVal::I(b'*' as i32)),
            (b"a%=", ASGNOP, SemVal::I(MODEQ)),
            (b"a%", b'%' as i32, SemVal::I(b'%' as i32)),
            (b"a^=", ASGNOP, SemVal::I(POWEQ)),
            (b"a^", POWER, SemVal::I(b'^' as i32)),
        ];
        for (src, tok2, val) in cases {
            reset();
            source(src);
            assert_eq!(yylex(), VAR, "first token of {src:?}");
            let t = yylex();
            assert_eq!(t, *tok2, "operator token of {src:?}");
            assert!(
                matches!(&*yylval(), val2 if eq_semval(val2, val)),
                "yylval of {src:?}"
            );
            assert_eq!(yylex(), 0, "EOF of {src:?}");
        }
        // '/' is always the plain character token (division/reg-exp
        // context is decided by the grammar via startreg())
        let t = toks(b"a/");
        assert_eq!(t, vec![VAR, b'/' as i32]);
        // '*' alone, '+' alone fall back to their byte values
        let t = toks(b"a*b+c");
        assert_eq!(t, vec![VAR, b'*' as i32, VAR, b'+' as i32, VAR]);
    }

    #[test]
    fn brace_sc_return_semicolon_then_brace() {
        // C lex.c:339-343: '}' returns ';' with sc set; the next yylex
        // returns '}' without consuming input
        let t = toks(b"{}");
        assert_eq!(t, vec![b'{' as i32, b';' as i32, b'}' as i32]);
        assert_eq!(*bracecnt(), 0);
    }

    #[test]
    fn unbalanced_closers_syntax_errors() {
        // C lex.c:339-351: "extra }", "extra ]", "extra )"
        let t = toks(b"}");
        assert_eq!(t, vec![b';' as i32, b'}' as i32]);
        assert_eq!(*bracecnt(), -1);
        assert_eq!(*crate::g::errorflag(), 2);
        reset();
        let t = toks(b"]");
        assert_eq!(t, vec![b']' as i32]);
        assert_eq!(*brackcnt(), -1);
        assert_eq!(*crate::g::errorflag(), 2);
        reset();
        let t = toks(b")");
        assert_eq!(t, vec![b')' as i32]);
        assert_eq!(*parencnt(), -1);
        assert_eq!(*crate::g::errorflag(), 2);
        // openers count up, closers balance them
        reset();
        let t = toks(b"((x)[y])");
        assert_eq!(
            t,
            vec![
                b'(' as i32,
                b'(' as i32,
                VAR,
                b')' as i32,
                b'[' as i32,
                VAR,
                b']' as i32,
                b')' as i32
            ]
        );
        assert_eq!(*parencnt(), 0);
        assert_eq!(*brackcnt(), 0);
    }

    #[test]
    fn comments_are_skipped_and_count_lines() {
        // C lex.c:214-218: '#' strips to end of line; the newline is
        // pushed back and re-lexed as NL, and the NL case counts it
        // (unput does not touch lineno — commit a212ffa4)
        let t = toks(b"# a comment\nx");
        assert_eq!(t, vec![NL, VAR]);
        assert_eq!(*lineno(), 2);
        // a comment at EOF: no newline was ever read, so no NL token
        // and no lineno bump (the old unconditional "hack" lineno++ is
        // gone with a212ffa4)
        reset();
        let t = toks(b"# no newline");
        assert!(t.is_empty());
        assert_eq!(*lineno(), 1);
    }

    #[test]
    fn backslash_newline_continuation() {
        // C lex.c:226-236: backslash-newline is skipped (no NL token)
        let t = toks(b"a\\\nb");
        assert_eq!(t, vec![VAR, VAR]);
        // the continuation's \n is peeked (pushed back) but then
        // consumed and counted by the backslash case — unput no longer
        // decrements (a212ffa4), so the lineno++ is real: line 1 ends
        // with the '\', "b" sits on line 2
        assert_eq!(*lineno(), 2); // lex.c:227-229
        // backslash-CR-LF also continues (lex.c:230-232): the \r is
        // pushed back but the \n is consumed straight from the source,
        // so the lineno++ is real
        reset();
        let t = toks(b"a\\\r\nb");
        assert_eq!(t, vec![VAR, VAR]);
        assert_eq!(*lineno(), 2);
        // a lone backslash is a character token
        reset();
        let t = toks(b"a\\");
        assert_eq!(t, vec![VAR, b'\\' as i32]);
    }

    #[test]
    fn crlf_line_ending() {
        // C lex.c:210: '\r' is whitespace ("assume \n is coming")
        let t = toks(b"a\r\nb");
        assert_eq!(t, vec![VAR, NL, VAR]);
        assert_eq!(*lineno(), 2);
    }

    // -- string() -----------------------------------------------------------

    #[test]
    fn string_literal_token() {
        // C lex.c:371-460
        let t = toks(b"\"hi\"");
        assert_eq!(t, vec![STRING]);
        let cell = last_cell();
        let b = cell.borrow();
        // C lex.c:446-448: the interning key is the text plus a trailing
        // space (so a constant never collides with a same-named variable);
        // the value is the bare text.
        assert!(cstr_eq(&b.nval, b"hi ")); // name = text + ' '
        assert_eq!(b.tval.0, CON | STR | DONTFREE);
        assert_eq!(b.fval, 0.0);
        assert_eq!(last_sval_bytes(), b"hi".to_vec());
        // the empty string is a valid STRING token
        reset();
        let t = toks(b"\"\"");
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"".to_vec());
    }

    #[test]
    fn string_escapes() {
        // C lex.c:393-448: \n \t \" \\ octal and \x hex (hex arm runs
        // lex.c:420-448 — 5e49ea4d's two-digit cap + Nov-23-2023 Issue
        // #169 push-back fix)
        let t = toks(b"\"a\\\"b\\\\c\\nd\\te\"");
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"a\"b\\c\nd\te".to_vec());
        // octal \101 = 'A'; \0 and \777 store NUL/0xFF bytes but the
        // literal value is the C string up to the first NUL — the C
        // binary prints length 1 for "\\101\\0\\777" (tostring
        // truncates, lex.c:446)
        reset();
        let t = toks(b"\"\\101\\0\\777\"");
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"A".to_vec());
        // \777 alone (no NUL before it) keeps its 0xFF byte
        reset();
        let t = toks(b"\"\\777\"");
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"\xff".to_vec());
        // hex is case-insensitive with at most TWO following digits
        // (commit 5e49ea4d "Limit \x to two following characters"):
        // \x41 = 'A'; \xFf = 0xFF; the remaining digits are literal
        // text — \x100000000 is 0x10 + "0000000" (no NUL truncation,
        // unlike the pre-20221215 sscanf behavior)
        reset();
        let t = toks(b"\"\\x41\\x100000000\"");
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"A\x100000000".to_vec());
        // \x4A1 = 'J' + literal '1' (the old greedy scan stored the low
        // byte 0xA1 of 0x4A1)
        reset();
        let t = toks(b"\"\\x4A1\"");
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"J1".to_vec());
        // the Nov-23-2023 (Issue #169) quirk set, verified against the C
        // reference built at 583e8947 (lex.c:420-448): a non-hex char
        // right after \x pushes the 'x' itself back so it is re-read as
        // a plain literal; otherwise at most two hex digits are consumed
        // and the byte is emitted whenever at least one was read — even
        // n == 0 (a NUL byte, truncating the literal) — and a non-hex
        // stopper found after a digit is pushed back and re-read.
        reset();
        let t = toks(b"\"\\x\""); // '"' not hex → 'x' unput, re-read as literal
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"x".to_vec());
        reset();
        let t = toks(b"\"\\xz\""); // 'z' not hex (peek) → 'x' unput + literal 'z'
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"xz".to_vec());
        reset();
        let t = toks(b"\"\\x1z\""); // 1 digit read; 'z' stopper unput → 0x01 + 'z'
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"\x01z".to_vec());
        reset();
        let t = toks(b"\"\\xfg\""); // 1 digit read; 'g' stopper unput → 0x0f + 'g'
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"\x0fg".to_vec());
        reset();
        let t = toks(b"\"\\x00\""); // two '0' digits, i == 2 → NUL byte at bp 0
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"".to_vec());
        reset();
        let t = toks(b"\"\\xff\""); // two digits, full range
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"\xff".to_vec());
        // exact-two-digit cap and stopper edge cases (Issue #169)
        reset();
        let t = toks(b"\"\\x0\""); // one '0' digit; '"' stopper unput → NUL truncates
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"".to_vec());
        reset();
        let t = toks(b"\"\\x000A\""); // \x00 → NUL, then literal "0A": stops at NUL
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"".to_vec());
        reset();
        let t = toks(b"\"\\xG\""); // 'G' not hex (peek) → "xG" both literal
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"xG".to_vec());
    }

    #[test]
    fn string_utf_escape() {
        // C lex.c:446-465 (csv merge): \u0-9a-fA-F with up to EIGHT hex
        // digits → runetochar's utf-8 encoding.  Every expectation below
        // was captured from the reference binary at 0a497bc5 (verified vs
        // C): hexdigits are case-insensitive, the stopping character is
        // ALWAYS pushed back (unput), and a zero rune emits a NUL that
        // truncates the literal.
        let cases: &[(&[u8], &[u8])] = &[
            (b"\"\\u41\"", b"A"),
            (b"\"\\u41x\"", b"Ax"), // non-hex 'x' → unput, re-read
            (b"\"\\uFF\"", b"\xc3\xbf"), // 2-byte encoding of 0xFF
            (b"\"\\u03A9\"", b"\xce\xa9"), // Ω
            (b"\"\\u1F600\"", b"\xf0\x9f\x98\x80"), // 4-byte encoding
            (b"\"\\uD800\"", b"\xed\xa0\x80"), // surrogate: no validation
            (b"\"\\u20AC\"", b"\xe2\x82\xac"), // €
            // rune > Runemax (0x10FFFF) is clamped to Runeerror 128 → the
            // overlong 3-byte encoding E0 82 80 (runetochar, run.c)
            (b"\"\\u110000\"", b"\xe0\x82\x80"),
            (b"\"\\uZZ\"", b""), // no digit: NUL rune truncates; 'Z' re-read after it
            (b"\"\\u\"", b""), // closing quote is the stopper → pushed back
            (b"\"\\u0\"", b""), // '0' digit consumed, n stays 0 → NUL
            (b"\"\\u1\"", b"\x01"),
            // eight digits max: 01234567 = 0x1234567 (> Runemax → E0 82
            // 80); the last digit '7' is pushed back and re-read as text
            (b"\"\\u0123456789\"", b"\xe0\x82\x80789"),
            // 8×'F' overflows the C int n (UB → wraps): n == -1 →
            // runetochar stores its low byte 0xFF; the pushed-back
            // stopper is the *lowercased* last digit 'f' (probe: 0xFF + f)
            (b"\"\\uFFFFFFFF\"", b"\xfff"),
        ];
        for &(src, want) in cases {
            reset();
            let t = toks(src);
            assert_eq!(t, vec![STRING], "tokens of {src:?}");
            assert_eq!(last_sval_bytes(), want.to_vec(), "value of {src:?}");
        }
        // the string still lexes to a proper STRING token surrounded by
        // the expected tokens and the escape does not disturb them
        reset();
        let t = toks(b"x = \"\\u41\"");
        assert_eq!(t, vec![VAR, ASGNOP, STRING]);
    }

    #[test]
    fn string_escape_newline_inside_literal() {
        // C lex.c:396: backslash-newline inside a string continues the
        // line without content (and, per C, without a lineno bump)
        let t = toks(b"\"a\\\nb\"");
        assert_eq!(t, vec![STRING]);
        assert_eq!(last_sval_bytes(), b"ab".to_vec());
        assert_eq!(*lineno(), 1);
    }

    #[test]
    fn unterminated_string_newline_is_a_syntax_error() {
        // C lex.c:384-392: a bare newline inside a literal errors and
        // bumps lineno but scanning continues on the next line
        reset();
        source(b"\"ab\ncd\"");
        assert_eq!(yylex(), STRING);
        assert_eq!(*crate::g::errorflag(), 2);
        assert_eq!(*lineno(), 2);
        // the newline itself is dropped from the value
        assert_eq!(last_sval_bytes(), b"abcd".to_vec());
        assert_eq!(yylex(), 0);
    }

    #[test]
    fn unterminated_string_at_eof_is_fatal() {
        // C lex.c:386-390: EOF inside a literal → SYNTAX then
        // FATAL("giving up") (panic in the Rust port)
        reset();
        source(b"\"abc");
        let r = std::panic::catch_unwind(yylex);
        assert!(r.is_err(), "FATAL giving up must unwind");
    }

    // -- regexpr() ------------------------------------------------------------

    #[test]
    fn regexpr_token_after_startreg() {
        // C lex.c:515-551: startreg() then the next yylex is REGEXPR
        reset();
        source(b"abc/rest");
        startreg();
        assert_eq!(yylex(), REGEXPR);
        match &*yylval() {
            SemVal::S(s) => assert_eq!(s, b"abc"),
            other => panic!("yylval is not S: {other:?}"),
        }
        // the closing '/' was pushed back (lex.c:549)
        assert_eq!(yylex(), b'/' as i32);
        // rest of the source lexes normally
        let t = yylex();
        assert_eq!(t, VAR);
        assert_eq!(yylex(), 0);
    }

    #[test]
    fn regexpr_backslash_escape() {
        // C lex.c:538-540: \/ keeps the backslash and next char verbatim
        reset();
        source(b"a\\/b/");
        startreg();
        assert_eq!(yylex(), REGEXPR);
        match &*yylval() {
            SemVal::S(s) => assert_eq!(s, b"a\\/b"),
            other => panic!("yylval is not S: {other:?}"),
        }
        assert_eq!(yylex(), b'/' as i32);
        assert_eq!(yylex(), 0);
    }

    #[test]
    fn regexpr_newline_is_a_syntax_error() {
        // C lex.c:533-537: "newline in regular expression" — the scan
        // ends, '\n' is pushed back (unput no longer cancels the count,
        // a212ffa4) and REGEXPR is still returned
        reset();
        source(b"ab\ncd/");
        startreg();
        assert_eq!(yylex(), REGEXPR);
        match &*yylval() {
            SemVal::S(s) => assert_eq!(s, b"ab"),
            other => panic!("yylval is not S: {other:?}"),
        }
        assert_eq!(*crate::g::errorflag(), 2);
        // regexpr pushed '/' back after the '\n' (lex.c:567 then 580), so
        // the closing slash token comes first, then the newline
        assert_eq!(yylex(), b'/' as i32);
        assert_eq!(yylex(), NL);
        assert_eq!(*lineno(), 2); // the re-read '\n' NL token counts
        assert_eq!(yylex(), VAR); // cd
        assert_eq!(yylex(), b'/' as i32);
        assert_eq!(yylex(), 0);
    }

    #[test]
    fn regexpr_at_eof_is_a_syntax_error_but_still_a_token() {
        // C lex.c:546-547: "non-terminated regular expression" — REGEXPR
        // is still returned with the text scanned so far
        reset();
        source(b"abc");
        startreg();
        assert_eq!(yylex(), REGEXPR);
        match &*yylval() {
            SemVal::S(s) => assert_eq!(s, b"abc"),
            other => panic!("yylval is not S: {other:?}"),
        }
        assert_eq!(*crate::g::errorflag(), 2);
        // the pushed-back '/' (lex.c:549) is the next token
        assert_eq!(yylex(), b'/' as i32);
        assert_eq!(yylex(), 0);
    }

    #[test]
    fn regexpr_empty_pattern() {
        // "//" is an empty pattern → EMPTYRE semantics at the grammar
        // level; lex just returns REGEXPR with empty text then '/'
        reset();
        source(b"/");
        startreg();
        assert_eq!(yylex(), REGEXPR);
        match &*yylval() {
            SemVal::S(s) => assert!(s.is_empty()),
            other => panic!("yylval is not S: {other:?}"),
        }
        assert_eq!(yylex(), b'/' as i32);
        assert_eq!(yylex(), 0);
    }

    #[test]
    fn whitespace_is_skipped() {
        // C lex.c:210-213
        let t = toks(b" \t\r  x");
        assert_eq!(t, vec![VAR]);
    }
}
