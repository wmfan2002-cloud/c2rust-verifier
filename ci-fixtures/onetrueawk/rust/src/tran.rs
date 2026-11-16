//! tran.rs — symbol tables, cell value get/set, string/number conversion.
//!
//! Full port of the C file `tran.c` (onetrueawk @ 240201426090,
//! "version 20220303").  Every non-static C function keeps its exact C name:
//!
//! | C (tran.c)                    | Rust                           |
//! |-------------------------------|--------------------------------|
//! | `syminit`  (85)               | `pub fn syminit`               |
//! | `arginit`  (107)              | `pub fn arginit(ac, av)`       |
//! | `envinit`  (132)              | `pub fn envinit`               |
//! | `makesymtab`(168)             | `pub fn makesymtab(n) -> Array`|
//! | `freesymtab`(183)             | `pub fn freesymtab(ap)`        |
//! | `freeelem` (211)              | `pub fn freeelem(ap, s)`       |
//! | `setsymtab`(234)              | `pub fn setsymtab(n,s,f,t,tp)` |
//! | `hash`     (264)              | `pub fn hash(s, n)`            |
//! | `rehash`   (273)              | `pub fn rehash(tp)`            |
//! | `lookup`   (295)              | `pub fn lookup(s, tp)`         |
//! | `setfval`  (307)              | `pub fn setfval(vp, f)`        |
//! | `funnyvar` (343)              | `pub fn funnyvar(vp, rw)`      |
//! | `setsval`  (353)              | `pub fn setsval(vp, s)`        |
//! | `getfval`  (397)              | `pub fn getfval(vp)`           |
//! | `getsval`  (522)              | `pub fn getsval(vp)`           |
//! | `getpssval`(527)              | `pub fn getpssval(vp)`         |
//! | `tostring` (533)              | `pub fn tostring(s)`           |
//! | `tostringN`(541)              | `pub fn tostringN(s)`          |
//! | `catstr`   (552)              | `pub fn catstr(a, b)`          |
//! | `qstring`  (577)              | `pub fn qstring(is, delim)`    |
//! | `flags2str`(626)              | `pub fn flags2str(flags)`      |
//!
//! plus the C `static`/macro helpers as private fns keeping the C names:
//! `get_inf_nan`, `get_str_val`, `update_str_val` (the C `update_str_val`
//! macro of tran.c:455-468).  (The C `static void setfree` helper of
//! tran.c:73-83 was deleted upstream in the May-2022 leak fix; its job —
//! re-asserting DONTFREE on the eight built-in string-view cells after a
//! setsval — is gone because setsval now clears DONTFREE unconditionally.)
//!
//! Ownership / borrow model (plan §0.3, §1, §4):
//! - cells are `Rc<RefCell<CellInner>>`; symbol-table buckets chain cells via
//!   `CellInner.cnext` exactly like C's `Cell *cnext`.  Tables are
//!   `Rc<RefCell<ArrayInner>>`.
//! - all awk values are byte strings (`BStr`) with C-string semantics: every
//!   C `strlen/strcmp/strcpy` stops at the first NUL byte (`types::cstr_*`).
//! - the C global loc cells (`fsloc` … `symtabloc`, `ARGVcell`, `symtab`,
//!   `donefld`, `donerec`, …) live in `crate::g`; `syminit`/
//!   `arginit`/`envinit` install the real cells into them so pointer identity
//!   (`Rc::ptr_eq`) matches C exactly after init.
//! - OOM FATALs (`"out of space …"`) are unreachable in Rust (allocation
//!   failure aborts the process); the C messages are quoted in comments at
//!   the corresponding sites for the message-catalog audit.
//! - C `DPRINTF(...)` debug prints (gated by `dbg`, plan §4/§16.7: dbg output
//!   is not byte-compared) are deliberately not ported.

use std::rc::Rc;

use crate::g;
use crate::printfmt::{self, Arg};
use crate::types::cmsg::MsgArg;
use crate::types::{
    ARR, Array, ArrayInner, Awkfloat, BStr, CCON, CON, CONVC, CONVO, CUNK, Cell, DONTFREE, FCN,
    FLD, Flags, NSYMTAB, NUM, OCELL, REC, STR, Sval, cell_new, cstr_cmp, cstr_len, isarr, isfld,
    isrec, to_c_string_bytes,
};

// C `#define FULLTAB 2` / `#define GROWTAB 4` (tran.c:33-34).
const FULLTAB: i32 = 2; // rehash when table gets this x full
const GROWTAB: usize = 4; // grow table by this factor

// ---------------------------------------------------------------------------
// syminit / arginit / envinit
// ---------------------------------------------------------------------------

/// C `syminit()` (tran.c:85-118): install the builtin variables into the main
/// symbol table and record the resulting cells in the `crate::g` loc-cell
/// globals.  The C views (`FS`, `RS`, ..., `NF`, ...) are *not* separate
/// storage — `g::fs()`/`g::nf()` etc. re-read the cells, so the aliasing C
/// gets from `FS = &fsloc->sval` is preserved by the cell identity itself.
///
/// Precondition (as in main.c:147 + 182-188): `*g::symtab()` must already be
/// a fresh table (`makesymtab(1)`), and the awk `-v` variable assignments
/// (main.c setclvar, which call setsymtab) must have happened *before* this
/// — the C code inserts `literal0`/`nullloc` etc. with plain `setsymtab`, so
/// any pre-existing same-named cell is kept (early return), exactly like C.
pub fn syminit() {
    let st = g::symtab().clone();

    // literal0 = setsymtab("0", "0", 0.0, NUM|STR|CON|DONTFREE, symtab);
    let literal0 = setsymtab(Some(b"0"), Some(b"0"), 0.0, NUM | STR | CON | DONTFREE, &st);
    *g::literal0() = literal0.clone();
    // nullloc = setsymtab("$zero&null", "", 0.0, NUM|STR|CON|DONTFREE, symtab);
    let nullloc = setsymtab(
        Some(b"$zero&null"),
        Some(b""),
        0.0,
        NUM | STR | CON | DONTFREE,
        &st,
    );
    *g::nullloc() = nullloc.clone();
    // nullnode = celltonode(nullloc, CCON);  (mutates nullloc: csub = CCON)
    let nn = crate::parse::celltonode(&nullloc, CCON);
    *g::nullnode() = Some(nn);

    // fsloc = setsymtab("FS", " ", 0.0, STR|DONTFREE, symtab);
    let fs = setsymtab(Some(b"FS"), Some(b" "), 0.0, STR | DONTFREE, &st);
    *g::fsloc() = fs.clone();
    // rsloc = setsymtab("RS", "\n", ...)
    let rs = setsymtab(Some(b"RS"), Some(b"\n"), 0.0, STR | DONTFREE, &st);
    *g::rsloc() = rs.clone();
    // ofsloc = setsymtab("OFS", " ", ...)
    let ofs = setsymtab(Some(b"OFS"), Some(b" "), 0.0, STR | DONTFREE, &st);
    *g::ofsloc() = ofs.clone();
    // orsloc = setsymtab("ORS", "\n", ...)
    let ors = setsymtab(Some(b"ORS"), Some(b"\n"), 0.0, STR | DONTFREE, &st);
    *g::orsloc() = ors.clone();
    // OFMT = &setsymtab("OFMT", "%.6g", ...)->sval;  — keep the cell
    let ofmt = setsymtab(Some(b"OFMT"), Some(b"%.6g"), 0.0, STR | DONTFREE, &st);
    *g::ofmtloc() = ofmt.clone();
    // CONVFMT cell, sval "%.6g"
    let convfmt = setsymtab(Some(b"CONVFMT"), Some(b"%.6g"), 0.0, STR | DONTFREE, &st);
    *g::convfmtloc() = convfmt.clone();
    // FILENAME cell, sval ""
    let filename = setsymtab(Some(b"FILENAME"), Some(b""), 0.0, STR | DONTFREE, &st);
    *g::filenamecell() = filename.clone();
    // nfloc = setsymtab("NF", "", 0.0, NUM, symtab);  NF = &nfloc->fval;
    let nf = setsymtab(Some(b"NF"), Some(b""), 0.0, NUM, &st);
    *g::nfloc() = nf.clone();
    let nr = setsymtab(Some(b"NR"), Some(b""), 0.0, NUM, &st);
    *g::nrloc() = nr.clone();
    let fnr = setsymtab(Some(b"FNR"), Some(b""), 0.0, NUM, &st);
    *g::fnrloc() = fnr.clone();
    // subseploc = setsymtab("SUBSEP", "\034", ...)  — byte 0x1c
    let subsep = setsymtab(Some(b"SUBSEP"), Some(b"\x1c"), 0.0, STR | DONTFREE, &st);
    *g::subseploc() = subsep.clone();
    let rstart = setsymtab(Some(b"RSTART"), Some(b""), 0.0, NUM, &st);
    *g::rstartloc() = rstart.clone();
    let rlength = setsymtab(Some(b"RLENGTH"), Some(b""), 0.0, NUM, &st);
    *g::rlengthloc() = rlength.clone();
    // symtabloc = setsymtab("SYMTAB", "", 0.0, ARR, symtab);
    // free(symtabloc->sval); symtabloc->sval = (char *) symtab;  (tran.c:115-117)
    let symtab_cell = setsymtab(Some(b"SYMTAB"), Some(b""), 0.0, ARR, &st);
    symtab_cell.borrow_mut().sval = Sval::Table(st.clone());
    *g::symtabloc() = symtab_cell.clone();
}

/// C `arginit(int ac, char **av)` (tran.c:107-130): set up ARGV and ARGC.
/// main.c calls this with `argv[0] = cmdname` already in place, so `av[0]`
/// is the program name and ARGV[0] is that same name.
pub fn arginit(ac: usize, av: &[Vec<u8>]) {
    let st = g::symtab().clone();

    // ARGC = &setsymtab("ARGC", "", (Awkfloat)ac, NUM, symtab)->fval;
    let argc_cell = setsymtab(Some(b"ARGC"), Some(b""), ac as Awkfloat, NUM, &st);
    *g::argcloc() = argc_cell.clone();

    // cp = setsymtab("ARGV", "", 0.0, ARR, symtab);
    // ap = makesymtab(NSYMTAB);   /* could be (int) ARGC as well */
    // free(cp->sval); cp->sval = (char *) ap;
    let argv_cell = setsymtab(Some(b"ARGV"), Some(b""), 0.0, ARR, &st);
    let argvtab: Array = makesymtab(NSYMTAB as usize);
    argv_cell.borrow_mut().sval = Sval::Table(argvtab.clone());

    // for (i = 0; i < ac; i++) { sprintf(temp, "%d", i);
    //     if (is_number(*av, &result)) setsymtab(temp, *av, result, STR|NUM, ap);
    //     else                         setsymtab(temp, *av, 0.0,     STR,    ap);
    //     av++; }
    for (i, arg) in av.iter().take(ac).enumerate() {
        let name = itoa(i as i32); // C sprintf(temp, "%d", i)
        let mut result = 0.0;
        if crate::lib::is_number(arg, &mut result) {
            setsymtab(Some(&name), Some(arg), result, STR | NUM, &argvtab);
        } else {
            setsymtab(Some(&name), Some(arg), 0.0, STR, &argvtab);
        }
    }

    // C: ARGVcell = cp; (tran.c:129) — record the CELL, not the table: the
    // table inside the cell can be replaced wholesale by awk `delete ARGV`
    // (run.c awkdelete: freesymtab + fresh makesymtab), so lib.c getargv
    // must follow the cell's CURRENT sval; a cached table handle would
    // dangle (upstream 1ced796, issue #229).
    *g::argvcell() = argv_cell.clone();
}

/// C `envinit(char **envp)` (tran.c:132-156): set up ENVIRON from the
/// process environment.  C reads the `environ` array; Rust reads
/// `std::env::vars_os()` (same source, same order).  C's in-place `=`-split
/// and restore is a no-op on the Rust side (no env memory is mutated).
/// Skip rules are ported: an entry without `=` never occurs from vars_os
/// (std splits at the first `=`); an entry with an empty name is skipped
/// (C: `p == *envp`).
pub fn envinit() {
    let st = g::symtab().clone();

    // cp = setsymtab("ENVIRON", "", 0.0, ARR, symtab);
    // ap = makesymtab(NSYMTAB);
    // free(cp->sval); cp->sval = (char *) ap;
    let environ_cell = setsymtab(Some(b"ENVIRON"), Some(b""), 0.0, ARR, &st);
    let envtab: Array = makesymtab(NSYMTAB as usize);
    environ_cell.borrow_mut().sval = Sval::Table(envtab.clone());

    for (name, value) in std::env::vars_os() {
        // C: if ((p = strchr(*envp, '=')) == NULL) continue;
        //     if (p == *envp) continue;   /* no left hand side name */
        if name.is_empty() {
            continue;
        }
        let name_b = name.as_encoded_bytes().to_vec();
        let value_b = value.as_encoded_bytes().to_vec();
        // C: if (is_number(p, &result)) setsymtab(*envp, p, result, STR|NUM, ap);
        //     else                      setsymtab(*envp, p, 0.0,     STR,    ap);
        let mut result = 0.0;
        if crate::lib::is_number(&value_b, &mut result) {
            setsymtab(Some(&name_b), Some(&value_b), result, STR | NUM, &envtab);
        } else {
            setsymtab(Some(&name_b), Some(&value_b), 0.0, STR, &envtab);
        }
    }
}

// ---------------------------------------------------------------------------
// Symbol tables (tran.c:168-305)
// ---------------------------------------------------------------------------

/// C `Array *makesymtab(int n)` (tran.c:168-181): fresh table with `n`
/// buckets.  C FATALs `"out of space in makesymtab"` on allocation failure —
/// unreachable in Rust (allocation failure aborts).
pub fn makesymtab(n: usize) -> Array {
    Rc::new(std::cell::RefCell::new(ArrayInner {
        nelem: 0,
        size: n,
        tab: (0..n).map(|_| None).collect(),
    }))
}

/// C `void freesymtab(Cell *ap)` (tran.c:183-209): free a symbol table.
/// Rust: empty the bucket chains, counting exactly like C (nelem-- per
/// element), warn on the impossible inconsistent count, then leave `ap` as
/// an empty ARR cell (the table Rc stays valid but holds no buckets — C
/// frees the table memory and leaves a dangling pointer; plan §1.3: callers
/// recreate a fresh makesymtab).
pub fn freesymtab(ap: &Cell) {
    if !isarr(ap) {
        return;
    }
    let tp: Array = match &ap.borrow().sval {
        Sval::Table(t) => t.clone(),
        _ => return, // C: tp == NULL → return
    };
    let mut tb = tp.borrow_mut();
    let nbuckets = tb.tab.len();
    for idx in 0..nbuckets {
        let mut cp = tb.tab[idx].take();
        while let Some(c) = cp {
            // C: xfree(cp->nval); if (freeable(cp)) xfree(cp->sval);
            //     (both are no-ops on owned values: dropping c frees them)
            // temp = cp->cnext; free(cp); tp->nelem--;
            let next = c.borrow_mut().cnext.take();
            tb.nelem -= 1;
            cp = next;
        }
    }
    let nelem_left = tb.nelem;
    if nelem_left != 0 {
        drop(tb);
        // WARNING("can't happen: inconsistent element count freeing %s", ap->nval)
        let name = ap.borrow().nval.clone();
        crate::lib::WARNING(
            b"can't happen: inconsistent element count freeing %s",
            &[MsgArg::S(name)],
        );
    } else {
        drop(tb);
    }
    // C frees tp itself; the Rust ArrayInner is kept (empty) because the
    // cell's Sval::Table still holds the Rc.  Plan §1.3 documents that the
    // cell is left as an empty ARR cell.
    tp.borrow_mut().tab.clear();
    tp.borrow_mut().size = 0;
}

/// C `void freeelem(Cell *ap, const char *s)` (tran.c:211-232): remove
/// `ap[s]` from the table (delete `ap["s"]`).
pub fn freeelem(ap: &Cell, s: &[u8]) {
    let tp: Array = match &ap.borrow().sval {
        Sval::Table(t) => t.clone(),
        // C would cast whatever sval holds to Array* and crash; nothing
        // reachable does that (run.c delete paths only call freeelem on
        // array cells) — return quietly.
        _ => return,
    };
    let h = hash(s, tp.borrow().size);
    let mut prev: Option<Cell> = None;
    let mut p: Option<Cell> = tp.borrow().tab[h].clone();
    while let Some(cur) = p {
        if cstr_cmp(s, &cur.borrow().nval) == 0 {
            // C: if (prev == NULL) tp->tab[h] = p->cnext;
            //     else prev->cnext = p->cnext;
            let next = cur.borrow_mut().cnext.take();
            match &prev {
                None => tp.borrow_mut().tab[h] = next,
                Some(pr) => pr.borrow_mut().cnext = next,
            }
            // C: if (freeable(p)) xfree(p->sval); free(p->nval); free(p);
            tp.borrow_mut().nelem -= 1;
            return;
        }
        prev = Some(cur.clone());
        p = cur.borrow().cnext.clone();
    }
}

/// C `Cell *setsymtab(const char *n, const char *s, Awkfloat f, unsigned t,
/// Array *tp)` (tran.c:234-262).
///
/// Exact C semantics: if the name already exists the existing cell is
/// returned unchanged (no value/flag merge in this version — the early
/// return is the whole "merge rule"); otherwise a fresh cell
/// (`csub=CUNK, ctype=OCELL`, nval = copy of `n`, sval = copy of `s` or
/// `""`, fval = f, tval = t) is chained at the head of bucket
/// `hash(n, tp->size)`, with `nelem` growth: when `nelem > FULLTAB*size`
/// the table is rehashed to `GROWTAB*size` buckets *before* the insert
/// (C: tran.c:254-258) — the bucket layout (and therefore `for (i in arr)`
/// iteration order) is observable and is reproduced exactly.
pub fn setsymtab(n: Option<&[u8]>, s: Option<&[u8]>, f: Awkfloat, t: u32, tp: &Array) -> Cell {
    if let Some(nm) = n
        && let Some(p) = lookup(nm, tp)
    {
        // C DPRINTF("setsymtab found %p: n=%s s=\"%s\" f=%g t=%o\n", …)
        return p;
    }
    let nm: &[u8] = n.unwrap_or(b"");
    // C: p = malloc(sizeof *p); if NULL FATAL("out of space for symbol table
    // at %s", n) — unreachable in Rust.
    let p = cell_new();
    {
        let mut b = p.borrow_mut();
        b.nval = tostring(nm);
        b.sval = Sval::Str(tostring(s.unwrap_or(b"")));
        b.fval = f;
        b.tval = Flags(t);
        b.csub = CUNK;
        b.ctype = OCELL;
    }
    let need_rehash = {
        let mut tb = tp.borrow_mut();
        tb.nelem += 1;
        tb.nelem > FULLTAB * tb.size as i32
    };
    if need_rehash {
        rehash(tp);
    }
    let h = hash(nm, tp.borrow().size);
    let mut tb = tp.borrow_mut();
    {
        let mut b = p.borrow_mut();
        b.cnext = tb.tab[h].take();
    }
    tb.tab[h] = Some(p.clone());
    // C DPRINTF("setsymtab set %p: …\n")
    p
}

/// C `int hash(const char *s, int n)` (tran.c:264-271).  `unsigned` (u32)
/// wrapping arithmetic, exactly: `hashval = *s + 31*hashval` mod 2^32 over
/// the NUL-truncated view, then `% n`.
pub fn hash(s: &[u8], n: usize) -> usize {
    let mut hashval: u32 = 0;
    for &b in &s[..cstr_len(s)] {
        hashval = hashval.wrapping_mul(31).wrapping_add(b as u32);
    }
    (hashval % n as u32) as usize
}

/// C `void rehash(Array *tp)` (tran.c:273-293): move every element into a
/// fresh table of `GROWTAB * size` buckets, preserving per-bucket chain
/// order semantics exactly (old buckets walked in ascending order, elements
/// head→tail, each pushed onto the head of its new bucket).  C's failed
/// calloc silently keeps the old table — Rust allocation cannot fail.
pub fn rehash(tp: &Array) {
    let nsz = GROWTAB * tp.borrow().size;
    let mut newtab: Vec<Option<Cell>> = (0..nsz).map(|_| None).collect();
    let old_size = tp.borrow().size;
    for i in 0..old_size {
        let mut chain = tp.borrow_mut().tab[i].take();
        while let Some(cp) = chain {
            // op = cp->cnext; (unhook before re-inserting)
            let op = cp.borrow_mut().cnext.take();
            let nh = hash(&cp.borrow().nval, nsz);
            // cp->cnext = np[nh]; np[nh] = cp;
            let head = newtab[nh].take();
            cp.borrow_mut().cnext = head;
            newtab[nh] = Some(cp);
            chain = op;
        }
    }
    let mut tb = tp.borrow_mut();
    tb.tab = newtab;
    tb.size = nsz;
}

/// C `Cell *lookup(const char *s, Array *tp)` (tran.c:295-305).
pub fn lookup(s: &[u8], tp: &Array) -> Option<Cell> {
    let h = hash(s, tp.borrow().size);
    let mut p: Option<Cell> = tp.borrow().tab[h].clone();
    while let Some(c) = p {
        if cstr_cmp(s, &c.borrow().nval) == 0 {
            return Some(c);
        }
        p = c.borrow().cnext.clone();
    }
    None
}

// ---------------------------------------------------------------------------
// Cell value get/set (tran.c:307-419) + string conversions (tran.c:431-530)
// ---------------------------------------------------------------------------

/// C `Awkfloat setfval(Cell *vp, Awkfloat f)` (tran.c:307-341).
///
/// Ported side effects, in C order:
/// - `f += 0.0` normalises -0.0 → +0.0 (and the `f == -0` guard is kept);
/// - a cell with neither NUM nor STR is a `funnyvar(vp, "assign to")`;
/// - `$n` field cells: `donerec = false`, `newfld(atoi(nval))` when the
///   field number exceeds `*NF` (raw fval read — C `> *NF`);
/// - the NF cell (`vp == g::nfloc`): `donerec = false`, `setlastfld(f)`;
/// - `$0` (isrec): `donefld = false; donerec = true; savefs()`;
/// - the OFS cell (`vp == g::ofsloc`): `recbld()` when `!donerec`;
/// - tval: STR|CONVC|CONVO cleared, NUM set, fmt cleared.
pub fn setfval(vp: &Cell, mut f: Awkfloat) -> Awkfloat {
    f += 0.0; // C: normalise negative zero to positive zero

    let nfl = g::nfloc().clone();
    let ofsl = g::ofsloc().clone();

    let t0 = vp.borrow().tval.0;
    if t0 & (NUM | STR) == 0 {
        funnyvar(vp, b"assign to");
    }
    if isfld(vp) {
        *g::donerec() = false; // mark $0 invalid
        let fldno = atoi(&vp.borrow().nval);
        if (fldno as Awkfloat) > nfl.borrow().fval {
            crate::lib::newfld(fldno);
        }
    } else if Rc::ptr_eq(vp, &nfl) {
        *g::donerec() = false; // mark $0 invalid
        crate::lib::setlastfld(f as i32);
    } else if isrec(vp) {
        *g::donefld() = false; // mark $1... invalid
        *g::donerec() = true;
        crate::lib::savefs();
    } else if Rc::ptr_eq(vp, &ofsl) && !*g::donerec() {
        crate::lib::recbld();
    }
    {
        let mut b = vp.borrow_mut();
        // C: if (freeable(vp)) xfree(vp->sval);  — overwriting drops the
        // old string value.
        b.tval = Flags((b.tval.0 & !(STR | CONVC | CONVO)) | NUM); // mark string invalid, number ok
        b.fmt = None;
        if f == -0.0 {
            // C: if (f == -0) /* who would have thought this possible? */ f = 0;
            f = 0.0;
        }
        b.fval = f;
    }
    f
}

/// C `void funnyvar(Cell *vp, const char *rw)` (tran.c:343-351): array and
/// function cells are FATAL; anything else without NUM|STR gets a WARNING
/// with the C catalog text (t=%o renders the octal tval).
pub fn funnyvar(vp: &Cell, rw: &[u8]) {
    if isarr(vp) {
        // FATAL("can't %s %s; it's an array name.", rw, vp->nval)
        let nv = vp.borrow().nval.clone();
        crate::lib::FATAL(
            b"can't %s %s; it's an array name.",
            &[MsgArg::S(rw.to_vec()), MsgArg::S(nv)],
        );
    }
    if vp.borrow().tval.has(FCN) {
        // FATAL("can't %s %s; it's a function.", rw, vp->nval)
        let nv = vp.borrow().nval.clone();
        crate::lib::FATAL(
            b"can't %s %s; it's a function.",
            &[MsgArg::S(rw.to_vec()), MsgArg::S(nv)],
        );
    }
    // WARNING("funny variable %p: n=%s s=\"%s\" f=%g t=%o",
    //         (void*)vp, vp->nval, vp->sval, vp->fval, vp->tval)
    let nv = vp.borrow().nval.clone();
    let sv = match &vp.borrow().sval {
        Sval::Str(s) => s.clone(),
        _ => BStr::new(),
    };
    let fv = vp.borrow().fval;
    let tv = vp.borrow().tval.0;
    crate::lib::WARNING(
        b"funny variable %p: n=%s s=\"%s\" f=%g t=%o",
        &[
            MsgArg::P(Rc::as_ptr(vp) as u64),
            MsgArg::S(nv),
            MsgArg::S(sv),
            MsgArg::F(fv),
            MsgArg::O(tv),
        ],
    );
}

/// C `char *setsval(Cell *vp, const char *s)` (tran.c:341-386).
///
/// Ported side effects, in C order: `funnyvar(vp,"assign to")` when the
/// cell has neither NUM nor STR; under `--csv`, a WARNING when `vp` is the
/// RS or FS cell (C tran.c:351-354 — csv mode ignores both, so assigning
/// them is "dangerous"); field/`$0`/OFS side effects identical to
/// setfval; the new string is copied *before* the old one is dropped (the
/// C `t = s ? tostring(s) : tostring("")` self-assignment ordering); then
/// NUM|DONTFREE|CONVC|CONVO cleared (DONTFREE now unconditionally, per the
/// May-2022 leak fix, C tran.c:368), STR set, fmt cleared, sval replaced;
/// finally an NF-cell assignment re-reads the numeric value
/// (`getfval`) and calls `setlastfld`.
pub fn setsval(vp: &Cell, s: &[u8]) -> BStr {
    // C: t = s ? tostring(s) : tostring("");   — copied before any xfree of
    // vp->sval below, in case s aliases vp's own string (self-assignment).
    let t = tostring(s);

    let nfl = g::nfloc().clone();
    let ofsl = g::ofsloc().clone();

    let t0 = vp.borrow().tval.0;
    if t0 & (NUM | STR) == 0 {
        funnyvar(vp, b"assign to");
    }
    // C tran.c:351-354: under --csv the record reader and field splitter
    // ignore RS/FS, so assigning either is almost certainly a mistake —
    // WARN (the assignment still goes through, exactly like C).
    if *g::csv() {
        let rsl = g::rsloc().clone();
        if Rc::ptr_eq(vp, &rsl) {
            crate::lib::WARNING(b"danger: don't set RS when --csv is in effect", &[]);
        }
        let fsl = g::fsloc().clone();
        if Rc::ptr_eq(vp, &fsl) {
            crate::lib::WARNING(b"danger: don't set FS when --csv is in effect", &[]);
        }
    }
    if isfld(vp) {
        *g::donerec() = false; // mark $0 invalid
        let fldno = atoi(&vp.borrow().nval);
        if (fldno as Awkfloat) > nfl.borrow().fval {
            crate::lib::newfld(fldno);
        }
    } else if isrec(vp) {
        *g::donefld() = false; // mark $1... invalid
        *g::donerec() = true;
        crate::lib::savefs();
    } else if Rc::ptr_eq(vp, &ofsl) && !*g::donerec() {
        crate::lib::recbld();
    }
    {
        let mut b = vp.borrow_mut();
        // C: if (freeable(vp)) xfree(vp->sval);  — overwrite below drops it.
        // C tran.c:368: vp->tval &= ~(NUM|DONTFREE|CONVC|CONVO) — since the
        // May-2022 leak fix DONTFREE is cleared unconditionally (the old
        // `setfree(vp)` call that re-asserted it on the eight built-in
        // string-view cells is gone).
        b.tval = Flags((b.tval.0 & !(NUM | DONTFREE | CONVC | CONVO)) | STR);
        b.fmt = None;
    }
    vp.borrow_mut().sval = Sval::Str(t.clone());
    if Rc::ptr_eq(vp, &nfl) {
        *g::donerec() = false; // mark $0 invalid
        let f = getfval(vp);
        crate::lib::setlastfld(f as i32);
    }
    t
}

/// C `Awkfloat getfval(Cell *vp)` (tran.c:397-419).  The lazy field/$0
/// rebuilds and the is_valid_number string→number conversion (trailing junk
/// allowed; NUM set "sparingly" — only when the whole string converted and
/// the cell is not a CON).
pub fn getfval(vp: &Cell) -> Awkfloat {
    let mut t = vp.borrow().tval.0;
    if t & (NUM | STR) == 0 {
        funnyvar(vp, b"read value of");
    }
    if isfld(vp) && !*g::donefld() {
        crate::lib::fldbld();
        t = vp.borrow().tval.0;
    } else if isrec(vp) && !*g::donerec() {
        crate::lib::recbld();
        t = vp.borrow().tval.0;
    }
    if !isnum_bit(t) {
        // C: is_valid_number(vp->sval, true, &no_trailing, &fval)
        let sv = match &vp.borrow().sval {
            Sval::Str(s) => s.clone(),
            _ => BStr::new(),
        };
        let mut fval: Awkfloat = 0.0;
        let mut no_trailing = false;
        if crate::lib::is_valid_number(&sv, true, &mut no_trailing, &mut fval) {
            let mut b = vp.borrow_mut();
            b.fval = fval;
            if no_trailing && !b.tval.has(CON) {
                b.tval = Flags(b.tval.0 | NUM); // make NUM only sparingly
            }
        } else {
            vp.borrow_mut().fval = 0.0;
        }
    }
    vp.borrow().fval
}

/// C `static const char *get_inf_nan(double d)` (tran.c:421-429): the
/// *signed* spellings `-inf/+inf/-nan/+nan` C copies verbatim instead of
/// snprintf'ing (verified against the reference binary: `print 2^1024` →
/// `+inf`, `-2^1024` → `-inf`).
fn get_inf_nan(d: f64) -> Option<&'static [u8]> {
    if d.is_infinite() {
        Some(if d < 0.0 { b"-inf" } else { b"+inf" })
    } else if d.is_nan() {
        Some(if d.is_sign_negative() {
            b"-nan"
        } else {
            b"+nan"
        })
    } else {
        None
    }
}

/// C macro `update_str_val(vp)` (tran.c:468-481): convert `vp->fval` to a
/// string — specials via [`get_inf_nan`], integral values (C `modf(f,&d)==0`)
/// via `%.30g`, everything else via the current conversion format — store it
/// as the cell's sval, clear DONTFREE and set STR.  C renders into a 256
/// byte stack buffer (`snprintf(s, sizeof s, …)`), so output is truncated
/// at 255 bytes; that cap is reproduced.  The CONVC/CONVO bookkeeping and
/// the `fmt` field are updated by the caller ([`get_str_val`]) exactly as in
/// C.
fn update_str_val(vp: &Cell, fmt_bytes: &[u8]) -> BStr {
    let fval = vp.borrow().fval;
    let bytes: BStr = match get_inf_nan(fval) {
        Some(p) => p.to_vec(),
        None => {
            let rendered = if fval.fract() == 0.0 {
                // C: snprintf(s, sizeof s, "%.30g", vp->fval)
                printfmt::render(b"%.30g", &Arg::F(fval))
            } else {
                // C: snprintf(s, sizeof s, *fmt, vp->fval) — *fmt is the
                // whole OFMT/CONVFMT text, which may carry literal bytes
                // around the numeric directive (e.g. OFMT = ">>%.6g<<"),
                // so a full-format render is needed (printfmt::render is
                // single-directive only).
                printfmt::render_awk_format(fmt_bytes, fval)
            };
            // C: char s[256]; snprintf caps the content at 255 bytes.
            let n = rendered.len().min(255);
            rendered[..n].to_vec()
        }
    };
    let mut b = vp.borrow_mut();
    b.sval = Sval::Str(bytes.clone());
    b.tval = Flags((b.tval.0 & !DONTFREE) | STR);
    bytes
}

/// Set the CONVC/CONVO conversion bookkeeping + stored fmt text after a
/// (re)conversion — C tran.c:485-493 / 502-513 (`vp->fmt = *fmt` stores the
/// format *text*; re-conversion compares values, plan §1).
fn set_conv_bits(vp: &Cell, ofmt_path: bool, fmt_text: &[u8]) {
    let mut b = vp.borrow_mut();
    let t = b.tval.0;
    b.tval = if ofmt_path {
        Flags((t & !CONVC) | CONVO)
    } else {
        Flags((t & !CONVO) | CONVC)
    };
    b.fmt = Some(fmt_text.to_vec());
}

/// C `static char *get_str_val(Cell *vp, char **fmt)` (tran.c:431-520):
/// getsval (CONVFMT) and getpssval (OFMT) share this.  `ofmt_path` says
/// which conversion format applies (C distinguishes by the `fmt == OFMT`
/// pointer test on the char** — the *text* is read from the OFMT/CONVFMT
/// cell via the g views, tran.c:522-530).
///
/// Re-conversion rule (C tran.c:483-515): a value that is not yet a string
/// is converted now; an existing string is re-converted only when it is a
/// number-conversion product (has the STR bit but no DONTFREE, is NUM, and
/// is not a field) and the *other* conversion path produced it (CONVC when
/// reading via OFMT, CONVO when reading via CONVFMT) or the stored fmt text
/// differs from the current one.
fn get_str_val(vp: &Cell, ofmt_path: bool) -> BStr {
    let mut t = vp.borrow().tval.0;
    if t & (NUM | STR) == 0 {
        funnyvar(vp, b"read value of");
    }
    if isfld(vp) && !*g::donefld() {
        crate::lib::fldbld();
        t = vp.borrow().tval.0;
    } else if isrec(vp) && !*g::donerec() {
        crate::lib::recbld();
        t = vp.borrow().tval.0;
    }
    // C *fmt: the current OFMT / CONVFMT cell sval text.
    let fmt_text: BStr = if ofmt_path { g::ofmt() } else { g::convfmt() };

    if !isstr_bit(t) {
        // C: if (isstr(vp) == 0) { update_str_val(vp); …convc/convo…;
        //     vp->fmt = *fmt; }
        update_str_val(vp, &fmt_text);
        set_conv_bits(vp, ofmt_path, &fmt_text);
    } else if t & DONTFREE != 0 || !isnum_bit(t) || t & FLD != 0 {
        // C: goto done — string stands (fields, DONTFREE strings, and
        // string-only values are never re-converted).
    } else {
        // C: isstr && isnum && !DONTFREE && !isfld
        let stored_fmt = vp.borrow().fmt.clone();
        let redo = if ofmt_path {
            // OFMT: redo when converted via CONVFMT, or via OFMT with a
            // different format text.
            t & CONVC != 0 || (t & CONVO != 0 && stored_fmt.as_deref() != Some(fmt_text.as_slice()))
        } else {
            // CONVFMT
            t & CONVO != 0 || (t & CONVC != 0 && stored_fmt.as_deref() != Some(fmt_text.as_slice()))
        };
        if redo {
            update_str_val(vp, &fmt_text);
            set_conv_bits(vp, ofmt_path, &fmt_text);
        }
    }
    match &vp.borrow().sval {
        Sval::Str(s) => s.clone(),
        _ => BStr::new(),
    }
}

/// tval bit helper: C `isstr(vp)` on a raw flag word.
fn isstr_bit(t: u32) -> bool {
    t & STR != 0
}

/// tval bit helper: C `isnum(vp)` on a raw flag word.
fn isnum_bit(t: u32) -> bool {
    t & NUM != 0
}

/// C `char *getsval(Cell *vp)` (tran.c:522-525) — string value via CONVFMT.
pub fn getsval(vp: &Cell) -> BStr {
    get_str_val(vp, false)
}

/// C `char *getpssval(Cell *vp)` (tran.c:527-530) — string value via OFMT
/// (for print).
pub fn getpssval(vp: &Cell) -> BStr {
    get_str_val(vp, true)
}

// ---------------------------------------------------------------------------
// String helpers (tran.c:533-575)
// ---------------------------------------------------------------------------

/// C `char *tostring(const char *s)` (tran.c:533-539): C `strdup` of the
/// NUL-truncated view.  C FATALs `"out of space in tostring on %s"` when
/// strdup fails — unreachable in Rust (allocation failure aborts).
pub fn tostring(s: &[u8]) -> BStr {
    to_c_string_bytes(s)
}

/// C `char *tostringN(const char *s, size_t n)` (tran.c:541-550): C copies
/// with `strcpy`, i.e. NUL-truncated regardless of `n` (which only sizes the
/// allocation).  Plan §14.1 signature: `tostringN(s: &[u8]) -> BStr`.
#[allow(non_snake_case)] // C name verbatim (like g.rs's C-verbatim accessors)
pub fn tostringN(s: &[u8]) -> BStr {
    to_c_string_bytes(s)
}

/// C `Cell *catstr(Cell *a, Cell *b)` (tran.c:552-575): concatenate the
/// string values of two cells and intern the result as a string constant.
/// Per lex.c's string convention the *name* is the concatenation plus a
/// trailing space (`"xx "`), the sval is the bare concatenation, and the
/// cell (CON|STR|DONTFREE) lives in the main symtab — repeated
/// concatenations of the same pieces return the same cell (setsymtab
/// early-return).  Used by awkgram.y `string STRING { $$ = catstr($1,$2); }`.
pub fn catstr(a: &Cell, b: &Cell) -> Cell {
    let sa = getsval(a);
    let sb = getsval(b);
    // C: l = strlen(sa)+strlen(sb)+1; p = malloc(l); snprintf(p,l,"%s%s",sa,sb)
    //     (FATAL "out of space concatenating %s and %s" — unreachable)
    let mut p: BStr = BStr::with_capacity(cstr_len(&sa) + cstr_len(&sb));
    p.extend_from_slice(&sa[..cstr_len(&sa)]);
    p.extend_from_slice(&sb[..cstr_len(&sb)]);
    // C: l++; newbuf = malloc(l); snprintf(newbuf,l,"%s ",p)
    let mut newbuf: BStr = p.clone();
    newbuf.push(b' ');
    // C: c = setsymtab(newbuf, p, 0.0, CON|STR|DONTFREE, symtab);
    let st = g::symtab().clone();
    setsymtab(Some(&newbuf), Some(&p), 0.0, CON | STR | DONTFREE, &st)
}

// ---------------------------------------------------------------------------
// qstring / flags2str (tran.c:577-658)
// ---------------------------------------------------------------------------

/// C `char *qstring(const char *is, int delim)` (tran.c:577-624): collect a
/// string up to the next `delim`, processing awk backslash escapes (`\n \t
/// \b \f \r \v \a \\` and up-to-3-digit octal escapes; a backslash at the
/// end of the input yields a literal backslash; unknown escapes drop the
/// backslash).  A raw newline is a SYNTAX error (`"newline in string
/// %.20s..."`).  Callers always pass `delim == '\0'` (main.c:218 for -F,
/// lib.c:307 setclvar), which terminates at the C-string NUL.
///
/// Escapes in the *output* are verified against the reference binary via
/// `-F` (see the unit tests).
pub fn qstring(is: &[u8], delim: u8) -> BStr {
    let n = is.len();
    let mut out: Vec<u8> = Vec::with_capacity(n + 2);
    // C walks a NUL-terminated char*; index s over the view with the byte
    // after the end reading as the terminating NUL.
    let mut s = 0usize;
    loop {
        let c: u8 = if s < n { is[s] } else { 0 }; // C: (c = *s)
        if c == delim {
            break;
        }
        if c == b'\n' {
            // SYNTAX("newline in string %.20s...", is) — C 60447af dropped the
            // redundant `const char *os = is` temp; message arg is the input.
            crate::lib::SYNTAX(b"newline in string %.20s...", &[MsgArg::S(is.to_vec())]);
        } else if c != b'\\' {
            out.push(c);
            // C with delim != 0 would read past the terminating NUL here
            // (UB).  All callers use delim == 0, where the test above
            // breaks first; guard against running past the view.
            if s >= n && delim != 0 {
                break;
            }
        } else {
            // \something
            s += 1;
            let c: u8 = if s < n { is[s] } else { 0 }; // C: c = *++s
            if c == 0 {
                // \ at end
                out.push(b'\\');
                break;
            }
            match c {
                b'\\' => out.push(b'\\'),
                b'n' => out.push(b'\n'),
                b't' => out.push(b'\t'),
                b'b' => out.push(b'\x08'),
                b'f' => out.push(b'\x0c'),
                b'r' => out.push(b'\r'),
                b'v' => out.push(b'\x0b'),
                b'a' => out.push(b'\x07'),
                _ => {
                    if !crate::types::cenv::isdigit(c) {
                        // C: default: if (!isdigit(c)) { *bp++ = c; break; }
                        // — the break exits the *switch*; scanning continues.
                        out.push(c);
                    } else {
                        // up to 3 octal digits
                        let mut v: u32 = (c - b'0') as u32;
                        if s + 1 < n && isdigit_u8(is[s + 1]) {
                            s += 1;
                            v = 8 * v + (is[s] - b'0') as u32;
                            if s + 1 < n && isdigit_u8(is[s + 1]) {
                                s += 1;
                                v = 8 * v + (is[s] - b'0') as u32;
                            }
                        }
                        out.push(v as u8);
                    }
                }
            }
        }
        s += 1;
    }
    out
}

/// Byte `isdigit` in the active locale (C calls `isdigit(c)` on an
/// `uschar`), via the cenv shim.
fn isdigit_u8(c: u8) -> bool {
    crate::types::cenv::isdigit(c)
}

/// C `const char *flags2str(int flags)` (tran.c:626-658): names of the set
/// tval bits, `|`-separated, in the fixed order NUM|STR|DONTFREE|CON|ARR|
/// FCN|FLD|REC|CONVC|CONVO.
pub fn flags2str(flags: u32) -> BStr {
    const FLAGTAB: [(u32, &[u8]); 10] = [
        (NUM, b"NUM"),
        (STR, b"STR"),
        (DONTFREE, b"DONTFREE"),
        (CON, b"CON"),
        (ARR, b"ARR"),
        (FCN, b"FCN"),
        (FLD, b"FLD"),
        (REC, b"REC"),
        (CONVC, b"CONVC"),
        (CONVO, b"CONVO"),
    ];
    let mut buf: Vec<u8> = Vec::with_capacity(64);
    for (value, name) in FLAGTAB {
        if flags & value != 0 {
            if !buf.is_empty() {
                buf.push(b'|'); // C: if (cp > buf) *cp++ = '|';
            }
            buf.extend_from_slice(name);
        }
    }
    buf
}

// ---------------------------------------------------------------------------
// small helpers
// ---------------------------------------------------------------------------

/// C `atoi` (stdlib) on a byte view: ws*, sign, digits.  Used only on field
/// numbers (`vp->nval` of FLD cells), which are plain decimals.
fn atoi(s: &[u8]) -> i32 {
    let s = &s[..cstr_len(s)];
    let mut i = 0;
    while i < s.len() && crate::types::cenv::isspace(s[i]) {
        i += 1;
    }
    let mut neg = false;
    if i < s.len() && (s[i] == b'+' || s[i] == b'-') {
        neg = s[i] == b'-';
        i += 1;
    }
    let mut v: i64 = 0;
    while i < s.len() && isdigit_u8(s[i]) {
        v = v * 10 + (s[i] - b'0') as i64;
        i += 1;
    }
    (if neg { -v } else { v }) as i32
}

/// C `sprintf(temp, "%d", i)` — the ARGV index name.
fn itoa(i: i32) -> BStr {
    i.to_string().into_bytes()
}

#[cfg(test)]
mod tests {
    //! Unit tests whose behaviour is decidable without the lib.rs/parse.rs
    //! implementations (they run both in the scratch verification crate and
    //! in the final workspace crate).  Golden values were generated from the
    //! C sources: hash/flags2str/qstring from verbatim copies of the C
    //! functions (/tmp/chorus/tran_goldens), number→string conversions from
    //! the reference binary /tmp/chorus/awkbuild/a.out.

    use super::*;
    use crate::types::freeable;
    use crate::types::{Sval, cstr_len};
    use std::rc::Rc;

    /// Fresh per-test interpreter state on this thread: main.c:142 does
    /// `symtab = makesymtab(NSYMTAB/NSYMTAB)` before anything else.
    fn fresh_symtab() -> Array {
        let t = makesymtab(1);
        *g::symtab() = t.clone();
        t
    }

    #[test]
    fn hash_matches_c() {
        // Goldens from the C function (u32 wrapping arithmetic), sizes 4/16.
        let v = |s: &str, n: usize| hash(s.as_bytes(), n);
        assert_eq!(v("", 4), 0);
        assert_eq!(v("FS", 4), 1);
        assert_eq!(v("RS", 4), 1);
        assert_eq!(v("OFS", 4), 0);
        assert_eq!(v("NF", 4), 0);
        assert_eq!(v("NR", 4), 0);
        assert_eq!(v("FNR", 4), 2);
        assert_eq!(v("SUBSEP", 4), 2);
        assert_eq!(v("SYMTAB", 4), 2);
        assert_eq!(v("ARGV", 4), 0);
        assert_eq!(v("ENVIRON", 4), 1);
        assert_eq!(v("ARGC", 4), 1);
        assert_eq!(v("0", 4), 0);
        assert_eq!(v("$zero&null", 4), 1);
        assert_eq!(v("OFMT", 4), 2);
        assert_eq!(v("CONVFMT", 4), 1);
        assert_eq!(v("FILENAME", 4), 3);
        assert_eq!(v("hello", 4), 2);
        assert_eq!(v("world", 4), 2);
        assert_eq!(v("abcdefghijklmnopqrstuvwxyz", 4), 1);
        assert_eq!(v("0123456789", 4), 1);
        assert_eq!(v("RS", 16), 1);
        assert_eq!(v("$zero&null", 16), 1);
        assert_eq!(v("hello", 16), 2);
        assert_eq!(v("world", 16), 2);
        // 1024-bucket goldens (include the u32 wrap case)
        assert_eq!(v("FS", 1024), 205);
        assert_eq!(v("RS", 1024), 577);
        assert_eq!(v("SUBSEP", 1024), 542);
        assert_eq!(v("SYMTAB", 1024), 878);
        assert_eq!(v("FILENAME", 1024), 519);
        assert_eq!(v("hello", 1024), 210);
        assert_eq!(v("world", 1024), 914);
        assert_eq!(v("abcdefghijklmnopqrstuvwxyz", 1024), 429);
        assert_eq!(v("0123456789", 1024), 517);
        assert_eq!(
            v("a very long name that keeps hashing for a while", 1024),
            64
        );
    }

    #[test]
    fn flags2str_exact_output() {
        // Goldens from the C flags2str.
        assert_eq!(flags2str(0), b"");
        assert_eq!(flags2str(NUM), b"NUM");
        assert_eq!(flags2str(STR), b"STR");
        assert_eq!(flags2str(DONTFREE), b"DONTFREE");
        assert_eq!(flags2str(NUM | STR), b"NUM|STR");
        assert_eq!(flags2str(STR | DONTFREE), b"STR|DONTFREE");
        assert_eq!(
            flags2str(NUM | STR | CON | DONTFREE),
            b"NUM|STR|DONTFREE|CON"
        );
        assert_eq!(flags2str(ARR), b"ARR");
        assert_eq!(flags2str(CONVC | CONVO), b"CONVC|CONVO");
        assert_eq!(flags2str(FLD | REC), b"FLD|REC");
        assert_eq!(
            flags2str(NUM | STR | DONTFREE | CON | ARR | FCN | FLD | REC | CONVC | CONVO),
            b"NUM|STR|DONTFREE|CON|ARR|FCN|FLD|REC|CONVC|CONVO"
        );
        assert_eq!(flags2str(CON | CONVC), b"CON|CONVC");
    }

    #[test]
    fn qstring_escape_outputs() {
        // Goldens from the C qstring via the reference binary (-F goes
        // through qstring with delim '\0'; escapes verified byte-for-byte
        // with od) and from the verbatim C copy in /tmp/chorus/tran_goldens.
        let q = |s: &str| qstring(s.as_bytes(), 0);
        assert_eq!(q("abc"), b"abc");
        assert_eq!(q("a\\nb"), b"a\nb");
        assert_eq!(q("a\\tb"), b"a\tb");
        assert_eq!(q("a\\bb"), b"a\x08b");
        assert_eq!(q("a\\fb"), b"a\x0cb");
        assert_eq!(q("a\\rb"), b"a\rb");
        assert_eq!(q("a\\vb"), b"a\x0bb");
        assert_eq!(q("a\\ab"), b"a\x07b");
        assert_eq!(q("a\\\\b"), b"a\\b");
        assert_eq!(q("a\\q\\!b"), b"aq!b");
        assert_eq!(q("\\141"), b"a"); // octal, 3 digits
        assert_eq!(q("\\14x"), b"\x0cx"); // octal, 2 digits then 'x'
        assert_eq!(q("\\1"), b"\x01"); // octal, 1 digit
        assert_eq!(q("\\0"), b"\0"); // octal 0 — output holds a NUL byte
        assert_eq!(q("a\\"), b"a\\"); // backslash at end
        assert_eq!(q("\\"), b"\\");
        assert_eq!(q(""), b"");
        assert_eq!(q("a\\141b\\n"), b"aab\n");
        assert_eq!(q("x\\141"), b"xa");
        assert_eq!(q("\\\\"), b"\\");
        // -F golden from the reference binary: -F 'x\ty' → bytes 78 09 79
        assert_eq!(q("x\\ty"), b"x\ty");
        // -F 'a\141b' → bytes 61 61 62
        assert_eq!(q("a\\141b"), b"aab");
        // -F '\\\\' (two backslashes) → 5c 5c
        assert_eq!(q("\\\\\\\\"), b"\\\\");
    }

    #[test]
    fn qstring_stops_at_delim() {
        // delim '\0' terminates at the C-string end even mid-view.
        assert_eq!(qstring(b"ab\0cd", 0), b"ab");
        // non-zero delim: stops at the delimiter, backslash handling as in C
        assert_eq!(qstring(b"a\"b", b'"'), b"a");
        assert_eq!(qstring(b"a\\\"b\"x", b'"'), b"a\"b");
        // a raw newline triggers the SYNTAX path (crate::lib in the real
        // crate; the scratch stub prints) and is NOT copied — scanning
        // continues past it, like C.
        assert_eq!(qstring(b"a\nb", 0), b"ab");
    }

    #[test]
    fn setsymtab_early_return_and_growth() {
        let st = fresh_symtab();
        assert_eq!(st.borrow().size, 1);
        // C growth rule: after nelem++ , nelem > 2*size triggers rehash ×4.
        // Sizes: 1 → (3rd insert) 4 → (9th insert) 16 → (33rd insert) 64.
        let mut cells = Vec::new();
        for i in 0..33 {
            let name = format!("v{}", i);
            let c = setsymtab(Some(name.as_bytes()), Some(b"x"), i as f64, NUM | STR, &st);
            cells.push(c);
            let sz = st.borrow().size;
            if i == 2 {
                assert_eq!(sz, 4, "rehash to 4 after 3rd insert");
            } else if i == 8 {
                assert_eq!(sz, 16, "rehash to 16 after 9th insert");
            }
        }
        assert_eq!(st.borrow().nelem, 33);
        assert_eq!(st.borrow().size, 64, "rehash to 64 after 33rd insert");

        // early return: same Rc, value untouched
        let dup = setsymtab(Some(b"v5"), Some(b"CHANGED"), 99.0, STR, &st);
        assert!(Rc::ptr_eq(&dup, &cells[5]));
        assert!(matches!(&dup.borrow().sval, Sval::Str(s) if s == b"x"));
        assert_eq!(dup.borrow().fval, 5.0);
        assert_eq!(dup.borrow().tval.0, NUM | STR);

        // every element reachable through lookup with the right cell
        for (i, cell) in cells.iter().enumerate() {
            let name = format!("v{}", i);
            let l = lookup(name.as_bytes(), &st).expect("lookup hit");
            assert!(Rc::ptr_eq(&l, cell));
        }
        assert!(lookup(b"v33", &st).is_none());
        assert!(lookup(b"", &st).is_none());
    }

    #[test]
    fn freeelem_unlinks_and_counts() {
        let st = fresh_symtab();
        let names: Vec<String> = (0..12).map(|i| format!("k{}", i)).collect();
        let mut cells = Vec::new();
        for n in &names {
            cells.push(setsymtab(Some(n.as_bytes()), Some(b"v"), 0.0, STR, &st));
        }
        let nelem0 = st.borrow().nelem;

        // build an array cell wrapping a table to test freeelem on
        let ap = cell_new();
        ap.borrow_mut().tval = Flags(ARR);
        ap.borrow_mut().sval = Sval::Table(st.clone());

        // remove a middle element (k5) and a head-of-bucket element
        freeelem(&ap, b"k5");
        assert!(lookup(b"k5", &st).is_none());
        assert_eq!(st.borrow().nelem, nelem0 - 1);
        for (i, n) in names.iter().enumerate() {
            if i != 5 {
                let l = lookup(n.as_bytes(), &st).expect("still present");
                assert!(Rc::ptr_eq(&l, &cells[i]));
            }
        }
        freeelem(&ap, b"no-such");
        assert_eq!(st.borrow().nelem, nelem0 - 1);
    }

    #[test]
    fn freesymtab_empties_table() {
        let st = fresh_symtab();
        for i in 0..7 {
            let name = format!("f{}", i);
            setsymtab(Some(name.as_bytes()), Some(b"v"), 0.0, STR, &st);
        }
        assert_eq!(st.borrow().nelem, 7);
        freesymtab(&ap_of(&st));
        assert_eq!(st.borrow().nelem, 0);
        assert!(st.borrow().tab.iter().all(|b| b.is_none()));
        // non-array cell: no-op
        let plain = cell_new();
        freesymtab(&plain);
    }

    fn ap_of(t: &Array) -> Cell {
        let ap = cell_new();
        ap.borrow_mut().tval = Flags(ARR);
        ap.borrow_mut().sval = Sval::Table(t.clone());
        ap
    }

    #[test]
    fn syminit_installs_specials() {
        let st = fresh_symtab();
        syminit();

        // loc globals ARE the symtab cells (C pointer identity)
        let fs = g::fsloc().clone();
        assert!(Rc::ptr_eq(&fs, &lookup(b"FS", &st).unwrap()));
        assert_eq!(&*g::fs(), b" ");
        assert_eq!(&*g::rs(), b"\n");
        assert_eq!(&*g::ofs(), b" ");
        assert_eq!(&*g::ors(), b"\n");
        assert_eq!(&*g::ofmt(), b"%.6g");
        assert_eq!(&*g::convfmt(), b"%.6g");
        assert_eq!(&*g::filename_str(), b"");
        assert_eq!(&*g::subsep(), b"\x1c"); // "\034"

        let fsb = fs.borrow();
        assert_eq!(fsb.tval.0, STR | DONTFREE);
        assert_eq!(fsb.nval, b"FS");
        assert!(matches!(&fsb.sval, Sval::Str(s) if s == b" "));
        drop(fsb);

        // numeric specials
        assert_eq!(g::nf(), 0.0);
        let nf = g::nfloc().clone();
        let nfb = nf.borrow();
        assert_eq!(nfb.tval.0, NUM);
        assert_eq!(nfb.nval, b"NF");
        assert!(matches!(&nfb.sval, Sval::Str(s) if s.is_empty()));
        drop(nfb);
        assert_eq!(g::nr(), 0.0);
        assert_eq!(g::fnr(), 0.0);
        assert_eq!(g::rstart(), 0.0);
        assert_eq!(g::rlength(), 0.0);

        // literal0 / nullloc / nullnode
        let lit = g::literal0().clone();
        let litb = lit.borrow();
        assert_eq!(litb.nval, b"0");
        assert!(matches!(&litb.sval, Sval::Str(s) if s == b"0"));
        assert_eq!(litb.tval.0, NUM | STR | CON | DONTFREE);
        drop(litb);
        let nul = g::nullloc().clone();
        let nulb = nul.borrow();
        assert_eq!(nulb.nval, b"$zero&null");
        assert_eq!(nulb.csub, CCON); // celltonode(nullloc, CCON) set it
        assert_eq!(nulb.tval.0, NUM | STR | CON | DONTFREE);
        drop(nulb);
        assert!(g::nullnode().is_some());

        // SYMTAB cell aliases the main table
        let stloc = g::symtabloc().clone();
        assert!(Rc::ptr_eq(&stloc, &lookup(b"SYMTAB", &st).unwrap()));
        match &stloc.borrow().sval {
            Sval::Table(t) => assert!(Rc::ptr_eq(t, &st)),
            _ => panic!("SYMTAB cell must hold the main table"),
        }
    }

    #[test]
    fn arginit_builds_argv_and_argc() {
        let st = fresh_symtab();
        let av: Vec<Vec<u8>> = vec![b"awk".to_vec(), b"1".to_vec(), b"two".to_vec()];
        arginit(av.len(), &av);

        assert_eq!(g::argc(), 3.0);
        let argc_cell = g::argcloc().clone();
        assert!(Rc::ptr_eq(&argc_cell, &lookup(b"ARGC", &st).unwrap()));

        // g::argvcell holds the ARGV *cell* (tran.c:129 `ARGVcell = cp`),
        // which is exactly the main-symtab cell for "ARGV".
        let argv_cell = lookup(b"ARGV", &st).unwrap();
        let gcell = g::argvcell().clone();
        assert!(Rc::ptr_eq(&argv_cell, &gcell));
        // the ARGV table lives inside the cell's sval
        let avt = match &argv_cell.borrow().sval {
            Sval::Table(t) => t.clone(),
            _ => panic!("ARGV cell must hold the argv table"),
        };

        // entries "0", "1", "2" — nval = index string, sval = argv bytes
        for (i, want) in [b"awk".as_slice(), b"1", b"two"].iter().enumerate() {
            let name = i.to_string();
            let c = lookup(name.as_bytes(), &avt).expect("ARGV entry");
            let b = c.borrow();
            assert_eq!(b.nval, name.as_bytes());
            assert!(matches!(&b.sval, Sval::Str(s) if s == *want));
        }
        // numeric argv entry got STR|NUM, non-numeric only STR
        let c1 = lookup(b"1", &avt).unwrap();
        let c2 = lookup(b"2", &avt).unwrap();
        assert_eq!(c1.borrow().tval.0, STR | NUM);
        assert_eq!(c2.borrow().tval.0, STR);
    }

    #[test]
    fn envinit_builds_environ() {
        // Unique var names; std::env is process-global, but only this test
        // mutates it.  SAFETY: single-threaded test process; set_var is
        // unsynchronized in std but no other thread reads these vars.
        unsafe {
            std::env::set_var("CHORUS_AWK_TEST_NUM", "123");
            std::env::set_var("CHORUS_AWK_TEST_STR", "hello world");
        }
        let st = fresh_symtab();
        envinit();

        // the ENVIRON table lives inside the ENVIRON cell's sval (head C
        // keeps no separate ENVtab global — the table is only reachable
        // through the symtab cell, tran.c:138-141)
        let env_cell = lookup(b"ENVIRON", &st).unwrap();
        let tab = match &env_cell.borrow().sval {
            Sval::Table(t) => t.clone(),
            _ => panic!("ENVIRON cell must hold the env table"),
        };
        let num = lookup(b"CHORUS_AWK_TEST_NUM", &tab).expect("numeric env var");
        let nb = num.borrow();
        assert!(matches!(&nb.sval, Sval::Str(s) if s == b"123"));
        assert_eq!(nb.fval, 123.0);
        assert_eq!(nb.tval.0, STR | NUM);
        drop(nb);
        let s = lookup(b"CHORUS_AWK_TEST_STR", &tab).expect("string env var");
        let sb = s.borrow();
        assert!(matches!(&sb.sval, Sval::Str(v) if v == b"hello world"));
        assert_eq!(sb.tval.0, STR);
        drop(sb);
        // a var whose value has '=' inside keeps the whole value.
        // SAFETY: same rationale as above; unique name, no other thread
        // reads or writes it.
        unsafe {
            std::env::set_var("CHORUS_AWK_TEST_EQ", "a=b=c");
        }
        // re-run on a FRESH symtab: re-fetch the ENVIRON cell from the new
        // table (there is no cached global to consult anymore)
        let st2 = fresh_symtab();
        envinit();
        let env_cell2 = lookup(b"ENVIRON", &st2).unwrap();
        let tab2 = match &env_cell2.borrow().sval {
            Sval::Table(t) => t.clone(),
            _ => panic!("ENVIRON cell must hold the env table"),
        };
        let eq = lookup(b"CHORUS_AWK_TEST_EQ", &tab2).expect("eq env var");
        assert!(matches!(&eq.borrow().sval, Sval::Str(v) if v == b"a=b=c"));
    }

    #[test]
    fn tostring_truncates_at_nul() {
        assert_eq!(tostring(b"abc"), b"abc");
        assert_eq!(tostring(b"ab\0cd"), b"ab");
        assert_eq!(tostring(b""), b"");
        assert_eq!(tostringN(b"xy\0z"), b"xy");
        assert_eq!(tostringN(b"xy"), b"xy");
    }

    #[test]
    fn setfval_basic_and_conversions() {
        let st = fresh_symtab();
        syminit(); // installs convfmt "%.6g" / ofmt "%.6g" cells
        let v = setsymtab(Some(b"x"), Some(b""), 0.0, NUM | STR, &st);

        setfval(&v, 2.5);
        {
            let b = v.borrow();
            assert_eq!(b.fval, 2.5);
            assert_eq!(b.tval.0, NUM); // STR cleared
            assert!(b.fmt.is_none());
        }
        // negative zero normalised to +0
        setfval(&v, -0.0);
        assert_eq!(v.borrow().fval, 0.0);
        assert!(!v.borrow().fval.is_sign_negative());
        assert_eq!(v.borrow().tval.0, NUM);

        // getsval on a number: integral → "%.30g", non-integral → CONVFMT
        setfval(&v, 1e20);
        assert_eq!(getsval(&v), b"100000000000000000000"); // C golden
        {
            let b = v.borrow();
            assert_eq!(b.tval.0, NUM | STR | CONVC);
            assert_eq!(b.fmt.as_deref(), Some(b"%.6g".as_slice()));
            assert!(matches!(&b.sval, Sval::Str(s) if s == b"100000000000000000000"));
        }
        // string now cached: a second read with unchanged CONVFMT does not
        // re-convert (same cell content either way)
        assert_eq!(getsval(&v), b"100000000000000000000");

        // non-integral → "%.6g"
        setfval(&v, 1.0 / 3.0);
        assert_eq!(getsval(&v), b"0.333333");
        assert_eq!(getpssval(&v), b"0.333333");

        // CONVFMT change re-converts (CONVC cached, fmt text differs)
        g::convfmtloc().borrow_mut().sval = Sval::Str(b"%.3g".to_vec());
        assert_eq!(getsval(&v), b"0.333");
        {
            let b = v.borrow();
            assert_eq!(b.fmt.as_deref(), Some(b"%.3g".as_slice()));
        }
        // print path re-converts a CONVC-cached value via OFMT
        assert_eq!(getpssval(&v), b"0.333333");

        // OFMT change re-converts a CONVO-cached value (fmt text differs)
        g::ofmtloc().borrow_mut().sval = Sval::Str(b"%.2g".to_vec());
        assert_eq!(getpssval(&v), b"0.33");
        assert_eq!(getpssval(&v), b"0.33"); // stable: fmt text unchanged now

        // the reference-binary golden for this sequence:
        //   print x -> 0.333333; CONVFMT=%.3g, ""x -> 0.333; print x -> 0.333333;
        //   OFMT=%.2g, print x -> 0.33; print x -> 0.33
        // (CONVO cached with OFMT %.2g; a later CONVFMT read re-converts
        //  through the still-current CONVFMT "%.3g" — like the C golden
        //  above, where ""x after OFMT changes prints 0.333)
        assert_eq!(getsval(&v), b"0.333");
    }

    #[test]
    fn setfval_inf_and_nan_spellings() {
        let st = fresh_symtab();
        syminit();
        let v = setsymtab(Some(b"x"), Some(b""), 0.0, NUM | STR, &st);
        setfval(&v, f64::INFINITY);
        assert_eq!(getsval(&v), b"+inf"); // C golden: print 2^1024 → "+inf"
        setfval(&v, f64::NEG_INFINITY);
        assert_eq!(getsval(&v), b"-inf");
        setfval(&v, f64::NAN);
        assert_eq!(getsval(&v), b"+nan");
        setfval(&v, -f64::NAN);
        assert_eq!(getsval(&v), b"-nan");
        // conversions stick on the cell (STR kept with CONVC)
        let b = v.borrow();
        assert!(b.tval.has(STR));
        assert!(b.tval.has(NUM));
    }

    #[test]
    fn setsval_and_setfval_roundtrip() {
        let st = fresh_symtab();
        syminit();
        let v = setsymtab(Some(b"x"), Some(b""), 0.0, NUM | STR, &st);

        let r = setsval(&v, b"12abc");
        assert_eq!(r, b"12abc");
        {
            let b = v.borrow();
            assert_eq!(b.tval.0, STR); // NUM cleared
            assert!(b.fmt.is_none());
            assert!(matches!(&b.sval, Sval::Str(s) if s == b"12abc"));
        }
        // getfval on a string with trailing junk: value parsed, NUM NOT set
        assert_eq!(getfval(&v), 12.0);
        {
            let b = v.borrow();
            assert_eq!(b.fval, 12.0);
            assert_eq!(b.tval.0, STR); // sparingly: no NUM (trailing junk)
        }
        // plain number string: NUM is set (no trailing junk)
        setsval(&v, b"12");
        assert_eq!(getfval(&v), 12.0);
        {
            let b = v.borrow();
            assert_eq!(b.tval.0, STR | NUM);
        }
        // string "12" keeps printing as the string even when NUM got set
        assert_eq!(getsval(&v), b"12");
        // garbage string: getfval → 0
        setsval(&v, b"not-a-number");
        assert_eq!(getfval(&v), 0.0);
        assert_eq!(getsval(&v), b"not-a-number");
        // setfval clears STR again
        setfval(&v, 7.0);
        {
            let b = v.borrow();
            assert_eq!(b.fval, 7.0);
            assert_eq!(b.tval.0, NUM);
        }
    }

    #[test]
    fn setsval_clears_dontfree_on_special_cells() {
        let st = fresh_symtab();
        syminit();
        // A setsval on the OFS cell would call recbld() while donerec is
        // false (C tran.c:372 `else if (vp == ofsloc) if (!donerec)
        // recbld()`); with no record read yet there is no $0 to rebuild —
        // mark the (nonexistent) record up to date so the OFS assignment
        // below stays on the flag path, exactly like the ofsloc test above.
        *g::donerec() = true;
        // May-2022 leak fix (C tran.c:365-372): setsval clears DONTFREE
        // unconditionally — even on the FS/RS/... built-in cells that the
        // deleted `setfree` helper (tran.c:73-83) used to re-mark DONTFREE
        // after every string assignment.
        //
        // Every one of the eight fix-touched cells (FIXES "May 23, 2022":
        // FS, RS, OFS, ORS, OFMT, CONVFMT, FILENAME, SUBSEP) must end a
        // setsval as plain STR (freeable) — a revert to the old semantics
        // (re-asserting DONTFREE via the setfree identity test) fails here.
        //
        // First: setfval PRESERVES DONTFREE (it clears only STR|CONVC|CONVO,
        // C tran.c:323) — checked on RS while it still carries its syminit
        // STR|DONTFREE state (before the setsval loop below touches it):
        // setfval leaves NUM|DONTFREE, exactly as pre-fix.
        let rs = g::rsloc().clone();
        setfval(&rs, 3.0);
        {
            let b = rs.borrow();
            assert_eq!(b.fval, 3.0);
            assert_eq!(b.tval.0, NUM | DONTFREE);
        }
        // Then the leak-fix path: a later setsval on that same RS cell must
        // clear NUM *and* DONTFREE (C tran.c:368 clears NUM|DONTFREE|CONVC|
        // CONVO), ending as plain STR.
        let specials: [(Cell, &[u8]); 8] = [
            (g::fsloc().clone(), b","),
            (rs.clone(), b"\n"),
            (g::ofsloc().clone(), b","),
            (g::orsloc().clone(), b"|"),
            (g::ofmtloc().clone(), b"%.2f"),
            (g::convfmtloc().clone(), b"%.3e"),
            (g::filenamecell().clone(), b"q"),
            (g::subseploc().clone(), b"@"),
        ];
        for (i, (cell, text)) in specials.iter().enumerate() {
            // the first assignment may replace either the syminit DONTFREE
            // literal or (for RS) the setfval product; the second is the
            // leak-fix scenario (repeated string assignment to a built-in
            // must leave the string freeable, i.e. STR alone).
            setsval(cell, text);
            setsval(cell, text);
            let b = cell.borrow();
            assert!(
                b.tval.has(STR),
                "special {i}: STR not set after setsval"
            );
            assert!(
                !b.tval.has(DONTFREE),
                "special {i}: DONTFREE erroneously kept after setsval \
                 (pre-May-2022 setfree semantics)"
            );
            assert!(
                !b.tval.has(NUM),
                "special {i}: NUM not cleared by setsval"
            );
            assert!(
                matches!(&b.sval, Sval::Str(s) if s == text),
                "special {i}: sval not replaced"
            );
        }
        // a plain cell's DONTFREE is cleared by setsval too
        let v = setsymtab(Some(b"y"), Some(b"0"), 0.0, STR | DONTFREE, &st);
        setsval(&v, b"z");
        assert!(!v.borrow().tval.has(DONTFREE));
    }

    #[test]
    fn setsval_csv_warns_on_rs_and_fs_assignments() {
        // C tran.c:351-354: under --csv, assigning the RS or FS cell emits
        // "danger: don't set RS/FS when --csv is in effect" (WARNING —
        // stderr, context via lib error()) but the assignment proceeds.
        // Verified vs the reference binary: `--csv -v FS=' '` prints the
        // warning and still csv-splits.  Post-syminit the g::fsloc()/
        // rsloc() cells ARE the symtab FS/RS cells, so Rc::ptr_eq holds
        // exactly when C's `vp == rsloc` holds.
        fresh_symtab();
        syminit();
        *g::csv() = true;
        let fs = g::fsloc().clone();
        let rs = g::rsloc().clone();
        assert!(Rc::ptr_eq(&rs, &g::rsloc().clone()));
        assert!(Rc::ptr_eq(&fs, &g::fsloc().clone()));
        // both warning paths run and the values still land
        setsval(&fs, b",");
        assert!(matches!(&fs.borrow().sval, Sval::Str(s) if s == b","));
        setsval(&rs, b"\n");
        assert!(matches!(&rs.borrow().sval, Sval::Str(s) if s == b"\n"));
        // a non-special cell does not warn (nothing observable on stderr
        // beyond the two warnings above)
        let st = g::symtab().clone();
        let v = setsymtab(Some(b"w"), Some(b""), 0.0, NUM | STR, &st);
        setsval(&v, b"plain");
        assert_eq!(getsval(&v), b"plain");
        *g::csv() = false;
    }

    #[test]
    fn ofs_assignment_triggers_recbld_only_when_dirty() {
        fresh_symtab();
        syminit();
        let ofs = g::ofsloc().clone();
        // C: else if (vp == ofsloc) { if (!donerec) recbld(); }
        *g::donerec() = true; // $0 up to date → assignment must NOT recbld
        setfval(&ofs, 0.0); // OFS = "0" (setfval path is fine for the cell)
        setfval(&ofs, 2.0);
        assert_eq!(ofs.borrow().fval, 2.0);
        // setsval path on ofsloc: syminit gave OFS STR|DONTFREE, the two
        // setfval calls left NUM|DONTFREE (setfval clears STR|CONVC|CONVO
        // only, C tran.c:323), and the May-2022 setsval fix (C tran.c:368)
        // then clears NUM|DONTFREE|CONVC|CONVO → final state STR alone.
        *g::donerec() = true;
        setsval(&ofs, b",");
        assert!(matches!(&ofs.borrow().sval, Sval::Str(s) if s == b","));
        let b = ofs.borrow();
        assert!(!b.tval.has(DONTFREE)); // cleared, per the leak fix
        assert!(b.tval.has(STR));
        assert!(!b.tval.has(NUM));
        assert_eq!(b.tval.0, STR);
    }

    #[test]
    fn catstr_interning() {
        let st = fresh_symtab();
        let a = setsymtab(Some(b"a"), Some(b"ab"), 0.0, CON | STR | DONTFREE, &st);
        let b = setsymtab(Some(b"b"), Some(b"cd"), 0.0, CON | STR | DONTFREE, &st);
        let c1 = catstr(&a, &b);
        let c2 = catstr(&a, &b);
        // same pieces → same interned cell
        assert!(Rc::ptr_eq(&c1, &c2));
        let cb = c1.borrow();
        assert_eq!(cb.nval, b"abcd "); // lex.c string convention: "xx "
        assert!(matches!(&cb.sval, Sval::Str(s) if s == b"abcd"));
        assert_eq!(cb.tval.0, CON | STR | DONTFREE);
        drop(cb);
        // NUL-containing pieces truncate (C strlen semantics)
        let a2 = cell_new();
        a2.borrow_mut().sval = Sval::Str(b"ab\0xy".to_vec());
        a2.borrow_mut().tval = Flags(STR | NUM);
        let b2 = cell_new();
        b2.borrow_mut().sval = Sval::Str(b"cd".to_vec());
        b2.borrow_mut().tval = Flags(STR | NUM);
        let c3 = catstr(&a2, &b2);
        assert!(matches!(&c3.borrow().sval, Sval::Str(s) if s == b"abcd"));
    }

    #[test]
    fn conversion_truncates_at_255_bytes() {
        // C renders into char s[256] via snprintf → 255 content bytes max.
        // Reference golden (a.out with CONVFMT="%.300f", x=1/3): the string
        // is exactly 255 bytes; f64 1/3 has a finite decimal expansion, so
        // the head is the exact expansion and the tail is zeros:
        //   0.333333333333333314829616256247390992939472198486328125000...
        let st = fresh_symtab();
        syminit();
        g::convfmtloc().borrow_mut().sval = Sval::Str(b"%.300f".to_vec());
        let v = setsymtab(Some(b"x"), Some(b""), 0.0, NUM | STR, &st);
        setfval(&v, 1.0 / 3.0);
        let s = getsval(&v);
        assert_eq!(s.len(), 255);
        assert!(s.starts_with(b"0.333333333333333314829616256247390992939472198486328125"));
        assert!(
            s[56..].iter().all(|&c| c == b'0'),
            "zeros after the exact digits"
        );
    }

    #[test]
    fn rehash_preserves_content() {
        let st = fresh_symtab();
        for i in 0..40 {
            let name = format!("key{}", i);
            setsymtab(Some(name.as_bytes()), Some(b"v"), i as f64, STR, &st);
        }
        assert_eq!(st.borrow().nelem, 40);
        for i in 0..40 {
            let name = format!("key{}", i);
            let c = lookup(name.as_bytes(), &st).expect("present after rehash");
            assert_eq!(c.borrow().fval, i as f64);
        }
    }

    #[test]
    fn freeable_and_predicates_after_sets() {
        // freeable() = (tval & (STR|DONTFREE)) == STR — used by freesymtab
        // and run.c tfree; keep the bit bookkeeping exact.
        let st = fresh_symtab();
        let v = setsymtab(Some(b"q"), Some(b""), 0.0, NUM | STR, &st);
        // NUM|STR without DONTFREE: (STR|DONTFREE)&(NUM|STR) = STR → freeable
        assert!(freeable(&v));
        setfval(&v, 1.0);
        assert!(!freeable(&v)); // NUM only
        setsval(&v, b"s");
        assert!(freeable(&v)); // STR only
        v.borrow_mut().tval = Flags(STR | DONTFREE);
        assert!(!freeable(&v));
        // DONTFREE|STR|NUM is not freeable either
        v.borrow_mut().tval = Flags(STR | DONTFREE | NUM);
        assert!(!freeable(&v));
    }

    #[test]
    fn getfval_does_not_reparse_when_num_cached() {
        let st = fresh_symtab();
        let v = setsymtab(Some(b"n"), Some(b""), 0.0, NUM, &st);
        v.borrow_mut().fval = 42.0;
        assert_eq!(getfval(&v), 42.0);
        assert_eq!(getfval(&v), 42.0);
        // cstr_len sanity for the helper use above
        assert_eq!(cstr_len(b"a\0b"), 1);
        let _ = sval_str_of(&v);
    }

    fn sval_str_of(c: &Cell) -> BStr {
        match &c.borrow().sval {
            Sval::Str(s) => s.clone(),
            _ => BStr::new(),
        }
    }
}
