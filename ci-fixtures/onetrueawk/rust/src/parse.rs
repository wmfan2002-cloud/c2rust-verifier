//! parse.rs — parse-tree node constructors of the One True AWK mirror
//! (C file parse.c, 276 lines, at commit 240201426090 "version 20220303").
//!
//! Ports every non-static C function of parse.c (23 functions; parse.c has
//! no statics).  C file-scope items that other modules share were moved to
//! `g` by the plan (§4 owner table): `paircnt` → `g::paircnt()`,
//! `pairstack` → `g::pairstack()` (parse.c:203-204); the `PA2NUM` constant
//! lives in `types` (§1.1).  This module only *reads* `g::paircnt` in
//! `pa2stat`.
//!
//! C signature conventions (plan §2.2): constructors keep their C names;
//! the first `int` argument is the token code (`nobj`); child slots are
//! type-erased `Node *` in C and are `Slot` values here.  The C two-step
//! "`nodealloc()` then fill `nobj`/`ntype`/`narg[]`" cannot be expressed on
//! an immutable `Rc<NodeInner>` (types.rs §2), so the fill happens inside
//! the typed constructors (see [`make_node`]).
//!
//! Error texts are byte-exact catalog strings (§13, parse.c rows): FATAL
//! "out of space in nodealloc"; SYNTAX "%s is a function, not an array",
//! "limited to %d pat,pat statements", "`%s' is an array name and a
//! function name", "`%s' is both function name and argument name".

use std::cell::RefCell;
use std::rc::Rc;

use crate::tables::{INDIRECT, PASTAT2};
use crate::types::cmsg::MsgArg;
use crate::types::{
    ARR, Awkfloat, CUNK, Cell, FCN, Flags, NEXPR, NSTAT, NSYMTAB, NVALUE, Node, NodeInner, OCELL,
    PA2NUM, Slot, Sval, cstr_eq, isarr, isfcn, isvalue,
};

/// Single construction site: C's `nodealloc` (parse.c:32-42) followed by
/// the caller's post-allocation field fills.  In the owned model the node
/// is immutable once built, so the C "allocate, then assign" sequence is
/// one allocation carrying the final field values.
///
/// The C allocation stamps `lineno` (parse.c:40) and clears `nnext`
/// (parse.c:39); both are mirrored here.
fn make_node(ntype: u8, nobj: i32, args: Vec<Slot>) -> Node {
    Rc::new(NodeInner {
        ntype,
        nobj,
        lineno: *crate::g::lineno(),
        args,
        next: RefCell::new(None),
    })
}

/// C parse.c:32-42 `Node *nodealloc(size_t n)` — allocate a node with `n`
/// argument slots.  (The parameter was widened from `int` to `size_t` by
/// the 1eae6de "AtariDreams-fixup" merge; all C callers pass literal
/// 1..4, and `usize` here is size_t's Rust counterpart.)
///
/// C: malloc(sizeof(*x) + (n-1)*sizeof(x)); on NULL FATAL("out of space in
/// nodealloc"); then `x->nnext = NULL; x->lineno = lineno;` and return.
/// `nobj`/`ntype`/`narg[]` are left uninitialized by malloc in C — every C
/// caller (`node1..4` and through them the typed constructors) assigns
/// them before the node is visible, so the NVALUE/0/Nil defaults here are
/// unobservable.
///
/// Rust cannot intercept an OOM abort of `Vec`; the capacity-overflow path
/// of `try_reserve_exact` models the malloc failure and reports the same
/// FATAL text (lib::FATAL prints and unwinds to exit code 2).
pub fn nodealloc(n: usize) -> Node {
    let mut args: Vec<Slot> = Vec::new();
    if args.try_reserve_exact(n).is_err() {
        crate::lib::FATAL(b"out of space in nodealloc", &[]);
    }
    args.resize(n, Slot::Nil);
    make_node(NVALUE, 0, args)
}

/// C parse.c:44-48 `Node *exptostat(Node *a)` — `a->ntype = NSTAT; return
/// a;`.
///
/// C mutates the node in place.  `NodeInner.ntype` is immutable in the
/// safe-core model, so this returns a *fresh* node carrying the same
/// `nobj`, `args`, `lineno` and `next` with `ntype = NSTAT` (plan §2.2:
/// equivalent — `exptostat` runs on the expression root before it is
/// linked anywhere, and Node identity is never compared).
pub fn exptostat(a: &Node) -> Node {
    Rc::new(NodeInner {
        ntype: NSTAT,
        nobj: a.nobj,
        lineno: a.lineno,
        args: a.args.clone(),
        next: RefCell::new(a.next.borrow().clone()),
    })
}

/// C parse.c:50-58 — `nodealloc(1)`, `x->nobj = a`, `x->narg[0] = b`.
/// `ntype` is not touched by C here; the NVALUE default is what
/// `celltonode` (the only direct non-stat/op user) assigns anyway.
pub fn node1(a: i32, b: Slot) -> Node {
    make_node(NVALUE, a, vec![b])
}

/// C parse.c:60-69 — `nodealloc(2)`, `nobj = a`, `narg[0] = b`,
/// `narg[1] = c`.
pub fn node2(a: i32, b: Slot, c: Slot) -> Node {
    make_node(NVALUE, a, vec![b, c])
}

/// C parse.c:71-81 — `nodealloc(3)`, `nobj = a`, `narg[0..3) = b..d`.
pub fn node3(a: i32, b: Slot, c: Slot, d: Slot) -> Node {
    make_node(NVALUE, a, vec![b, c, d])
}

/// C parse.c:83-94 — `nodealloc(4)`, `nobj = a`, `narg[0..4) = b..e`.
pub fn node4(a: i32, b: Slot, c: Slot, d: Slot, e: Slot) -> Node {
    make_node(NVALUE, a, vec![b, c, d, e])
}

/// C parse.c:96-103 — `x = node1(a,b); x->ntype = NSTAT;` (statement node).
pub fn stat1(a: i32, b: Slot) -> Node {
    make_node(NSTAT, a, vec![b])
}

/// C parse.c:105-113 — `x = node2(a,b,c); x->ntype = NSTAT;`.
pub fn stat2(a: i32, b: Slot, c: Slot) -> Node {
    make_node(NSTAT, a, vec![b, c])
}

/// C parse.c:114-122 — `x = node3(a,b,c,d); x->ntype = NSTAT;`.
pub fn stat3(a: i32, b: Slot, c: Slot, d: Slot) -> Node {
    make_node(NSTAT, a, vec![b, c, d])
}

/// C parse.c:123-131 — `x = node4(a,b,c,d,e); x->ntype = NSTAT;`.
pub fn stat4(a: i32, b: Slot, c: Slot, d: Slot, e: Slot) -> Node {
    make_node(NSTAT, a, vec![b, c, d, e])
}

/// C parse.c:132-139 — `x = node1(a,b); x->ntype = NEXPR;` (expression
/// node).
pub fn op1(a: i32, b: Slot) -> Node {
    make_node(NEXPR, a, vec![b])
}

/// C parse.c:141-148 — `x = node2(a,b,c); x->ntype = NEXPR;`.
pub fn op2(a: i32, b: Slot, c: Slot) -> Node {
    make_node(NEXPR, a, vec![b, c])
}

/// C parse.c:150-157 — `x = node3(a,b,c,d); x->ntype = NEXPR;`.
pub fn op3(a: i32, b: Slot, c: Slot, d: Slot) -> Node {
    make_node(NEXPR, a, vec![b, c, d])
}

/// C parse.c:159-166 — `x = node4(a,b,c,d,e); x->ntype = NEXPR;`.
pub fn op4(a: i32, b: Slot, c: Slot, d: Slot, e: Slot) -> Node {
    make_node(NEXPR, a, vec![b, c, d, e])
}

/// C parse.c:168-177 `Node *celltonode(Cell *a, int b)` — re-tag the cell
/// (`a->ctype = OCELL; a->csub = b;`) and wrap it in an NVALUE node whose
/// single slot holds the cell (`x = node1(0, (Node *)a); x->ntype =
/// NVALUE;`).
///
/// The `csub` argument is `int` in C but only ever receives the u8 csub
/// constants (CVAR/CCON/CUNK); callers in awkgram.y, tran.rs (nullnode)
/// pass those.  Note the side effect: the *caller's* cell is modified.
pub fn celltonode(a: &Cell, b: u8) -> Node {
    let mut cell = a.borrow_mut();
    cell.ctype = OCELL;
    cell.csub = b;
    drop(cell);
    node1(0, Slot::Cell(a.clone()))
}

/// C parse.c:179-183 `Node *rectonode(void)` — make `$0` into a Node:
/// `op1(INDIRECT, celltonode(literal0, CUNK))`.  Uses the g::literal0
/// ("0") constant cell (created by tran.rs syminit); celltonode re-tags it
/// CUNK on every call, exactly like C.
pub fn rectonode() -> Node {
    let l0 = crate::g::literal0().clone();
    op1(INDIRECT, Slot::Node(celltonode(&l0, CUNK)))
}

/// C parse.c:185-200 `Node *makearr(Node *p)` — if `p` is a value node,
/// convert its wrapped Cell into an array (with side effects on the Cell):
/// a function cell is a SYNTAX error ("%s is a function, not an array"); a
/// non-array cell gets `sval = makesymtab(NSYMTAB)` and `tval = ARR` (the
/// C `xfree(cp->sval)` is an overwrite of the `Sval`, which drops the old
/// string/table).  Otherwise `p` is returned untouched.
pub fn makearr(p: &Node) -> Node {
    if isvalue(p) {
        // C type erasure: a value (NVALUE) node always wraps exactly one
        // Cell in narg[0] (celltonode); any other slot variant is a
        // translator bug that C would have dereferenced as a Cell*.
        let Slot::Cell(cp) = &p.args[0] else {
            unreachable!("makearr: value node without a Cell in args[0]");
        };
        if isfcn(cp) {
            let name = cp.borrow().nval.clone();
            crate::lib::SYNTAX(b"%s is a function, not an array", &[MsgArg::S(name)]);
        } else if !isarr(cp) {
            let mut cell = cp.borrow_mut();
            cell.sval = Sval::Table(crate::tran::makesymtab(NSYMTAB as usize));
            cell.tval = Flags(ARR);
        }
    }
    p.clone()
}

/// C parse.c:206-215 `Node *pa2stat(Node *a, Node *b, Node *c)` —
/// `pat, pat {...}` statement builder.
///
/// C: `x = node4(PASTAT2, a, b, c, itonp(paircnt));` then
/// `if (paircnt++ >= PA2NUM) SYNTAX("limited to %d pat,pat statements",
/// PA2NUM);` and `x->ntype = NSTAT`.  The pair index slot is the *pre-
/// increment* value of the global `g::paircnt`; the counter increments on
/// every call (even past the limit, which keeps reporting).
pub fn pa2stat(a: &Node, b: &Node, c: &Node) -> Node {
    let pc = *crate::g::paircnt(); // read once, like C's single read below
    let x = make_node(
        NSTAT,
        PASTAT2,
        vec![
            Slot::Node(a.clone()),
            Slot::Node(b.clone()),
            Slot::Node(c.clone()),
            itonp(pc),
        ],
    );
    *crate::g::paircnt() = pc + 1; // C: paircnt++
    if pc >= PA2NUM as i32 {
        crate::lib::SYNTAX(
            b"limited to %d pat,pat statements",
            &[MsgArg::D(PA2NUM as i64)],
        );
    }
    x
}

/// C parse.c:217-231 `Node *linkum(Node *a, Node *b)` — append the
/// `b` chain to the tail of the `a` chain.
///
/// C semantics preserved exactly: when `errorflag` is set nothing is
/// linked (a chain that C considers wrong is left alone and `b` is
/// dropped); `a == NULL` yields `b`, `b == NULL` yields `a`, and only
/// otherwise does the walk to the last `nnext` and the append happen.
pub fn linkum(a: Option<Node>, b: Option<Node>) -> Option<Node> {
    if *crate::g::errorflag() != 0 {
        return a; // C: "don't link things that are wrong"
    }
    let Some(a) = a else {
        return b;
    };
    let Some(b) = b else {
        return Some(a);
    };
    let mut c = a.clone();
    loop {
        // C: for (c = a; c->nnext != NULL; c = c->nnext) ;
        let next = c.next.borrow().clone();
        match next {
            Some(n) => c = n,
            None => break,
        }
    }
    *c.next.borrow_mut() = Some(b); // C: c->nnext = b
    Some(a)
}

/// Number of nodes in a `nnext` chain — C's `for (p = vl; p; p =
/// p->nnext) n++;` argument-count loop (parse.c:250-251).
fn chain_len(vl: &Option<Node>) -> i32 {
    let mut n = 0;
    let mut cur = vl.clone();
    while let Some(node) = cur {
        n += 1;
        cur = node.next.borrow().clone();
    }
    n
}

/// C parse.c:233-254 `void defn(Cell *v, Node *vl, Node *st)` — turn the
/// function-name cell `v` into a function definition.
///
/// Errors (SYNTAX, both non-fatal): `v` already an array —
/// "`%s' is an array name and a function name"; `v`'s name is one of the
/// current function's arguments (checked via `isarg` against the
/// g::arglist chain, parse.c:242) — "`%s' is both function name and
/// argument name".  On success: `v->tval = FCN; v->sval = (char *) st`
/// (the body, `Sval::Body`), `v->fval = <count of arg nodes in vl>`.
///
/// `vl` is the varlist chain head of value nodes (one per parameter);
/// `None` = C NULL (empty parameter list).  awkgram.y calls
/// `defn((Cell *)$2, $4, $8)` at the end of a FUNC rule.
pub fn defn(v: &Cell, vl: Option<Node>, st: Node) {
    if isarr(v) {
        let name = v.borrow().nval.clone();
        crate::lib::SYNTAX(
            b"`%s' is an array name and a function name",
            &[MsgArg::S(name)],
        );
        return;
    }
    let name = v.borrow().nval.clone();
    if isarg(&name) != -1 {
        crate::lib::SYNTAX(
            b"`%s' is both function name and argument name",
            &[MsgArg::S(name)],
        );
        return;
    }
    let n = chain_len(&vl);
    {
        let mut cell = v.borrow_mut();
        cell.tval = Flags(FCN); // v->tval = FCN (parse.c:247)
        cell.sval = Sval::Body(st); // v->sval = (char *) st (parse.c:248)
        cell.fval = n as Awkfloat; // v->fval = n (parse.c:252)
    }
    // C parse.c:253 DPRINTF("defining func %s (%d args)\n", v->nval, n).
    // The crate's dprintf! prints through eprintln! (which appends the
    // newline), so no trailing '\n' is needed here; dbg output is not
    // byte-compared (plan §4/§13).
    crate::dprintf!(
        "defining func {} ({} args)",
        String::from_utf8_lossy(&name[..crate::types::cstr_len(&name)]),
        n
    );
}

/// C parse.c:256-266 `int isarg(const char *s)` — is `s` in the argument
/// list of the current function?  Returns -1 if not, otherwise the
/// 0-based argument number.
///
/// Walks the g::arglist chain (value nodes, each wrapping the argument's
/// Cell in args[0] — awkgram.y's `varlist` rule chains `celltonode`
/// results) and compares the Cell `nval` with `s` under C string
/// semantics (bytes up to the first NUL).
pub fn isarg(s: &[u8]) -> i32 {
    let mut p: Option<Node> = crate::g::arglist().clone();
    let mut n: i32 = 0;
    while let Some(node) = p {
        // C: strcmp(((Cell *)(p->narg[0]))->nval, s) — arglist nodes are
        // celltonode value nodes; any other slot is a translator bug.
        let Slot::Cell(cp) = &node.args[0] else {
            unreachable!("isarg: arglist node without a Cell in args[0]");
        };
        let nval = cp.borrow().nval.clone();
        if cstr_eq(&nval, s) {
            return n;
        }
        p = node.next.borrow().clone();
        n += 1;
    }
    -1
}

/// C parse.c:268-271 `int ptoi(void *p)` — "convert pointer to integer"
/// (`(int)(long)p`, swearing that p fits).  The parse tree only ever
/// stuffs small ints into node slots (`itonp`); `Slot::Nil` corresponds to
/// C NULL which reads as 0 (call sites such as `getline` with no mode slot
/// rely on this).  Any Node/Cell/Dfa slot reaching ptoi is a translator
/// bug.
pub fn ptoi(s: &Slot) -> i32 {
    match s {
        Slot::Int(i) => *i,
        Slot::Nil => 0,
        _ => unreachable!("ptoi: non-int node slot (C casts assume ints)"),
    }
}

/// C parse.c:273-275 `Node *itonp(int i)` — "and vice versa":
/// `(Node *)(long)i`.  The typed-erasure analogue of the int-stuffed slot.
pub fn itonp(i: i32) -> Slot {
    Slot::Int(i)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{CVAR, NSTAT, cell_new, isarr, isexpr};
    use std::rc::Rc;

    /// Build a linked chain of value nodes (the awkgram.y `varlist`
    /// shape): one celltonode(CVAR) node per name, chained via linkum.
    fn arg_chain(names: &[&[u8]]) -> Option<Node> {
        let mut head: Option<Node> = None;
        for nm in names {
            let c = cell_new();
            c.borrow_mut().nval = nm.to_vec();
            let n = celltonode(&c, CVAR);
            head = linkum(head, Some(n));
        }
        head
    }

    #[test]
    fn nodealloc_stamps_lineno_and_fills_nil_slots() {
        *crate::g::lineno() = 42;
        let n = nodealloc(3);
        assert_eq!(n.lineno, 42);
        assert_eq!(n.args.len(), 3);
        assert!(n.args.iter().all(Slot::is_nil));
        assert!(n.next.borrow().is_none());
    }

    #[test]
    fn constructors_set_ntype_nobj_and_arg_vectors() {
        let c = cell_new();
        // node1..4 default to NVALUE (C leaves it uninitialized; only the
        // typed wrappers and celltonode observe the final ntype)
        let n1 = node1(1, Slot::Cell(c.clone()));
        assert_eq!(n1.ntype, NVALUE);
        assert_eq!(n1.nobj, 1);
        assert_eq!(n1.args.len(), 1);
        let n4 = node4(4, Slot::Nil, Slot::Int(1), Slot::Int(2), Slot::Int(3));
        assert_eq!(n4.args.len(), 4);
        assert!(matches!(n4.args[1], Slot::Int(1)));
        assert!(matches!(n4.args[3], Slot::Int(3)));
        // stat family: NSTAT
        let s1 = stat1(1, Slot::Nil);
        let s4 = stat4(4, Slot::Nil, Slot::Nil, Slot::Nil, Slot::Nil);
        assert_eq!(s1.ntype, NSTAT);
        assert_eq!(s4.ntype, NSTAT);
        assert_eq!(s4.args.len(), 4);
        // op family: NEXPR
        let o1 = op1(1, Slot::Nil);
        let o2 = op2(2, Slot::Nil, Slot::Cell(c));
        let o3 = op3(3, Slot::Nil, Slot::Nil, Slot::Nil);
        let o4 = op4(4, Slot::Nil, Slot::Nil, Slot::Nil, Slot::Nil);
        assert!(isexpr(&o1));
        assert!(isexpr(&o2));
        assert!(isexpr(&o3));
        assert!(isexpr(&o4));
        assert_eq!(o2.nobj, 2);
        assert_eq!(o4.args.len(), 4);
    }

    #[test]
    fn exptostat_copies_with_nstat_leaving_original_untouched() {
        *crate::g::lineno() = 7;
        let e = op2(1, Slot::Int(5), Slot::Nil);
        let st = exptostat(&e);
        assert!(!Rc::ptr_eq(&st, &e));
        assert_eq!(st.ntype, NSTAT);
        assert_eq!(st.nobj, e.nobj);
        assert_eq!(st.lineno, e.lineno);
        assert_eq!(st.args.len(), e.args.len());
        assert!(matches!(st.args[0], Slot::Int(5)));
        // the C in-place mutation is replaced by a copy: the original
        // keeps its NEXPR type (it is never referenced after exptostat)
        assert!(isexpr(&e));
    }

    #[test]
    fn celltonode_tags_and_wraps_the_cell() {
        let c = cell_new();
        c.borrow_mut().csub = crate::types::CCON;
        let n = celltonode(&c, CVAR);
        {
            let b = c.borrow();
            assert_eq!(b.ctype, OCELL);
            assert_eq!(b.csub, CVAR);
        }
        assert!(isvalue(&n));
        assert_eq!(n.nobj, 0);
        assert_eq!(n.args.len(), 1);
        assert!(matches!(&n.args[0], Slot::Cell(x) if Rc::ptr_eq(x, &c)));
    }

    #[test]
    fn rectonode_wraps_literal0_as_indirect() {
        let l0 = crate::g::literal0().clone();
        l0.borrow_mut().csub = CVAR; // prove celltonode re-tags it
        let r = rectonode();
        assert!(isexpr(&r));
        assert_eq!(r.nobj, INDIRECT);
        assert_eq!(r.args.len(), 1);
        match &r.args[0] {
            Slot::Node(w) => {
                assert!(isvalue(w));
                assert_eq!(w.nobj, 0);
                match &w.args[0] {
                    Slot::Cell(x) => assert!(Rc::ptr_eq(x, &l0)),
                    _ => panic!("rectonode wrapper slot is not the literal0 cell"),
                }
            }
            _ => panic!("rectonode child is not a wrapped node"),
        }
        assert_eq!(l0.borrow().csub, CUNK);
        assert_eq!(l0.borrow().ctype, OCELL);
    }

    #[test]
    fn makearr_converts_plain_var_cell_to_array() {
        let c = cell_new();
        c.borrow_mut().nval = b"v".to_vec();
        c.borrow_mut().sval = Sval::Str(b"old".to_vec());
        c.borrow_mut().tval = Flags(crate::types::STR);
        let n = celltonode(&c, CVAR);
        let r = makearr(&n);
        assert!(Rc::ptr_eq(&r, &n));
        assert_eq!(c.borrow().tval, Flags(ARR));
        assert!(isarr(&c));
        assert!(matches!(&c.borrow().sval, Sval::Table(_)));
    }

    #[test]
    fn makearr_on_function_cell_reports_syntax_and_leaves_cell() {
        let body = node1(0, Slot::Nil);
        let c = cell_new();
        c.borrow_mut().nval = b"f".to_vec();
        c.borrow_mut().sval = Sval::Body(body);
        c.borrow_mut().tval = Flags(FCN);
        let n = celltonode(&c, CVAR);
        // prints "awk: f is a function, not an array ..." (captured)
        let r = makearr(&n);
        assert!(Rc::ptr_eq(&r, &n));
        assert_eq!(c.borrow().tval, Flags(FCN)); // unchanged
    }

    #[test]
    fn makearr_leaves_non_value_nodes_untouched() {
        let e = op1(INDIRECT, Slot::Nil); // NEXPR node
        let r = makearr(&e);
        assert!(Rc::ptr_eq(&r, &e));
        assert!(isexpr(&r));
    }

    #[test]
    fn pa2stat_counts_pairs_and_builds_pastat2_node() {
        *crate::g::paircnt() = 3;
        let a = node1(0, Slot::Nil);
        let b = node1(0, Slot::Nil);
        let c = node1(0, Slot::Nil);
        let x = pa2stat(&a, &b, &c);
        assert_eq!(x.ntype, NSTAT);
        assert_eq!(x.nobj, PASTAT2);
        assert_eq!(x.args.len(), 4);
        assert!(matches!(x.args[3], Slot::Int(3))); // itonp(old paircnt)
        assert_eq!(*crate::g::paircnt(), 4);
        // crossing the limit reports SYNTAX (captured) and keeps counting
        *crate::g::paircnt() = PA2NUM as i32;
        let x2 = pa2stat(&a, &b, &c);
        assert!(matches!(x2.args[3], Slot::Int(v) if v == PA2NUM as i32));
        assert_eq!(*crate::g::paircnt(), (PA2NUM + 1) as i32);
    }

    #[test]
    fn linkum_appends_chains_and_honors_null_ends() {
        let a = node1(0, Slot::Nil);
        let b = node1(0, Slot::Nil);
        let c = node1(0, Slot::Nil);
        // both NULL -> NULL
        assert!(linkum(None, None).is_none());
        // a NULL -> b; b NULL -> a
        let r = linkum(None, Some(b.clone()));
        assert!(Rc::ptr_eq(r.as_ref().unwrap(), &b));
        let r = linkum(Some(a.clone()), None);
        assert!(Rc::ptr_eq(r.as_ref().unwrap(), &a));
        // chain: a -> b -> c with tails intact
        let h = linkum(Some(a.clone()), Some(b.clone())).unwrap();
        let h2 = linkum(Some(h.clone()), Some(c.clone())).unwrap();
        assert!(Rc::ptr_eq(&h2, &a));
        let mut cur = Some(h2);
        let mut count = 0;
        while let Some(node) = cur {
            count += 1;
            cur = node.next.borrow().clone();
        }
        assert_eq!(count, 3);
        assert!(a.next.borrow().is_some());
        assert!(b.next.borrow().is_some());
    }

    #[test]
    fn linkum_errorflag_guard_skips_linking() {
        let a = node1(0, Slot::Nil);
        let b = node1(0, Slot::Nil);
        *crate::g::errorflag() = 2;
        let r = linkum(Some(a.clone()), Some(b.clone()));
        assert!(Rc::ptr_eq(r.as_ref().unwrap(), &a));
        assert!(a.next.borrow().is_none(), "b must not be appended");
        // a NULL + errorflag: C returns a (NULL) even though b is given
        let r = linkum(None, Some(b.clone()));
        assert!(r.is_none());
    }

    #[test]
    fn defn_sets_fcn_body_and_argument_count() {
        let v = cell_new();
        v.borrow_mut().nval = b"f".to_vec();
        let st = node1(0, Slot::Nil);
        let vl = arg_chain(&[b"x", b"y"]);
        defn(&v, vl, st.clone());
        {
            let b = v.borrow();
            assert_eq!(b.tval, Flags(FCN));
            assert_eq!(b.fval, 2.0);
            assert!(matches!(&b.sval, Sval::Body(n) if Rc::ptr_eq(n, &st)));
        }
        // empty parameter list -> 0 args
        let v2 = cell_new();
        v2.borrow_mut().nval = b"g".to_vec();
        defn(&v2, None, st.clone());
        assert_eq!(v2.borrow().fval, 0.0);
        assert_eq!(v2.borrow().tval, Flags(FCN));
    }

    #[test]
    fn defn_rejects_array_name_and_argument_name() {
        let st = node1(0, Slot::Nil);
        // array-name collision: message, cell untouched
        let v = cell_new();
        v.borrow_mut().nval = b"arr".to_vec();
        v.borrow_mut().tval = Flags(ARR);
        defn(&v, None, st.clone());
        assert_eq!(v.borrow().tval, Flags(ARR));
        assert!(matches!(&v.borrow().sval, Sval::Str(_)));
        // The first defn triggered SYNTAX, which set g::errorflag (C
        // lib.c:604).  linkum bails out on errorflag (C parse.c:217), so
        // reset it before the second half, mirroring C's parse of a fresh
        // statement list.
        *crate::g::errorflag() = 0;
        // function name equal to one of its argument names (checked
        // against g::arglist, which the varlist rule keeps populated)
        *crate::g::arglist() = arg_chain(&[b"self"]);
        let v2 = cell_new();
        v2.borrow_mut().nval = b"self".to_vec();
        defn(&v2, None, st.clone());
        assert_eq!(v2.borrow().tval.0, 0); // FCN never set
        assert!(matches!(&v2.borrow().sval, Sval::Str(_)));
    }

    #[test]
    fn isarg_walks_arglist_and_returns_position() {
        *crate::g::arglist() = arg_chain(&[b"x", b"yy", b"zzz"]);
        assert_eq!(isarg(b"x"), 0);
        assert_eq!(isarg(b"yy"), 1);
        assert_eq!(isarg(b"zzz"), 2);
        assert_eq!(isarg(b"nope"), -1);
        // C string semantics: comparison stops at NUL
        assert_eq!(isarg(b"x\0trailing"), 0);
        // empty argument list
        *crate::g::arglist() = None;
        assert_eq!(isarg(b"x"), -1);
    }

    #[test]
    fn ptoi_itonp_roundtrip() {
        assert!(matches!(itonp(7), Slot::Int(7)));
        assert_eq!(ptoi(&itonp(258)), 258);
        assert_eq!(ptoi(&Slot::Int(-1)), -1);
        assert_eq!(ptoi(&Slot::Nil), 0); // C NULL slot reads as 0
    }

    #[test]
    fn nodealloc_fatals_on_impossible_allocation() {
        // capacity overflow is the Rust analogue of C's malloc failure:
        // FATAL panics (Awexit::Fatal) after printing the message
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| nodealloc(usize::MAX)));
        assert!(r.is_err(), "nodealloc must FATAL instead of returning");
    }
}
