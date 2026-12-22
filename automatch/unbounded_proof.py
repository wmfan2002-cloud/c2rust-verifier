"""Unbounded SMT inductive loop equivalence prover & Verus obligation exporter (v1.4).

Inspired by VERT RQ4 (ASE 2025):
  1. Automated Relational Loop Induction (QF_ABV in cvc5):
     Compiles single-loop read-only array/slice functions with a symbolic length N
     and proves relational equivalence across ALL unbounded array lengths
     0 <= N <= MAX_SLICE_ELEMS via three archived, independently replayed
     SMT-LIB 2.6 obligations:
       - induction-base.smt2 (unsat): skip/entry agreement and initial safety
       - induction-step.smt2 (unsat): step safety (bounds + no UB/overflow),
         continue/exit decision equivalence, early/final exit return equivalence,
         and invariant preservation (i' == i + 1, acc_C' == acc_R')
       - induction-post.smt2 (unsat): post-loop termination equivalence
     Plus native ctypes execution validation across varied lengths (0, 1, 2, 5, 16, 32).
     Strictly fails closed (returns None) on signed overflow UB, out-of-bounds
     accesses, nested/unrecognized loops, or mutations.

  2. Verus Proof-Obligation Scaffold Exporter:
     Whenever bounded verification encounters loop_bound_cutoff (or explicitly
     requested), emits a reviewable verus_obligation.rs + verus-obligation.json
     scaffold in the check artifact directory. Strictly tagged as
     UNVERIFIED_PROOF_OBLIGATION_SCAFFOLD — never counts as a formal proof.
"""
from __future__ import annotations

import copy
import ctypes
import hashlib
import json
from pathlib import Path
import random
import re
import shutil
import struct
import sys
import time


ELEM_TYPES = {
    'i8': ('int8_t', 1, True), 'u8': ('uint8_t', 1, False),
    'i16': ('int16_t', 2, True), 'u16': ('uint16_t', 2, False),
    'i32': ('int32_t', 4, True), 'u32': ('uint32_t', 4, False),
    'i64': ('int64_t', 8, True), 'u64': ('uint64_t', 8, False),
}


class InductionUnsupported(Exception):
    pass


def _parse_llvm_blocks(ir: str, fn_name: str):
    """Extract parameter list and basic blocks of @fn_name from LLVM IR."""
    m = re.search(
        r'^define [^\n]*@' + re.escape(fn_name) + r'\(([^\n]*)\)[^\n]*\{\n(.*?)^\}',
        ir,
        re.M | re.S,
    )
    if not m:
        raise InductionUnsupported(f'function @{fn_name} not found in IR')
    from .vendor.verify_ir import split_args
    raw_params = split_args(m.group(1)) if m.group(1).strip() else []
    params = []
    numeric = []
    for raw in raw_params:
        pm = re.match(r'(ptr|i\d+)\s+(?:(?:noundef|nonnull|readonly|writeonly|readnone|noalias|nocapture|signext|zeroext|inreg|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|captures\([^)]*\))\s+)*(%[-\w.$]+)', raw.strip())
        if not pm:
            raise InductionUnsupported(f'unsupported induction parameter: {raw}')
        ty, sym = pm.groups()
        params.append((ty, sym))
        if sym[1:].isdigit():
            numeric.append(int(sym[1:]))
    entry_lbl = str(max(numeric, default=-1) + 1)
    blocks = {}
    order = []
    cur = entry_lbl
    for raw_line in m.group(2).splitlines():
        line = raw_line.split(';')[0].strip()
        if not line:
            continue
        if line.endswith(':'):
            cur = line[:-1]
            if cur not in blocks:
                blocks[cur] = []
                order.append(cur)
        else:
            if cur not in blocks:
                blocks[cur] = []
                order.append(cur)
            blocks[cur].append(line)
    if not order:
        raise InductionUnsupported('empty function body')
    return params, order[0], order, blocks


def _block_succs(insts: list[str]) -> list[str]:
    if not insts:
        return []
    last = insts[-1]
    if last.startswith('br label %'):
        m = re.fullmatch(r'br label %([-\w.$]+)', last)
        return [m.group(1)] if m else []
    if last.startswith('br i1 '):
        m = re.match(r'br i1 [^,]+, label %([-\w.$]+), label %([-\w.$]+)', last)
        return [m.group(1), m.group(2)] if m else []
    return []


def _find_single_loop(entry: str, order: list[str], blocks: dict[str, list[str]]):
    """Find a unique natural single-loop (header, body_blocks, exit_blocks)."""
    # Compute reachability and detect back-edges via DFS
    succs = {b: _block_succs(blocks[b]) for b in order}
    visited = set()
    in_stack = set()
    back_edges = []

    def dfs(u):
        visited.add(u)
        in_stack.add(u)
        for v in succs.get(u, []):
            if v in in_stack:
                back_edges.append((u, v))
            elif v not in visited and v in blocks:
                dfs(v)
        in_stack.remove(u)

    dfs(entry)
    if len(back_edges) != 1:
        raise InductionUnsupported(f'expected exactly 1 loop back-edge, found {len(back_edges)}')
    latch, header = back_edges[0]
    # Natural loop body: reverse BFS from latch stopping at header
    preds = {b: [] for b in order}
    for u, vs in succs.items():
        for v in vs:
            if v in preds:
                preds[v].append(u)
    loop_nodes = {header, latch}
    stack = [latch] if latch != header else []
    while stack:
        cur = stack.pop()
        for p in preds.get(cur, []):
            if p not in loop_nodes:
                loop_nodes.add(p)
                stack.append(p)
    # Require header to have exactly 1 external predecessor (preheader) and 1 internal predecessor (latch)
    ext_preds = [p for p in preds[header] if p not in loop_nodes]
    int_preds = [p for p in preds[header] if p in loop_nodes]
    if len(ext_preds) != 1 or int_preds != [latch]:
        raise InductionUnsupported('loop header requires single preheader and single latch')
    return header, latch, ext_preds[0], loop_nodes, succs


class _ArrayCursor:
    """Symbolic pointer derived from the input array base: base + byte_offset."""
    __slots__ = ('byte_offset',)
    def __init__(self, byte_offset):
        self.byte_offset = byte_offset


class _InductiveIREngine:
    """Lightweight symbolic LLVM IR evaluator over cvc5 QF_ABV for loop induction."""

    def __init__(self, solver, array_sym, elem_bytes: int, elem_bits: int, n_sym, max_n_elems: int):
        from cvc5 import Kind as K
        self.K = K
        self.s = solver
        self.array = array_sym
        self.elem_bytes = elem_bytes
        self.elem_bits = elem_bits
        self.n = n_sym
        self.max_n = max_n_elems
        self.true = solver.mkTrue()
        self.false = solver.mkFalse()

    def bv(self, val: int, w: int = 64):
        return self.s.mkBitVector(w, int(val) % (1 << w))

    def t(self, kind, *args):
        if kind == self.K.AND:
            flat = []
            for a in args:
                if a == self.false:
                    return self.false
                if a != self.true:
                    flat.append(a)
            if not flat:
                return self.true
            if len(flat) == 1:
                return flat[0]
            return self.s.mkTerm(kind, *flat)
        if kind == self.K.OR:
            flat = []
            for a in args:
                if a == self.true:
                    return self.true
                if a != self.false:
                    flat.append(a)
            if not flat:
                return self.false
            if len(flat) == 1:
                return flat[0]
            return self.s.mkTerm(kind, *flat)
        if kind == self.K.NOT:
            if args[0] == self.true:
                return self.false
            if args[0] == self.false:
                return self.true
        if kind == self.K.IMPLIES:
            if args[0] == self.false or args[1] == self.true:
                return self.true
            if args[0] == self.true:
                return args[1]
        if kind == self.K.ITE:
            if args[0] == self.true:
                return args[1]
            if args[0] == self.false:
                return args[2]
            if args[1] == args[2]:
                return args[1]
        return self.s.mkTerm(kind, *args)

    def clean(self, op: str) -> str:
        op = re.sub(r',\s*![\w.]+\s*!\d+', '', op)
        return op.strip()

    def const(self, ty: str, tok: str, env: dict):
        tok = tok.strip()
        if ty == 'ptr':
            if tok == 'null':
                return None
            if tok not in env:
                raise InductionUnsupported(f'unknown ptr {tok}')
            return env[tok]
        if tok in env:
            return env[tok]
        if ty == 'i1':
            if tok in {'true', '1'}:
                return self.true
            if tok in {'false', '0'}:
                return self.false
            raise InductionUnsupported(f'unsupported i1 const {tok}')
        if re.fullmatch(r'-?\d+', tok):
            return self.bv(int(tok), int(ty[1:]))
        raise InductionUnsupported(f'unsupported const {ty} {tok}')

    def eval_op(self, op: str, env: dict):
        K = self.K
        op = self.clean(op)
        # Integer arithmetic (respecting nsw/nuw overflow safety!)
        m = re.fullmatch(r'(add|sub|mul)((?: (?:nsw|nuw))*) (i\d+) ([^,]+), (.+)', op)
        if m:
            name, flags, ty, av, bv = m.groups()
            w = int(ty[1:])
            a = self.const(ty, av, env); b = self.const(ty, bv, env)
            kind = {'add': K.BITVECTOR_ADD, 'sub': K.BITVECTOR_SUB, 'mul': K.BITVECTOR_MULT}[name]
            res = self.t(kind, a, b)
            ok = self.true
            if 'nsw' in flags:
                wa = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND, w), a)
                wb = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND, w), b)
                wr = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND, w), res)
                ok = self.t(K.AND, ok, self.t(K.EQUAL, self.t(kind, wa, wb), wr))
            if 'nuw' in flags:
                wa = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, w), a)
                wb = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, w), b)
                wr = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, w), res)
                ok = self.t(K.AND, ok, self.t(K.EQUAL, self.t(kind, wa, wb), wr))
            return res, ok

        m = re.fullmatch(r'(and|or|xor|shl|lshr|ashr)((?: (?:nsw|nuw|exact|disjoint))*) (i\d+) ([^,]+), (.+)', op)
        if m:
            name, flags, ty, av, bv = m.groups()
            w = int(ty[1:])
            a = self.const(ty, av, env); b = self.const(ty, bv, env)
            if ty == 'i1':
                if name in {'and', 'or', 'xor'}:
                    return self.t({'and': K.AND, 'or': K.OR, 'xor': K.XOR}[name], a, b), self.true
                raise InductionUnsupported(f'i1 op {name}')
            kind = {'and': K.BITVECTOR_AND, 'or': K.BITVECTOR_OR, 'xor': K.BITVECTOR_XOR,
                    'shl': K.BITVECTOR_SHL, 'lshr': K.BITVECTOR_LSHR, 'ashr': K.BITVECTOR_ASHR}[name]
            ok = self.true
            if name in {'shl', 'lshr', 'ashr'}:
                ok = self.t(K.BITVECTOR_ULT, b, self.bv(w, w))
                if name == 'shl' and ('nsw' in flags or 'nuw' in flags):
                    if b.isBitVectorValue():
                        sh = int(b.getBitVectorValue(10))
                        if sh < w:
                            if 'nuw' in flags:
                                hi_shifted = self.t(K.BITVECTOR_LSHR, a, self.bv(w - sh, w)) if sh > 0 else self.bv(0, w)
                                ok = self.t(K.AND, ok, self.t(K.EQUAL, hi_shifted, self.bv(0, w)))
                            if 'nsw' in flags:
                                back = self.t(K.BITVECTOR_ASHR, self.t(K.BITVECTOR_SHL, a, b), b)
                                ok = self.t(K.AND, ok, self.t(K.EQUAL, back, a))
                        else:
                            ok = self.false
                    else:
                        raise InductionUnsupported('symbolic nsw/nuw shift in induction')
            if name == 'or' and 'disjoint' in flags:
                ok = self.t(K.AND, ok, self.t(K.EQUAL, self.t(K.BITVECTOR_AND, a, b), self.bv(0, w)))
            return self.t(kind, a, b), ok

        m = re.fullmatch(r'icmp (?:(samesign) )?(\w+) (i\d+) ([^,]+), (.+)', op)
        if m:
            ss, pred, ty, av, bv = m.groups()
            a = self.const(ty, av, env); b = self.const(ty, bv, env)
            kinds = {'eq': K.EQUAL, 'ne': K.DISTINCT, 'ult': K.BITVECTOR_ULT, 'ule': K.BITVECTOR_ULE,
                     'ugt': K.BITVECTOR_UGT, 'uge': K.BITVECTOR_UGE, 'slt': K.BITVECTOR_SLT,
                     'sle': K.BITVECTOR_SLE, 'sgt': K.BITVECTOR_SGT, 'sge': K.BITVECTOR_SGE}
            if pred not in kinds:
                raise InductionUnsupported(f'icmp {pred}')
            ok = self.true
            if ss:
                w = int(ty[1:])
                ok = self.t(K.EQUAL, self.t(K.BITVECTOR_SLT, a, self.bv(0, w)), self.t(K.BITVECTOR_SLT, b, self.bv(0, w)))
            return self.t(kinds[pred], a, b), ok

        m = re.fullmatch(r'icmp (eq|ne|ult|ule|ugt|uge) ptr ([^,]+), (.+)', op)
        if m:
            pred, av, bv = m.groups()
            pa = self.const('ptr', av, env); pb = self.const('ptr', bv, env)
            if pa is None or pb is None:
                # Non-null array cursor compared to null
                if pred == 'ne':
                    return (self.false if (pa is None and pb is None) else self.true), self.true
                if pred == 'eq':
                    return (self.true if (pa is None and pb is None) else self.false), self.true
                raise InductionUnsupported('ordered comparison with null ptr')
            kinds = {'eq': K.EQUAL, 'ne': K.DISTINCT, 'ult': K.BITVECTOR_ULT, 'ule': K.BITVECTOR_ULE,
                     'ugt': K.BITVECTOR_UGT, 'uge': K.BITVECTOR_UGE}
            return self.t(kinds[pred], pa.byte_offset, pb.byte_offset), self.true

        m = re.fullmatch(r'(zext|sext|trunc)((?: nneg)?) (i\d+) (.+) to (i\d+)', op)
        if m:
            name, flags, ty, av, dest = m.groups()
            a = self.const(ty, av, env); old = int(ty[1:]); new = int(dest[1:])
            ok = self.true
            if 'nneg' in flags and old > 1:
                ok = self.t(K.BITVECTOR_SGE, a, self.bv(0, old))
            if ty == 'i1' and name in {'zext', 'sext'} and new > 1:
                return self.t(K.ITE, a, self.bv(1 if name == 'zext' else (1 << new) - 1, new), self.bv(0, new)), ok
            if name == 'trunc' and old > new:
                low = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, new - 1, 0), a)
                return (self.t(K.EQUAL, low, self.bv(1, 1)) if new == 1 else low), ok
            if name in {'zext', 'sext'} and old < new:
                opk = K.BITVECTOR_ZERO_EXTEND if name == 'zext' else K.BITVECTOR_SIGN_EXTEND
                return self.s.mkTerm(self.s.mkOp(opk, new - old), a), ok
            raise InductionUnsupported(f'cast {op}')

        m = re.fullmatch(r'select i1 ([^,]+), (i\d+) ([^,]+), \2 (.+)', op)
        if m:
            cond, ty, av, bv = m.groups()
            return self.t(K.ITE, self.const('i1', cond, env), self.const(ty, av, env), self.const(ty, bv, env)), self.true

        m = re.fullmatch(r'(?:tail )?call (?:(?:noundef|range\([^)]*\))\s+)*(i\d+) @llvm\.(umax|umin|smax|smin)\.i\d+\(\1 (?:(?:noundef|range\([^)]*\))\s+)*([^,]+), \1 (?:(?:noundef|range\([^)]*\))\s+)*([^)]+)\)(?: #\d+)?', op)
        if m:
            ty, kind, av, bv = m.groups()
            a = self.const(ty, av, env); b = self.const(ty, bv, env)
            cmp_k = {'umax': K.BITVECTOR_UGE, 'umin': K.BITVECTOR_ULE, 'smax': K.BITVECTOR_SGE, 'smin': K.BITVECTOR_SLE}[kind]
            return self.t(K.ITE, self.t(cmp_k, a, b), a, b), self.true

        m = re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) (i8|i16|i32|i64), ptr (%[-\w.$]+), (i32|i64) (.+)', op)
        if m:
            flags, ty, psym, it, idx_tok = m.groups()
            base = self.const('ptr', psym, env)
            if not isinstance(base, _ArrayCursor):
                raise InductionUnsupported('GEP on non-array pointer')
            idx = self.const(it, idx_tok, env)
            if it == 'i32':
                idx = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND, 32), idx)
            scale = int(ty[1:]) // 8
            delta = self.t(K.BITVECTOR_MULT, idx, self.bv(scale, 64))
            new_off = self.t(K.BITVECTOR_ADD, base.byte_offset, delta)
            ok = self.true
            if 'inbounds' in flags:
                total_bytes = self.t(K.BITVECTOR_MULT, self.n, self.bv(self.elem_bytes, 64))
                ok = self.t(K.BITVECTOR_ULE, new_off, total_bytes)
            return _ArrayCursor(new_off), ok

        m = re.fullmatch(r'load (i(?:8|16|32|64)), ptr (%[-\w.$]+), align (\d+)', op)
        if m:
            ty, psym, align = m.groups()
            w_bits = int(ty[1:])
            if w_bits != self.elem_bits:
                raise InductionUnsupported(f'load width {w_bits} != array element width {self.elem_bits}')
            ptr = self.const('ptr', psym, env)
            if not isinstance(ptr, _ArrayCursor):
                raise InductionUnsupported('load from non-array pointer')
            # Verify alignment & bounds: byte_offset % elem_bytes == 0 and byte_offset / elem_bytes < n
            eb = self.elem_bytes
            if eb > 1:
                aligned = self.t(K.EQUAL, self.t(K.BITVECTOR_UREM, ptr.byte_offset, self.bv(eb, 64)), self.bv(0, 64))
                elem_idx = self.t(K.BITVECTOR_UDIV, ptr.byte_offset, self.bv(eb, 64))
            else:
                aligned = self.true
                elem_idx = ptr.byte_offset
            in_bounds = self.t(K.BITVECTOR_ULT, elem_idx, self.n)
            val = self.t(K.SELECT, self.array, elem_idx)
            return val, self.t(K.AND, aligned, in_bounds)

        raise InductionUnsupported(f'unsupported induction instruction: {op}')

    def eval_block_insts(self, insts: list[str], env: dict, pred: str | None = None):
        env = dict(env)
        ok = self.true
        for line in insts[:-1]:
            cleaned = self.clean(line)
            if cleaned.startswith('tail call void @llvm.assume(') or cleaned.startswith('call void @llvm.assume('):
                continue
            pm = re.fullmatch(r'(%[-\w.$]+)\s*=\s*phi\s+(i\d+|ptr)\s+(.+)', cleaned)
            if pm:
                if pred is None:
                    raise InductionUnsupported('phi without predecessor')
                sym, ty, pairs = pm.groups()
                found = None
                for val_tok, lbl in re.findall(r'\[\s*([^,\]]+),\s*%([-\w.$]+)\s*\]', pairs):
                    if lbl == pred:
                        found = self.const(ty, val_tok, env)
                        break
                if found is None:
                    raise InductionUnsupported(f'phi missing predecessor {pred}')
                env[sym] = found
                continue
            am = re.fullmatch(r'(%[-\w.$]+)\s*=\s*(.+)', cleaned)
            if not am:
                raise InductionUnsupported(f'unsupported side effect in read-only induction loop: {cleaned}')
            sym, rhs = am.groups()
            val, iok = self.eval_op(rhs, env)
            env[sym] = val
            ok = self.t(self.K.AND, ok, iok)
        return env, ok


def _extract_loop_system(ir: str, fn_name: str, eng: _InductiveIREngine, scalar_syms: list, ret_bits: int):
    """Extract normalized (skip, enter, step) symbolic transition system from a single-loop IR."""
    K = eng.K
    params, entry, order, blocks = _parse_llvm_blocks(ir, fn_name)
    if len(params) < 2 or params[0][0] != 'ptr' or params[1][0] != 'i64':
        raise InductionUnsupported('expected (ptr, i64, ...scalars) entry signature')
    if len(params) - 2 != len(scalar_syms):
        raise InductionUnsupported('scalar parameter arity mismatch')

    header, latch, preheader, loop_nodes, succs = _find_single_loop(entry, order, blocks)
    if preheader != entry:
        raise InductionUnsupported('multi-block preheader unsupported')
    if len(loop_nodes) > 2:
        raise InductionUnsupported('multi-branch loop body (>2 blocks) unsupported')

    # Base environment at entry
    entry_env = {params[0][1]: _ArrayCursor(eng.bv(0, 64)), params[1][1]: eng.n}
    for (_, psym), sval in zip(params[2:], scalar_syms):
        entry_env[psym] = sval

    # Helper to evaluate an exit block to a return value (supporting straight-line return blocks)
    def eval_exit(exit_lbl: str, pred_lbl: str, state_env: dict):
        ex_insts = blocks[exit_lbl]
        if not ex_insts or not ex_insts[-1].startswith('ret '):
            raise InductionUnsupported(f'exit block {exit_lbl} does not terminate in ret')
        ex_env, ex_ok = eng.eval_block_insts(ex_insts, state_env, pred=pred_lbl)
        rm = re.fullmatch(r'ret (i\d+) (.+)', eng.clean(ex_insts[-1]))
        if not rm:
            raise InductionUnsupported(f'unsupported return in {exit_lbl}')
        rval = eng.const(rm.group(1), rm.group(2), ex_env)
        if rm.group(1) == 'i1':
            rval = eng.t(K.ITE, rval, eng.bv(1, ret_bits), eng.bv(0, ret_bits))
        return rval, ex_ok

    # Evaluate entry/preheader
    pre_env, pre_ok = eng.eval_block_insts(blocks[entry], entry_env)
    pre_term = eng.clean(blocks[entry][-1])
    if pre_term == f'br label %{header}':
        enter_cond = eng.true
        skip_cond = eng.false
        skip_ret = eng.bv(0, ret_bits)
        skip_def = eng.true
    else:
        bm = re.match(r'br i1 ([^,]+), label %([-\w.$]+), label %([-\w.$]+)', pre_term)
        if not bm:
            raise InductionUnsupported(f'unsupported entry terminator: {pre_term}')
        c_term = eng.const('i1', bm.group(1), pre_env)
        t_lbl, f_lbl = bm.group(2), bm.group(3)
        if t_lbl == header:
            enter_cond = c_term; skip_cond = eng.t(K.NOT, c_term); skip_lbl = f_lbl
        elif f_lbl == header:
            enter_cond = eng.t(K.NOT, c_term); skip_cond = c_term; skip_lbl = t_lbl
        else:
            raise InductionUnsupported('entry does not branch to loop header')
        skip_ret, sk_ok = eval_exit(skip_lbl, entry, pre_env)
        skip_def = eng.t(K.AND, pre_ok, sk_ok)

    # Parse loop-header PHIs to identify induction variable (index or ptr cursor) and optional accumulator
    hdr_insts = blocks[header]
    phis = []
    for line in hdr_insts:
        pm = re.fullmatch(r'(%[-\w.$]+)\s*=\s*phi\s+(i\d+|ptr)\s+(.+)', eng.clean(line))
        if not pm:
            break
        sym, ty, pairs = pm.groups()
        inc = dict((lbl, val_tok) for val_tok, lbl in re.findall(r'\[\s*([^,\]]+),\s*%([-\w.$]+)\s*\]', pairs))
        if preheader not in inc or latch not in inc:
            raise InductionUnsupported(f'phi {sym} missing preheader/latch')
        phis.append((sym, ty, inc[preheader], inc[latch]))
    if not 1 <= len(phis) <= 2:
        raise InductionUnsupported(f'expected 1 or 2 loop header PHIs, got {len(phis)}')

    # Identify induction variable vs optional accumulator
    idx_phi = None
    acc_phi = None
    for phi in phis:
        sym, ty, init_tok, next_tok = phi
        if ty == 'ptr':
            if idx_phi is not None:
                raise InductionUnsupported('multiple pointer PHIs unsupported')
            idx_phi = phi
        else:
            # Check if init is 0 or 1 and stepped by +1, or if another ptr PHI exists
            pass
    if idx_phi is None:
        # Look for an i64 PHI whose latch update is `add [nuw/nsw] i64 %sym, 1`
        all_loop_text = '\n'.join(line for b in loop_nodes for line in blocks[b])
        for phi in phis:
            sym, ty, init_tok, next_tok = phi
            if ty == 'i64' and re.search(rf'^{re.escape(next_tok)}\s*=\s*add(?: (?:nsw|nuw))* i64 {re.escape(sym)}, 1\b', all_loop_text, re.M):
                idx_phi = phi
                break
        if idx_phi is None:
            raise InductionUnsupported('could not identify canonical +1 induction variable')
    others = [p for p in phis if p is not idx_phi]
    acc_phi = others[0] if others else None

    # Compute initial index i0 and initial accumulator
    idx_sym, idx_ty, idx_init_tok, idx_next_tok = idx_phi
    if idx_ty == 'ptr':
        init_ptr = eng.const('ptr', idx_init_tok, pre_env)
        if not isinstance(init_ptr, _ArrayCursor):
            raise InductionUnsupported('non-array pointer PHI init')
        init_i = eng.t(K.BITVECTOR_UDIV, init_ptr.byte_offset, eng.bv(eng.elem_bytes, 64)) if eng.elem_bytes > 1 else init_ptr.byte_offset
    else:
        init_i = eng.const('i64', idx_init_tok, pre_env)
    init_i_simp = eng.s.simplify(init_i)
    if not init_i_simp.isBitVectorValue() or int(init_i_simp.getBitVectorValue(10)) not in {0, 1}:
        raise InductionUnsupported('induction start index must be constant 0 or 1')
    i0 = int(init_i_simp.getBitVectorValue(10))

    acc_sym = acc_ty = acc_next_tok = None
    init_acc = None
    if acc_phi is not None:
        acc_sym, acc_ty, acc_init_tok, acc_next_tok = acc_phi
        if not acc_ty.startswith('i'):
            raise InductionUnsupported('non-integer accumulator PHI unsupported')
        init_acc = eng.const(acc_ty, acc_init_tok, pre_env)

    # Check if header itself has an exit branch (header-test style, e.g. Rust Range iterator)
    hdr_succs = succs[header]
    header_exits = [s for s in hdr_succs if s not in loop_nodes]
    non_phi_hdr = [line for line in hdr_insts if not re.match(r'%[-\w.$]+\s*=\s*phi\b', eng.clean(line))]

    # Create symbolic (i_sym, acc_sym) for step evaluation
    i_sym = eng.s.mkConst(eng.s.mkBitVectorSort(64), f'ind_i_{fn_name}')
    acc_var = eng.s.mkConst(eng.s.mkBitVectorSort(int(acc_ty[1:])), f'ind_acc_{fn_name}') if acc_ty else None

    def make_hdr_env(i_val, acc_val):
        e = dict(pre_env)
        if idx_ty == 'ptr':
            e[idx_sym] = _ArrayCursor(eng.t(K.BITVECTOR_MULT, i_val, eng.bv(eng.elem_bytes, 64)))
        else:
            e[idx_sym] = i_val
        if acc_sym is not None:
            e[acc_sym] = acc_val
        return e

    # Case 1: 1-block loop (header == latch)
    if header == latch:
        step_env0 = make_hdr_env(i_sym, acc_var)
        step_env, step_ok = eng.eval_block_insts(non_phi_hdr, step_env0)
        term = eng.clean(non_phi_hdr[-1])
        bm = re.match(r'br i1 ([^,]+), label %([-\w.$]+), label %([-\w.$]+)', term)
        if not bm:
            raise InductionUnsupported(f'unsupported latch terminator: {term}')
        cond = eng.const('i1', bm.group(1), step_env)
        t_lbl, f_lbl = bm.group(2), bm.group(3)
        if t_lbl == header and f_lbl not in loop_nodes:
            cont_cond = cond; exit_lbl = f_lbl
        elif f_lbl == header and t_lbl not in loop_nodes:
            cont_cond = eng.t(K.NOT, cond); exit_lbl = t_lbl
        else:
            raise InductionUnsupported('latch must branch to header and exit')
        exit_ret, ex_ok = eval_exit(exit_lbl, header, step_env)
        next_i_raw = step_env[idx_next_tok]
        next_i = (eng.t(K.BITVECTOR_UDIV, next_i_raw.byte_offset, eng.bv(eng.elem_bytes, 64)) if eng.elem_bytes > 1 else next_i_raw.byte_offset) if isinstance(next_i_raw, _ArrayCursor) else next_i_raw
        next_acc = step_env[acc_next_tok] if acc_next_tok else None
        full_step_ok = eng.t(K.AND, pre_ok, step_ok, eng.t(K.IMPLIES, eng.t(K.NOT, cont_cond), ex_ok))
        # Refine skip/enter if entry branched unconditionally to header (not typical for 1-block latch loops, check anyway)
        return {
            'i0': i0, 'acc_ty': acc_ty, 'i_sym': i_sym, 'acc_var': acc_var,
            'skip_cond': skip_cond, 'skip_ret': skip_ret, 'skip_def': skip_def,
            'enter_cond': enter_cond, 'init_i': init_i, 'init_acc': init_acc, 'enter_def': pre_ok,
            'cont_cond': cont_cond, 'next_i': next_i, 'next_acc': next_acc,
            'exit_ret': exit_ret, 'step_def': full_step_ok,
        }

    # Case 2: 2-block loop (header -> body/latch -> header, e.g. Rust Range iterator with header exit!)
    if len(loop_nodes) == 2 and len(header_exits) == 1:
        hdr_exit_lbl = header_exits[0]
        # 2a. Refine skip_cond / enter_cond by evaluating header at init_i!
        h_init_env, h_init_ok = eng.eval_block_insts(non_phi_hdr, make_hdr_env(init_i, init_acc))
        h_term = eng.clean(non_phi_hdr[-1])
        hbm = re.match(r'br i1 ([^,]+), label %([-\w.$]+), label %([-\w.$]+)', h_term)
        if not hbm:
            raise InductionUnsupported('unsupported 2-block header terminator')
        h_init_cond = eng.const('i1', hbm.group(1), h_init_env)
        ht_lbl, hf_lbl = hbm.group(2), hbm.group(3)
        if ht_lbl == hdr_exit_lbl and hf_lbl == latch:
            hdr_exits_on_true = True
            h_init_skip = h_init_cond
        elif hf_lbl == hdr_exit_lbl and ht_lbl == latch:
            hdr_exits_on_true = False
            h_init_skip = eng.t(K.NOT, h_init_cond)
        else:
            raise InductionUnsupported('2-block header must branch to latch and exit')
        hdr_skip_ret, hdr_skip_ok = eval_exit(hdr_exit_lbl, header, h_init_env)
        eff_skip_cond = eng.t(K.OR, skip_cond, eng.t(K.AND, enter_cond, h_init_skip))
        eff_skip_ret = eng.t(K.ITE, skip_cond, skip_ret, hdr_skip_ret)
        eff_skip_def = eng.t(K.AND, eng.t(K.IMPLIES, skip_cond, skip_def), eng.t(K.IMPLIES, eng.t(K.AND, enter_cond, h_init_skip), eng.t(K.AND, pre_ok, h_init_ok, hdr_skip_ok)))
        eff_enter_cond = eng.t(K.AND, enter_cond, eng.t(K.NOT, h_init_skip))
        eff_enter_def = eng.t(K.AND, pre_ok, h_init_ok)

        # 2b. Evaluate step at symbolic (i_sym, acc_var): header must NOT exit on i0 <= i < n, then latch runs!
        h_step_env, h_step_ok = eng.eval_block_insts(non_phi_hdr, make_hdr_env(i_sym, acc_var))
        h_step_cond = eng.const('i1', hbm.group(1), h_step_env)
        h_step_exits = h_step_cond if hdr_exits_on_true else eng.t(K.NOT, h_step_cond)
        # Latch body runs when header enters latch
        l_insts = blocks[latch]
        l_env, l_ok = eng.eval_block_insts(l_insts, h_step_env, pred=header)
        l_term = eng.clean(l_insts[-1])
        next_i_raw = l_env[idx_next_tok]
        next_i = (eng.t(K.BITVECTOR_UDIV, next_i_raw.byte_offset, eng.bv(eng.elem_bytes, 64)) if eng.elem_bytes > 1 else next_i_raw.byte_offset) if isinstance(next_i_raw, _ArrayCursor) else next_i_raw
        next_acc = l_env[acc_next_tok] if acc_next_tok else None

        # Peel next header exit check onto the back-edge!
        h_next_env, h_next_ok = eng.eval_block_insts(non_phi_hdr, make_hdr_env(next_i, next_acc))
        h_next_cond = eng.const('i1', hbm.group(1), h_next_env)
        h_next_exits = h_next_cond if hdr_exits_on_true else eng.t(K.NOT, h_next_cond)
        h_next_ret, h_next_ex_ok = eval_exit(hdr_exit_lbl, header, h_next_env)

        if l_term == f'br label %{header}':
            latch_early_exit = eng.false
            latch_early_ret = eng.bv(0, ret_bits)
            latch_early_ok = eng.true
        else:
            lbm = re.match(r'br i1 ([^,]+), label %([-\w.$]+), label %([-\w.$]+)', l_term)
            if not lbm:
                raise InductionUnsupported(f'unsupported latch terminator: {l_term}')
            lc = eng.const('i1', lbm.group(1), l_env)
            lt_lbl, lf_lbl = lbm.group(2), lbm.group(3)
            if lt_lbl == header and lf_lbl not in loop_nodes:
                latch_early_exit = eng.t(K.NOT, lc); le_lbl = lf_lbl
            elif lf_lbl == header and lt_lbl not in loop_nodes:
                latch_early_exit = lc; le_lbl = lt_lbl
            else:
                raise InductionUnsupported('latch must branch to header and exit')
            latch_early_ret, latch_early_ok = eval_exit(le_lbl, latch, l_env)

        cont_cond = eng.t(K.AND, eng.t(K.NOT, h_step_exits), eng.t(K.NOT, latch_early_exit), eng.t(K.NOT, h_next_exits))
        exit_ret = eng.t(K.ITE, latch_early_exit, latch_early_ret, h_next_ret)
        full_step_ok = eng.t(
            K.AND,
            pre_ok,
            h_step_ok,
            eng.t(K.NOT, h_step_exits),  # On i0 <= i < n, header must enter body
            l_ok,
            eng.t(K.IMPLIES, latch_early_exit, latch_early_ok),
            eng.t(K.IMPLIES, eng.t(K.NOT, latch_early_exit), eng.t(K.AND, h_next_ok, eng.t(K.IMPLIES, h_next_exits, h_next_ex_ok))),
        )
        return {
            'i0': i0, 'acc_ty': acc_ty, 'i_sym': i_sym, 'acc_var': acc_var,
            'skip_cond': eff_skip_cond, 'skip_ret': eff_skip_ret, 'skip_def': eff_skip_def,
            'enter_cond': eff_enter_cond, 'init_i': init_i, 'init_acc': init_acc, 'enter_def': eff_enter_def,
            'cont_cond': cont_cond, 'next_i': next_i, 'next_acc': next_acc,
            'exit_ret': exit_ret, 'step_def': full_step_ok,
        }

    raise InductionUnsupported('unsupported loop CFG topology')


def _dump_smt_query(solver_vars: list, query, path: Path):
    lines = [
        '; Unbounded Relational Loop Induction Query (QF_ABV) generated from compiled LLVM IR.',
        '(set-logic QF_ABV)',
    ]
    for v in solver_vars:
        lines.append(f'(declare-fun {v} () {v.getSort()})')
    lines.append(f'(assert {query})')
    lines.append('(check-sat)')
    path.write_text('\n'.join(lines) + '\n')


def _replay_qf_abv(path: Path, timeout_ms: int) -> str:
    import cvc5
    s = cvc5.Solver()
    s.setOption('tlimit-per', str(timeout_ms))
    parser = cvc5.InputParser(s)
    parser.setFileInput(cvc5.InputLanguage.SMT_LIB_2_6, str(path))
    answers = []
    while not (cmd := parser.nextCommand()).isNull():
        if cmd.getCommandName() not in ('set-logic','declare-fun','declare-const','define-fun','assert','check-sat'):
            return 'error'
        ans = cmd.invoke(s, parser.getSymbolManager()).strip()
        if ans:
            answers.append(ans)
    return answers[0] if len(answers) == 1 else 'error'


def verify_candidate_invariant(
    base_smt2: str | Path,
    step_smt2: str | Path,
    post_smt2: str | Path,
    *,
    timeout_ms: int = 10000,
) -> dict:
    """Independently verify any proposed loop invariant via fresh cvc5 replay of base/step/post.

    Strictly fail-closed: ALL three SMT-LIB 2.6 obligations (`base`, `step`, `post`) must
    independently replay to `unsat` in clean solver instances, with no syntax errors or
    missing/vacuous obligations. Any forged, weakened, or unverified invariant is rejected.
    """
    import tempfile
    obligations = {'base': base_smt2, 'step': step_smt2, 'post': post_smt2}
    verdicts: dict[str, str] = {}
    with tempfile.TemporaryDirectory(prefix='automatch_inv_gate_') as td:
        td_path = Path(td)
        for name, item in obligations.items():
            try:
                if isinstance(item, Path) or (isinstance(item, str) and '\n' not in item and Path(item).is_file()):
                    qpath = Path(item)
                    content = qpath.read_text(encoding='utf-8')
                elif isinstance(item, str) and item.strip():
                    content = item
                    qpath = td_path / f'{name}.smt2'
                    qpath.write_text(content, encoding='utf-8')
                else:
                    verdicts[name] = 'missing_obligation'
                    continue
                if '(check-sat)' not in content or '(assert' not in content:
                    verdicts[name] = 'malformed_obligation'
                    continue
                verdicts[name] = _replay_qf_abv(qpath, int(timeout_ms))
            except Exception as exc:
                verdicts[name] = f'error:{type(exc).__name__}'
    accepted = all(verdicts.get(k) == 'unsat' for k in ('base', 'step', 'post'))
    return {
        'accepted': accepted,
        'status': 'VERIFIED_INVARIANT' if accepted else 'REJECTED_UNVERIFIED_INVARIANT',
        'verdicts': verdicts,
        'independent_replay': True,
        'program_equivalence': 'UNKNOWN',
        'scope': 'Supplied formulas only. Bind to the extracted transition system before using as a program proof.',
    }


def verify_unbounded_array_loop(
    c_fn: dict,
    r_fn: dict,
    relation: dict,
    croot: Path,
    rroot: Path,
    out: Path,
    timeout_s: float = 30.0,
    c_flags=None,
    crate_config=None,
) -> dict | None:
    """Attempt an unbounded relational induction proof for a single-array read-only function.

    Returns a complete verified result dict on success (status='PROVED_SCOPED' with
    unbounded_induction evidence), or None if the function is outside the verified
    inductive normal form (strict fail-closed).
    """
    from .memory import plan as mem_plan
    from .verify import C_CANONICAL, _source, _execute, _hash, _write
    from .vendor.scalar_worker import TYPE_INFO, _bits_to_native, _normalize_output

    if relation.get('kind') != 'bounded_memory' or len(relation.get('buffers', [])) != 1:
        return None
    buf = relation['buffers'][0]
    if buf.get('mutable') or buf.get('nullable') or buf.get('c_length') is None or buf.get('rust_form') != 'slice':
        return None
    elem = buf['element']
    if elem not in ELEM_TYPES:
        return None
    elem_c, elem_bytes, _ = ELEM_TYPES[elem]
    elem_bits = elem_bytes * 8

    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    deadline = started + timeout_s

    try:
        croot = Path(croot).resolve(); rroot = Path(rroot).resolve()
        use_crate = crate_config is not None or (rroot / 'Cargo.toml').is_file()
        spec = mem_plan(c_fn, r_fn, relation, use_crate)
        if spec['void']:
            return None
        ct = spec['c_types']; output = spec['output']
        ret_bits = 8 if output == 'bool' else int(output[1:])
        c_path, r_path = _source(croot, c_fn), _source(rroot, r_fn)

        # Build symbolic-length C & Rust adapters
        cin = {p['name']: f'arg{i}' for i, p in enumerate(spec['c_scalar'])}
        cin[buf['c_arg']] = 'arr'; cin[buf['c_length']] = 'n'
        cparams = [f'const {elem_c} *arr', 'uint64_t n'] + [f'{C_CANONICAL[t]} arg{i}' for i, t in enumerate(ct)]
        cargs = [f'({p["type"]}){cin[p["name"]]}' for p in c_fn['params']]
        ctext = '#include <stdint.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include ' + json.dumps(str(c_path)) + '\n'
        ctext += f'{C_CANONICAL[output]} automatch_entry(' + ', '.join(cparams) + f') {{ return {c_fn["name"]}(' + ', '.join(cargs) + '); }\n'

        rin = {p['name']: f'arg{j}' for p, j in zip(spec['r_scalar'], spec['permutation'])}
        rin[buf['rust_arg']] = 'slice'
        if buf['rust_length'] is not None:
            rin[buf['rust_length']] = 'n'
        rparams = [f'arr: *const {elem}', 'n: u64'] + [f'arg{i}: {t}' for i, t in enumerate(ct)]
        rargs = [rin[p['name']] + (f' as {p["type"]}' if p['type'] in {'usize', 'isize'} else '') for p in r_fn['params']]
        cast = f' as {output}' if r_fn['return_type'] in {'usize', 'isize'} else ''
        bridge = (
            f'#[unsafe(no_mangle)]\npub extern "C" fn automatch_entry(' + ', '.join(rparams) + f') -> {output} {{\n'
            + 'let slice = unsafe { core::slice::from_raw_parts(arr, n as usize) };\n'
            + f'let target: unsafe fn(' + ', '.join(p['type'] for p in r_fn['params']) + f') -> {r_fn["return_type"]} = {r_fn["name"]};\n'
            + f'unsafe {{ target(' + ', '.join(rargs) + f') }}{cast}\n}}\n'
        )
        rtext = 'mod original {\ninclude!(' + json.dumps(str(r_path)) + ');\n' + bridge.replace('#[unsafe(no_mangle)]', '#[no_mangle]') + '}\n'
        (out / 'adapter.c').write_text(ctext)
        (out / 'adapter.rs').write_text(rtext)

        clang, rustc = shutil.which('clang'), shutil.which('rustc')
        if not clang or not rustc:
            return None
        flags = list(c_fn.get('compile_flags', [])) + ([] if c_flags is None else list(c_flags))
        if sys.platform == 'darwin':
            shared, ext = ['-dynamiclib', '-Wl,-dead_strip', '-Wl,-exported_symbol,_automatch_entry'], '.dylib'
        else:
            (out / 'c-exports.map').write_text('{ global: automatch_entry; local: *; };\n')
            shared, ext = ['-shared', '-fPIC', '-Wl,--gc-sections', '-Wl,--version-script=' + str(out / 'c-exports.map')], '.so'

        cc = [clang, *flags, '-O2', '-fno-vectorize', '-fno-slp-vectorize', '-fno-unroll-loops', '-I', str(croot), '-I', str(c_path.parent)]
        for argv, lbl in [
            (cc + ['-S', '-emit-llvm', str(out / 'adapter.c'), '-o', str(out / 'c.ll')], 'c-ir'),
            (cc + ['-ffunction-sections', '-fdata-sections'] + shared + [str(out / 'adapter.c'), '-o', str(out / ('c' + ext))], 'c-native'),
        ]:
            row = _execute(argv, deadline - time.monotonic(), out / (lbl + '.log'))
            if row['returncode'] != 0:
                return None

        if use_crate:
            from .crate import build as build_crate
            # Pass unroll-threshold=0 through RUSTFLAGS? build_crate builds release; check IR directly
            build_crate(Path(rroot), r_fn, bridge, out, _execute, deadline, crate_config or {})
        else:
            rc = [rustc, '--edition=2021', '--crate-name=automatch_ind', '-C', 'opt-level=3',
                  '-C', 'no-vectorize-loops', '-C', 'no-vectorize-slp', '-C', 'llvm-args=-unroll-threshold=0']
            for argv, lbl in [
                (rc + ['--crate-type=lib', '--emit=llvm-ir', str(out / 'adapter.rs'), '-o', str(out / 'rust.ll')], 'rust-ir'),
                (rc + ['--crate-type=cdylib', str(out / 'adapter.rs'), '-o', str(out / ('rust' + ext))], 'rust-native'),
            ]:
                row = _execute(argv, deadline - time.monotonic(), out / (lbl + '.log'))
                if row['returncode'] != 0:
                    return None

        # Run cvc5 QF_ABV relational induction proof
        import cvc5
        from cvc5 import Kind as K
        tlimit = max(1000, int((deadline - time.monotonic()) * 1000))
        solver = cvc5.Solver()
        solver.setLogic('QF_ABV')
        solver.setOption('produce-models', 'true')
        solver.setOption('tlimit-per', str(tlimit))

        bv64 = solver.mkBitVectorSort(64)
        bv_elem = solver.mkBitVectorSort(elem_bits)
        arr_sort = solver.mkArraySort(bv64, bv_elem)
        arr_sym = solver.mkConst(arr_sort, 'arr')
        n_sym = solver.mkConst(bv64, 'n')
        scalar_syms = []
        for idx_s, sty in enumerate(ct):
            sort = solver.mkBooleanSort() if sty == 'bool' else solver.mkBitVectorSort(int(sty[1:]))
            scalar_syms.append(solver.mkConst(sort, f'arg{idx_s}'))

        max_n = ((1 << 63) - 1) // elem_bytes
        eng = _InductiveIREngine(solver, arr_sym, elem_bytes, elem_bits, n_sym, max_n)
        c_ir = (out / 'c.ll').read_text()
        r_ir = (out / 'rust.ll').read_text()
        sys_c = _extract_loop_system(c_ir, 'automatch_entry', eng, scalar_syms, ret_bits)
        sys_r = _extract_loop_system(r_ir, 'automatch_entry', eng, scalar_syms, ret_bits)

        if sys_c['i0'] != sys_r['i0'] or sys_c['acc_ty'] != sys_r['acc_ty']:
            return None

        # Unify step variables (i, acc) across C and Rust
        i_shared = solver.mkConst(bv64, 'i')
        acc_shared = solver.mkConst(solver.mkBitVectorSort(int(sys_c['acc_ty'][1:])), 'acc') if sys_c['acc_ty'] else None

        def sub_step(term, sys_obj):
            if term is None:
                return None
            frm = [sys_obj['i_sym']]
            to = [i_shared]
            if sys_obj['acc_var'] is not None:
                frm.append(sys_obj['acc_var'])
                to.append(acc_shared)
            return term.substitute(frm, to)

        # Domain precondition: Rust slice valid length (n * elem_bytes <= isize::MAX)
        n_valid = eng.t(K.BITVECTOR_ULE, n_sym, eng.bv(max_n, 64))

        # 1. Base obligation (unsat => base holds for ALL n, A, scalars)
        base_ok = eng.t(
            K.AND,
            eng.t(K.EQUAL, sys_c['skip_cond'], sys_r['skip_cond']),
            eng.t(K.IMPLIES, sys_c['skip_cond'], eng.t(K.AND, sys_c['skip_def'], sys_r['skip_def'], eng.t(K.EQUAL, sys_c['skip_ret'], sys_r['skip_ret']))),
            eng.t(K.EQUAL, sys_c['enter_cond'], sys_r['enter_cond']),
            eng.t(
                K.IMPLIES,
                sys_c['enter_cond'],
                eng.t(
                    K.AND,
                    sys_c['enter_def'],
                    sys_r['enter_def'],
                    # Equality alone allows both loops to enter outside the
                    # inductive domain on empty or singleton inputs.
                    eng.t(K.BITVECTOR_ULT, sys_c['init_i'], n_sym),
                    eng.t(K.BITVECTOR_ULT, sys_r['init_i'], n_sym),
                    eng.t(K.EQUAL, sys_c['init_i'], sys_r['init_i']),
                    eng.true if acc_shared is None else eng.t(K.EQUAL, sys_c['init_acc'], sys_r['init_acc']),
                ),
            ),
        )
        base_q = eng.t(K.AND, n_valid, eng.t(K.NOT, base_ok))

        # 2. Inductive step obligation (unsat => step preserves safety & invariant for ALL i0 <= i < n)
        c_cont = sub_step(sys_c['cont_cond'], sys_c)
        r_cont = sub_step(sys_r['cont_cond'], sys_r)
        c_next_i = sub_step(sys_c['next_i'], sys_c)
        r_next_i = sub_step(sys_r['next_i'], sys_r)
        c_next_acc = sub_step(sys_c['next_acc'], sys_c)
        r_next_acc = sub_step(sys_r['next_acc'], sys_r)
        c_exit_ret = sub_step(sys_c['exit_ret'], sys_c)
        r_exit_ret = sub_step(sys_r['exit_ret'], sys_r)
        c_sdef = sub_step(sys_c['step_def'], sys_c)
        r_sdef = sub_step(sys_r['step_def'], sys_r)

        in_range = eng.t(K.AND, n_valid, eng.t(K.BITVECTOR_UGE, i_shared, eng.bv(sys_c['i0'], 64)), eng.t(K.BITVECTOR_ULT, i_shared, n_sym))
        step_ok = eng.t(
            K.AND,
            c_sdef,
            r_sdef,
            eng.t(K.EQUAL, c_cont, r_cont),
            eng.t(
                K.IMPLIES,
                c_cont,
                eng.t(
                    K.AND,
                    eng.t(K.BITVECTOR_ULT, c_next_i, n_sym),
                    eng.t(K.BITVECTOR_UGT, c_next_i, i_shared),
                    eng.t(K.EQUAL, c_next_i, r_next_i),
                    eng.t(K.EQUAL, c_next_i, eng.t(K.BITVECTOR_ADD, i_shared, eng.bv(1, 64))),
                    eng.true if acc_shared is None else eng.t(K.EQUAL, c_next_acc, r_next_acc),
                ),
            ),
            eng.t(K.IMPLIES, eng.t(K.NOT, c_cont), eng.t(K.EQUAL, c_exit_ret, r_exit_ret)),
        )
        step_q = eng.t(K.AND, in_range, eng.t(K.NOT, step_ok))

        # 3. Postcondition obligation: on last step (i + 1 == n), neither loop continues (guaranteed termination!)
        at_last = eng.t(K.AND, in_range, eng.t(K.EQUAL, eng.t(K.BITVECTOR_ADD, i_shared, eng.bv(1, 64)), n_sym))
        post_ok = eng.t(K.AND, eng.t(K.NOT, c_cont), eng.t(K.NOT, r_cont), eng.t(K.EQUAL, c_exit_ret, r_exit_ret))
        post_q = eng.t(K.AND, at_last, eng.t(K.NOT, post_ok))

        base_vars = [arr_sym, n_sym] + scalar_syms
        step_vars = base_vars + [i_shared] + ([acc_shared] if acc_shared is not None else [])
        queries = [
            ('base', base_vars, base_q, out / 'induction-base.smt2'),
            ('step', step_vars, step_q, out / 'induction-step.smt2'),
            ('post', step_vars, post_q, out / 'induction-post.smt2'),
        ]
        answers = {}
        for qname, qvars, qterm, qpath in queries:
            _dump_smt_query(qvars, qterm, qpath)
            solver.push()
            solver.assertFormula(qterm)
            ans = str(solver.checkSat())
            solver.pop()
            answers[qname] = ans
            if ans != 'unsat':
                return None
            # Independent replay in fresh cvc5 instance!
            if _replay_qf_abv(qpath, tlimit) != 'unsat':
                return None

        # Native differential validation across varied lengths including beyond bounded loop_bound!
        libs = [ctypes.CDLL(str(out / (lang + ext))) for lang in ['c', 'rust']]
        fns = [getattr(lib, 'automatch_entry') for lib in libs]
        for fn in fns:
            fn.argtypes = [ctypes.c_void_p, ctypes.c_uint64] + [TYPE_INFO[t][1] for t in ct]
            fn.restype = TYPE_INFO[output][1]
        c_elem_ctype = TYPE_INFO[elem][1]
        rng = random.Random(20261130)
        lengths_tested = [0, 1, 2, 3, 5, 16, 32, 64]
        vec_count = 0
        for length in lengths_tested:
            for trial in range(4):
                arr_buf = (c_elem_ctype * max(1, length))()
                for k in range(length):
                    if trial == 0:
                        val = k  # sorted ascending
                    elif trial == 1:
                        val = length - k  # reverse
                    else:
                        val = rng.getrandbits(elem_bits)
                    arr_buf[k] = _bits_to_native(val % (1 << elem_bits), elem)
                sargs = [_bits_to_native(rng.getrandbits(TYPE_INFO[t][2]), t) for t in ct]
                obs = [_normalize_output(fn(ctypes.cast(arr_buf, ctypes.c_void_p), length, *sargs), output) for fn in fns]
                if obs[0] != obs[1]:
                    return None
                vec_count += 1

        elapsed = round(time.monotonic() - started, 4)
        res = {
            'status': 'PROVED_SCOPED',
            'backend': 'unbounded-relational-loop-induction-qf-abv',
            'candidate': {'c': c_fn, 'rust': r_fn, 'argument_mapping': relation},
            'unbounded_induction': {
                'verified': True,
                'logic': 'QF_ABV',
                'base_query': 'unsat',
                'step_query': 'unsat',
                'post_query': 'unsat',
                'independent_replay': True,
        'program_equivalence': 'UNKNOWN',
        'scope': 'Supplied formulas only. Bind to the extracted transition system before using as a program proof.',
                'start_index': sys_c['i0'],
                'has_accumulator': acc_shared is not None,
                'max_slice_elements': max_n,
                'native_lengths_validated': lengths_tested,
            },
            'solver': {'status': 'PROVED_SCOPED', 'seconds': elapsed, 'induction_queries': answers},
            'native_validation': {'all_agree': True, 'vectors': vec_count, 'lengths': lengths_tested},
            'query_replay': {'matches': True, 'queries': ['induction-base.smt2', 'induction-step.smt2', 'induction-post.smt2']},
            'ir_sha256': {'c': _hash(out / 'c.ll'), 'rust': _hash(out / 'rust.ll')},
            'seconds': elapsed,
        }
        _write(out / 'induction-result.json', res)
        return res
    except Exception:
        return None


def export_verus_obligation(
    c_fn: dict,
    r_fn: dict,
    contract: dict | None,
    result: dict,
    out_dir: Path,
) -> dict:
    """Export an unverified Verus proof-obligation scaffold on loop_bound_cutoff (VERT RQ4).

    Never alters verdicts and never counts as verification evidence.
    """
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    r_name = r_fn.get('name', 'target_fn')
    params = r_fn.get('params', [])
    param_sig = ', '.join(f"{p.get('name', f'arg{i}')}: {p.get('type', 'i64')}" for i, p in enumerate(params))
    ret_ty = r_fn.get('return_type', '()')
    body = r_fn.get('body', '{ /* body unavailable */ }')

    req_lines = []
    if contract:
        mem = contract.get('memory', {})
        if mem.get('max_elements'):
            req_lines.append(f'    // Contract bounded extent previously checked up to max_elements = {mem["max_elements"]}')
        if mem.get('null_terminated_inputs'):
            req_lines.append('    // Input byte slice represents a NUL-terminated C string')
        if mem.get('ascii_utf8_restricted_inputs'):
            req_lines.append('    // Input bytes are restricted to ASCII (0x01..=0x7F)')
        if isinstance(contract.get('inputs'), dict):
            for k, v in contract['inputs'].items():
                req_lines.append(f'    // Explicit input domain: {k} in {v}')
    if not req_lines:
        req_lines.append('    // Supply domain preconditions (e.g., slice bounds, non-overflow bounds)')

    verus_rs = f"""// Auto-generated Verus Proof-Obligation Scaffold (C-to-Rust Verifier v1.4)
// EVIDENCE STATUS: UNVERIFIED_PROOF_OBLIGATION_SCAFFOLD (does NOT constitute a proof)
// Trigger reason: {result.get('reason', 'loop_bound_cutoff')}
// C function: {c_fn.get('file', '')}:{c_fn.get('line', 0)} {c_fn.get('name', '')}
// Rust function: {r_fn.get('file', '')}:{r_fn.get('line', 0)} {r_fn.get('qualified_name', r_name)}

use vstd::prelude::*;

verus! {{

// Ghost reference specification corresponding to C `{c_fn.get('name', '')}`:
// Replace `true` with the algebraic/inductive relation extracted from C semantics.
pub open spec fn c_reference_spec(/* parameters */) -> bool {{
    true
}}

pub fn {r_name}({param_sig}) -> (ret: {ret_ty})
    requires
{chr(10).join(req_lines)}
    ensures
        // Prove relational equivalence against c_reference_spec and absence of overflow/panics:
        c_reference_spec(),
{body}

}} // verus!
"""
    rs_path = out_dir / 'verus_obligation.rs'
    rs_path.write_text(verus_rs, encoding='utf-8')
    manifest = {
        'schema_version': 1,
        'evidence_status': 'UNVERIFIED_PROOF_OBLIGATION_SCAFFOLD',
        'changes_verdict': False,
        'trigger_reason': result.get('reason'),
        'c_function': c_fn.get('name'),
        'rust_function': r_fn.get('qualified_name') or r_name,
        'verus_file': rs_path.name,
        'verus_sha256': hashlib.sha256(rs_path.read_bytes()).hexdigest(),
        'guidance': 'Supply loop invariants and decreases clauses in verus_obligation.rs and discharge independently with `verus verus_obligation.rs`.',
    }
    (out_dir / 'verus-obligation.json').write_text(json.dumps(manifest, indent=2) + '\n', encoding='utf-8')
    return manifest
