#!/usr/bin/env python3
"""Fail-closed relational executor for scalar, acyclic LLVM IR.

The compiler-produced function bodies, not reimplementations of source algorithms,
are translated to SMT. Unsupported IR is UNKNOWN. Compilers, adapters, this
translator and cvc5 remain in the trusted computing base. See README.md.
"""
import argparse
import hashlib
import json
import re
import struct
import time
from pathlib import Path
import cvc5
from cvc5 import Kind as K


class Unsupported(Exception):
    pass


def split_args(text):
    parts=[];start=0;depth=0
    for i,ch in enumerate(text):
        if ch in '([{<':depth+=1
        elif ch in ')]}>':depth-=1
        elif ch==',' and depth==0:parts.append(text[start:i].strip());start=i+1
        if depth<0:raise Unsupported('unbalanced argument syntax')
    if depth:raise Unsupported('unbalanced argument syntax')
    parts.append(text[start:].strip())
    return parts


class Engine:
    def __init__(self, timeout=30000):
        self._timeout_ms = int(timeout)
        self.s = cvc5.Solver()
        self.s.setLogic('ALL')
        self.s.setOption('produce-models', 'true')
        self.s.setOption('tlimit-per', str(self._timeout_ms))
        self.s.setOption('incremental', 'true')
        self.true = self.s.mkBoolean(True)
        self.false = self.s.mkBoolean(False)
        self.rm = self.s.mkRoundingMode(cvc5.RoundingMode.ROUND_NEAREST_TIES_TO_EVEN)
        self._fp_bits = {}
        self.inputs = []
        self.input_types = []
        self.values = []
        self.loop_bound = 0
        self.cutoffs = []
        self._current_path = self.true
        self._term_cache = {}
        self._smt_pruning_enabled = True
        self._smt_prune_limit = 1024
        self._smt_prune_tlimit_ms = 20
        self._side_smt_prune_queries = 0
        self._prune_cache = {}
        self._solver_stats = {
            'terms_created': 0,
            'terms_folded': 0,
            'cache_hits': 0,
            'branches_pruned': 0,
            'smt_branches_pruned': 0,
            'smt_prune_queries': 0,
            'incremental_pre_reused': False,
        }

    def _is_path_smt_unsat(self, path):
        """Sound bounded SMT check: returns True ONLY if cvc5 proves `pre ∧ path` UNSAT."""
        if not self._smt_pruning_enabled or path == self.true:
            return False
        if path in self._prune_cache:
            return self._prune_cache[path]
        if self._side_smt_prune_queries >= self._smt_prune_limit:
            return False
        self._side_smt_prune_queries += 1
        self._solver_stats['smt_prune_queries'] += 1
        is_unsat = False
        try:
            self.s.setOption('tlimit-per', str(self._smt_prune_tlimit_ms))
        except Exception:
            pass
        try:
            self.s.push()
            self.s.assertFormula(path)
            res = self.s.checkSat()
            self.s.pop()
            is_unsat = bool(res.isUnsat())
        except Exception:
            try:
                self.s.pop()
            except Exception:
                pass
            is_unsat = False
        finally:
            try:
                self.s.setOption('tlimit-per', str(self._timeout_ms))
            except Exception:
                pass
        self._prune_cache[path] = is_unsat
        return is_unsat

    def t(self, kind, *args):
        # Soundness-preserving constant folding and identity simplification
        if kind == K.NOT and len(args) == 1:
            a = args[0]
            if a == self.true:
                self._solver_stats['terms_folded'] += 1
                return self.false
            if a == self.false:
                self._solver_stats['terms_folded'] += 1
                return self.true
            if a.getKind() == K.NOT:
                self._solver_stats['terms_folded'] += 1
                return a[0]
        elif kind in (K.BITVECTOR_UREM, K.BITVECTOR_UDIV) and len(args) == 2:
            a, b = args
            if b.isBitVectorValue():
                w = b.getSort().getBitVectorSize()
                d = int(b.getBitVectorValue(10))
                if d > 0 and (d & (d - 1)) == 0:
                    self._solver_stats['terms_folded'] += 1
                    if kind == K.BITVECTOR_UREM:
                        return self.t(K.BITVECTOR_AND, a, self.s.mkBitVector(w, d - 1))
                    k_sh = d.bit_length() - 1
                    return a if k_sh == 0 else self.t(K.BITVECTOR_LSHR, a, self.s.mkBitVector(w, k_sh))
                if a.getKind() == K.BITVECTOR_ZERO_EXTEND and a.getNumChildren() == 1:
                    inner = a[0]
                    w_in = inner.getSort().getBitVectorSize()
                    if 0 < d < (1 << w_in) and w_in < w:
                        self._solver_stats['terms_folded'] += 1
                        narrow = self.s.mkTerm(kind, inner, self.s.mkBitVector(w_in, d))
                        return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, w - w_in), narrow)
            elif a.getKind() == K.BITVECTOR_ZERO_EXTEND and b.getKind() == K.BITVECTOR_ZERO_EXTEND:
                w = a.getSort().getBitVectorSize()
                ai, bi = a[0], b[0]
                wa, wb = ai.getSort().getBitVectorSize(), bi.getSort().getBitVectorSize()
                wn = max(wa, wb)
                if wn < w:
                    self._solver_stats['terms_folded'] += 1
                    if wa < wn:
                        ai = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, wn - wa), ai)
                    if wb < wn:
                        bi = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, wn - wb), bi)
                    narrow = self.s.mkTerm(kind, ai, bi)
                    return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, w - wn), narrow)
        elif kind == K.BITVECTOR_MULT and len(args) == 2:
            a, b = args
            if a.isBitVectorValue() and not b.isBitVectorValue():
                a, b = b, a
            if b.isBitVectorValue():
                bv = int(b.getBitVectorValue(10))
                if bv == 0:
                    self._solver_stats['terms_folded'] += 1
                    return b
                if bv == 1:
                    self._solver_stats['terms_folded'] += 1
                    return a
                if a.isBitVectorValue():
                    w = a.getSort().getBitVectorSize()
                    self._solver_stats['terms_folded'] += 1
                    return self.s.mkBitVector(w, (int(a.getBitVectorValue(10)) * bv) & ((1 << w) - 1))
        elif kind in (K.BITVECTOR_SHL, K.BITVECTOR_LSHR) and len(args) == 2:
            a, b = args
            if b.isBitVectorValue():
                w = a.getSort().getBitVectorSize()
                sh = int(b.getBitVectorValue(10))
                if sh == 0:
                    self._solver_stats['terms_folded'] += 1
                    return a
                if sh >= w:
                    self._solver_stats['terms_folded'] += 1
                    return self.s.mkBitVector(w, 0)
                if a.isBitVectorValue():
                    av = int(a.getBitVectorValue(10))
                    val = ((av << sh) & ((1 << w) - 1)) if kind == K.BITVECTOR_SHL else (av >> sh)
                    self._solver_stats['terms_folded'] += 1
                    return self.s.mkBitVector(w, val)
            if a.isBitVectorValue() and int(a.getBitVectorValue(10)) == 0:
                self._solver_stats['terms_folded'] += 1
                return a
        elif kind == K.BITVECTOR_CONCAT and len(args) >= 2:
            # Exact identity: concat of contiguous descending extracts covering all of one term x == x
            if all(a.getKind() == K.BITVECTOR_EXTRACT and a.getNumChildren() == 1 for a in args):
                src = args[0][0]
                if all(a[0] == src for a in args[1:]):
                    expected_hi = src.getSort().getBitVectorSize() - 1
                    ok_full = True
                    for a in args:
                        op = a.getOp()
                        hi, lo = int(op[0].toPythonObj()), int(op[1].toPythonObj())
                        if hi != expected_hi:
                            ok_full = False
                            break
                        expected_hi = lo - 1
                    if ok_full and expected_hi == -1:
                        self._solver_stats['terms_folded'] += 1
                        return src
        elif kind == K.BITVECTOR_AND and len(args) == 2:
            a, b = args
            if a.isBitVectorValue() and not b.isBitVectorValue():
                a, b = b, a
            if b.isBitVectorValue() and a.getKind() == K.ITE:
                # Exact bitvector algebraic identity: (ite c x y) & mask == ite(c, x & mask, y & mask)
                # Collapses bitflag lookup tables (e.g. ctype/lexer tables) in O(1) without changing semantics!
                def _push_and(node, mask, depth=0):
                    if depth > 256:
                        return None
                    if node.isBitVectorValue():
                        return self.s.simplify(self.s.mkTerm(K.BITVECTOR_AND, node, mask))
                    if node.getKind() == K.ITE:
                        l = _push_and(node[1], mask, depth + 1)
                        if l is None:
                            return None
                        r = _push_and(node[2], mask, depth + 1)
                        if r is None:
                            return None
                        if l == r:
                            return l
                        return self.t(K.ITE, node[0], l, r)
                    return None
                pushed = _push_and(a, b)
                if pushed is not None:
                    self._solver_stats['terms_folded'] += 1
                    return pushed
        if kind in (K.BITVECTOR_XOR, K.BITVECTOR_ADD, K.BITVECTOR_AND, K.BITVECTOR_OR) and len(args) == 2:
            # Exact associative-commutative canonicalization for fixed-width QF_BV arithmetic:
            # bvadd (abelian group mod 2^w), bvxor (abelian group exp 2), bvand/bvor (commutative idempotent monoids).
            w = args[0].getSort().getBitVectorSize()
            mask_all = (1 << w) - 1
            leaves = []
            stack = [args[1], args[0]]
            aborted = False
            while stack:
                cur = stack.pop()
                if cur.getKind() == kind and cur.getNumChildren() == 2 and len(leaves) + len(stack) < 64:
                    stack.append(cur[1])
                    stack.append(cur[0])
                else:
                    leaves.append(cur)
                    if len(leaves) > 64:
                        aborted = True
                        break
            if not aborted:
                const_acc = mask_all if kind == K.BITVECTOR_AND else 0
                has_const = False
                non_const = []
                for lf in leaves:
                    if lf.isBitVectorValue():
                        v = int(lf.getBitVectorValue(10))
                        has_const = True
                        if kind == K.BITVECTOR_XOR:
                            const_acc ^= v
                        elif kind == K.BITVECTOR_ADD:
                            const_acc = (const_acc + v) & mask_all
                        elif kind == K.BITVECTOR_AND:
                            const_acc &= v
                        else:
                            const_acc |= v
                    else:
                        non_const.append(lf)
                if kind == K.BITVECTOR_AND and has_const and const_acc == 0:
                    self._solver_stats['terms_folded'] += 1
                    return self.s.mkBitVector(w, 0)
                if kind == K.BITVECTOR_OR and has_const and const_acc == mask_all:
                    self._solver_stats['terms_folded'] += 1
                    return self.s.mkBitVector(w, mask_all)
                if kind == K.BITVECTOR_XOR:
                    counts = {}
                    for x in non_const:
                        counts[x] = counts.get(x, 0) + 1
                    non_const = [x for x, c in counts.items() if (c & 1) == 1]
                elif kind in (K.BITVECTOR_AND, K.BITVECTOR_OR):
                    non_const = list(dict.fromkeys(non_const))
                non_const.sort(key=lambda x: x.getId())
                identity_c = mask_all if kind == K.BITVECTOR_AND else 0
                if has_const and const_acc != identity_c:
                    non_const.append(self.s.mkBitVector(w, const_acc))
                if not non_const:
                    self._solver_stats['terms_folded'] += 1
                    return self.s.mkBitVector(w, identity_c)
                if len(non_const) == 1:
                    self._solver_stats['terms_folded'] += 1
                    return non_const[0]
                if kind == K.BITVECTOR_OR and not (has_const and const_acc != 0):
                    # Exact bitvector identity: OR of pairwise-disjoint left-shifted zero-extended
                    # slices (e.g. byte-assembled little-endian/big-endian loads) == BITVECTOR_CONCAT.
                    slices = []
                    can_concat = True
                    for lf in non_const:
                        sh = 0
                        inner = lf
                        if inner.getKind() == K.BITVECTOR_SHL and inner.getNumChildren() == 2 and inner[1].isBitVectorValue():
                            sh = int(inner[1].getBitVectorValue(10))
                            inner = inner[0]
                        if inner.getKind() == K.BITVECTOR_ZERO_EXTEND and inner.getNumChildren() == 1:
                            src = inner[0]
                            sw = src.getSort().getBitVectorSize()
                            if sh >= w:
                                continue
                            hi = min(w - 1, sh + sw - 1)
                            if hi - sh + 1 < sw:
                                src = self.extract(hi - sh, 0, src)
                            slices.append((sh, hi, src))
                        elif inner.getKind() == K.BITVECTOR_CONCAT:
                            # Decompose non-zero children of a shifted/unshifted concat into bit slices
                            pos = sh
                            for ch in reversed(list(inner)):
                                cw = ch.getSort().getBitVectorSize()
                                if pos >= w:
                                    break
                                if not (ch.isBitVectorValue() and int(ch.getBitVectorValue(10)) == 0):
                                    hi = min(w - 1, pos + cw - 1)
                                    csrc = ch if (hi - pos + 1 == cw) else self.extract(hi - pos, 0, ch)
                                    slices.append((pos, hi, csrc))
                                pos += cw
                        else:
                            can_concat = False
                            break
                    if can_concat and slices:
                        slices.sort(key=lambda it: it[0])
                        disjoint = all(slices[i][1] < slices[i + 1][0] for i in range(len(slices) - 1))
                        if disjoint:
                            parts = []
                            cur = 0
                            for lo, hi, src in slices:
                                if lo > cur:
                                    parts.append(self.s.mkBitVector(lo - cur, 0))
                                if src.getKind() == K.BITVECTOR_CONCAT:
                                    # src children are big-endian (MSB first); reverse to append LSB-first
                                    for ch in reversed(list(src)):
                                        parts.append(ch)
                                else:
                                    parts.append(src)
                                cur = hi + 1
                            if cur < w:
                                parts.append(self.s.mkBitVector(w - cur, 0))
                            parts.reverse()  # cvc5 concat is MSB-first
                            self._solver_stats['terms_folded'] += 1
                            return parts[0] if len(parts) == 1 else self.t(K.BITVECTOR_CONCAT, *parts)
                acc = non_const[0]
                for nxt in non_const[1:]:
                    acc = self._mk_raw(kind, acc, nxt)
                return acc
        elif kind == K.AND:
            flat = []
            seen = set()
            for a in args:
                if a == self.false:
                    self._solver_stats['terms_folded'] += 1
                    return self.false
                if a == self.true:
                    self._solver_stats['terms_folded'] += 1
                    continue
                if a not in seen:
                    seen.add(a)
                    flat.append(a)
            if not flat:
                self._solver_stats['terms_folded'] += 1
                return self.true
            if len(flat) == 1:
                self._solver_stats['terms_folded'] += 1
                return flat[0]
            args = tuple(flat)
        elif kind == K.OR:
            flat = []
            seen = set()
            for a in args:
                if a == self.true:
                    self._solver_stats['terms_folded'] += 1
                    return self.true
                if a == self.false:
                    self._solver_stats['terms_folded'] += 1
                    continue
                if a not in seen:
                    seen.add(a)
                    flat.append(a)
            if not flat:
                self._solver_stats['terms_folded'] += 1
                return self.false
            if len(flat) == 1:
                self._solver_stats['terms_folded'] += 1
                return flat[0]
            args = tuple(flat)
        elif kind == K.IMPLIES and len(args) == 2:
            a, b = args
            if a == self.false or b == self.true or a == b:
                self._solver_stats['terms_folded'] += 1
                return self.true
            if a == self.true:
                self._solver_stats['terms_folded'] += 1
                return b
            if b == self.false:
                self._solver_stats['terms_folded'] += 1
                return self.t(K.NOT, a)
        elif kind == K.ITE and len(args) == 3:
            c, a, b = args
            if c == self.true:
                self._solver_stats['terms_folded'] += 1
                return a
            if c == self.false:
                self._solver_stats['terms_folded'] += 1
                return b
            if a == b:
                self._solver_stats['terms_folded'] += 1
                return a
        elif kind == K.EQUAL and len(args) == 2:
            if args[0] == args[1]:
                self._solver_stats['terms_folded'] += 1
                return self.true
            if args[0].isBitVectorValue() and args[1].isBitVectorValue():
                self._solver_stats['terms_folded'] += 1
                return self.true if args[0] == args[1] else self.false
            if args[0].getId() > args[1].getId():
                args = (args[1], args[0])
        elif kind == K.DISTINCT and len(args) == 2:
            if args[0] == args[1]:
                self._solver_stats['terms_folded'] += 1
                return self.false
            if args[0].isBitVectorValue() and args[1].isBitVectorValue():
                self._solver_stats['terms_folded'] += 1
                return self.false if args[0] == args[1] else self.true
            if args[0].getId() > args[1].getId():
                args = (args[1], args[0])
        return self._mk_raw(kind, *args)

    def _mk_raw(self, kind, *args):
        key = (kind, args)
        cached = self._term_cache.get(key)
        if cached is not None:
            self._solver_stats['cache_hits'] += 1
            return cached
        term = self.s.mkTerm(kind, *args)
        if len(self._term_cache) < 65536:
            self._term_cache[key] = term
        self._solver_stats['terms_created'] += 1
        return term

    def extract(self, hi, lo, term):
        w = term.getSort().getBitVectorSize()
        if lo == 0 and hi == w - 1:
            self._solver_stats['terms_folded'] += 1
            return term
        if term.isBitVectorValue():
            self._solver_stats['terms_folded'] += 1
            v = int(term.getBitVectorValue(10))
            return self.s.mkBitVector(hi - lo + 1, (v >> lo) & ((1 << (hi - lo + 1)) - 1))
        k = term.getKind()
        if k == K.BITVECTOR_LSHR and term.getNumChildren() == 2 and term[1].isBitVectorValue():
            sh = int(term[1].getBitVectorValue(10))
            if 0 <= sh and hi + sh < w:
                self._solver_stats['terms_folded'] += 1
                return self.extract(hi + sh, lo + sh, term[0])
        if k == K.BITVECTOR_EXTRACT and term.getNumChildren() == 1:
            op = term.getOp()
            l2 = int(op[1].toPythonObj())
            self._solver_stats['terms_folded'] += 1
            return self.extract(hi + l2, lo + l2, term[0])
        if k in (K.BITVECTOR_ZERO_EXTEND, K.BITVECTOR_SIGN_EXTEND) and term.getNumChildren() == 1:
            inner = term[0]
            iw = inner.getSort().getBitVectorSize()
            if hi < iw:
                self._solver_stats['terms_folded'] += 1
                return self.extract(hi, lo, inner)
        if k == K.BITVECTOR_CONCAT:
            bit_hi = w - 1
            for ch in term:
                cw = ch.getSort().getBitVectorSize()
                bit_lo = bit_hi - cw + 1
                if bit_lo <= lo and hi <= bit_hi:
                    self._solver_stats['terms_folded'] += 1
                    return self.extract(hi - bit_lo, lo - bit_lo, ch)
                bit_hi = bit_lo - 1
        return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, hi, lo), term)

    def conjunction(self, xs):
        return self.true if not xs else xs[0] if len(xs) == 1 else self.t(K.AND, *xs)

    def disjunction(self, xs):
        return self.false if not xs else xs[0] if len(xs) == 1 else self.t(K.OR, *xs)

    def sort(self, ty):
        if ty == 'i1':
            return self.s.getBooleanSort()
        if re.fullmatch(r'i[0-9]+', ty):
            return self.s.mkBitVectorSort(int(ty[1:]))
        if ty == 'double':
            return self.s.mkFloatingPointSort(11, 53)
        raise Unsupported('Unsupported type ' + ty)

    def fp(self, bits):
        term = self.s.mkTerm(self.s.mkOp(K.FLOATINGPOINT_TO_FP_FROM_IEEE_BV, 11, 53), bits)
        self._fp_bits[term] = bits
        return term

    def input(self, ty, index):
        sort = self.s.mkBitVectorSort(64) if ty == 'double' else self.sort(ty)
        sym = self.s.mkConst(sort, f'arg{index}')
        self.inputs.append(sym)
        self.input_types.append(ty)
        value = self.fp(sym) if ty == 'double' else sym
        self.values.append(value)
        return value

    def const(self, ty, value, env):
        value = value.strip()
        if value.startswith('%'):
            if value not in env:
                raise Unsupported('Undefined SSA operand ' + value)
            return env[value]
        if value in ['poison', 'undef']:
            raise Unsupported(value + ' operand')
        if ty == 'i1' and value in ['true', 'false', '0', '1']:
            return self.s.mkBoolean(value in ['true', '1'])
        if re.fullmatch(r'i[0-9]+', ty) and re.fullmatch(r'-?[0-9]+', value):
            width = int(ty[1:])
            return self.s.mkBitVector(width, int(value) % (1 << width))
        if ty == 'double':
            try:
                bits = int(value, 16) if value.startswith('0x') else int.from_bytes(struct.pack('>d', float(value)), 'big')
                return self.fp(self.s.mkBitVector(64, bits))
            except ValueError:
                pass
        raise Unsupported('Unsupported operand ' + ty + ' ' + value)

    def compare_float(self, pred, a, b):
        nan = self.t(K.OR, self.t(K.FLOATINGPOINT_IS_NAN, a), self.t(K.FLOATINGPOINT_IS_NAN, b))
        if pred == 'false': return self.false
        if pred == 'true': return self.true
        if pred == 'ord': return self.t(K.NOT, nan)
        if pred == 'uno': return nan
        kinds = {'eq': K.FLOATINGPOINT_EQ, 'gt': K.FLOATINGPOINT_GT,
                 'ge': K.FLOATINGPOINT_GEQ, 'lt': K.FLOATINGPOINT_LT,
                 'le': K.FLOATINGPOINT_LEQ}
        relation = self.t(K.NOT, self.t(K.FLOATINGPOINT_EQ, a, b)) if pred[1:] == 'ne' else self.t(kinds[pred[1:]], a, b)
        if pred[0] == 'o': return self.t(K.AND, self.t(K.NOT, nan), relation)
        if pred[0] == 'u': return self.t(K.OR, nan, relation)
        raise Unsupported('fcmp predicate ' + pred)

    def instruction(self, op, env):
        """Return (SSA value, definedness). Only explicitly supported syntax passes."""
        # Strip metadata, not semantic instruction flags.
        op = re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef|prof|unpredictable|invariant\.load|nosanitize|captures)\s*!\d+', '', op).strip()
        if '!' in op: raise Unsupported('unsupported instruction metadata: '+op)
        try:
            from .integer_ir import extended
        except ImportError:
            from integer_ir import extended
        ranged=re.fullmatch(r'((?:tail )?call (?:(?:fastcc|coldcc|cc\d+) )?(?:(?:noundef|signext|zeroext) )*)range\((i\d+) (-?\d+), (-?\d+)\) (\2 @.+)',op)
        if ranged:
            prefix,ty,lo,hi,rest=ranged.groups();width=int(ty[1:])
            value,ok=self.instruction(prefix+rest,env)
            if value.getSort()!=self.sort(ty) or width<2:raise Unsupported('range result type mismatch')
            low=int(lo)%(1<<width);high=int(hi)%(1<<width)
            if low==high:
                if low!=0:raise Unsupported('invalid equal range bounds')
                guard=self.false
            else:
                ge=self.t(K.BITVECTOR_UGE,value,self.s.mkBitVector(width,low));lt=self.t(K.BITVECTOR_ULT,value,self.s.mkBitVector(width,high))
                guard=self.t(K.AND if low<high else K.OR,ge,lt)
            return value,self.t(K.AND,ok,guard)
        extra = extended(self, op, env)
        if extra is not None: return extra
        m = re.fullmatch(r'(add|sub|mul|and|or|xor|shl|lshr|ashr) (i\d+) ([^,]+), (.+)', op)
        if m:
            name, ty, av, bv = m.groups(); a = self.const(ty, av, env); b = self.const(ty, bv, env)
            if ty == 'i1':
                kinds = {'and': K.AND, 'or': K.OR, 'xor': K.XOR}
                if name not in kinds: raise Unsupported('i1 arithmetic')
                return self.t(kinds[name], a, b), self.true
            kinds = {'add': K.BITVECTOR_ADD, 'sub': K.BITVECTOR_SUB, 'mul': K.BITVECTOR_MULT,
                     'and': K.BITVECTOR_AND, 'or': K.BITVECTOR_OR, 'xor': K.BITVECTOR_XOR,
                     'shl': K.BITVECTOR_SHL, 'lshr': K.BITVECTOR_LSHR, 'ashr': K.BITVECTOR_ASHR}
            if name in ['shl', 'lshr', 'ashr']:
                # LLVM poison is deferred and cannot be modeled as immediate
                # UB without a poison dataflow model. Accept only shifts that
                # are visibly valid; reject every other form.
                if not b.isBitVectorValue() or int(b.getBitVectorValue(10)) >= int(ty[1:]):
                    raise Unsupported('potentially poisonous shift requires poison dataflow')
            return self.t(kinds[name], a, b), self.true
        m = re.fullmatch(r'fcmp (\w+) double ([^,]+), (.+)', op)
        if m:
            pred, av, bv = m.groups()
            try: return self.compare_float(pred, self.const('double', av, env), self.const('double', bv, env)), self.true
            except KeyError: raise Unsupported('fcmp predicate ' + pred)
        m = re.fullmatch(r'icmp (\w+) (i\d+) ([^,]+), (.+)', op)
        if m:
            pred, ty, av, bv = m.groups(); a = self.const(ty, av, env); b = self.const(ty, bv, env)
            kinds = {'eq': K.EQUAL, 'ne': K.DISTINCT, 'ult': K.BITVECTOR_ULT, 'ule': K.BITVECTOR_ULE,
                     'ugt': K.BITVECTOR_UGT, 'uge': K.BITVECTOR_UGE, 'slt': K.BITVECTOR_SLT,
                     'sle': K.BITVECTOR_SLE, 'sgt': K.BITVECTOR_SGT, 'sge': K.BITVECTOR_SGE}
            if pred not in kinds or (ty == 'i1' and pred not in ['eq', 'ne']): raise Unsupported('icmp ' + pred)
            return self.t(kinds[pred], a, b), self.true
        m = re.fullmatch(r'freeze (i\d+|double) (.+)', op)
        if m:
            # Sound per LLVM LangRef: freeze is identity on any non-poison/non-undef value;
            # visit() enforces ops_np == true before freeze (never guesses a frozen poison value).
            return self.const(m.group(1), m.group(2), env), self.true
        m = re.fullmatch(r'(zext|sext|trunc)((?: (?:nuw|nsw|nneg))*) (i\d+) (.+) to (i\d+)', op)
        if m:
            name, flags, ty, av, dest = m.groups(); a = self.const(ty, av, env); width = int(dest[1:]); old = int(ty[1:])
            if ty == 'i1' and name in ['zext', 'sext'] and width > 1:
                return self.t(K.ITE, a, self.s.mkBitVector(width, 1 if name == 'zext' else (1 << width)-1), self.s.mkBitVector(width, 0)), self.true
            if name == 'trunc' and old > width:
                low = self.extract(width-1, 0, a)
                res = self.t(K.EQUAL, low, self.s.mkBitVector(1, 1)) if width == 1 else low
                ok = self.true
                if 'nuw' in flags:
                    hi = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, old-1, width), a)
                    ok = self.t(K.AND, ok, self.t(K.EQUAL, hi, self.s.mkBitVector(old - width, 0)))
                if 'nsw' in flags:
                    sext_back = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND, old - width), low)
                    ok = self.t(K.AND, ok, self.t(K.EQUAL, sext_back, a))
                return res, ok
            if name in ['zext', 'sext'] and old < width:
                ok = self.true
                if name == 'zext' and 'nneg' in flags:
                    ok = self.t(K.BITVECTOR_SGE, a, self.s.mkBitVector(old, 0))
                return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND if name == 'zext' else K.BITVECTOR_SIGN_EXTEND, width-old), a), ok
            raise Unsupported('invalid cast ' + op)
        m = re.fullmatch(r'select i1 ([^,]+), (i\d+|double) ([^,]+), \2 (.+)', op)
        if m:
            cond, ty, av, bv = m.groups()
            c_term = self.const('i1', cond, env)
            def _sel_arm(tok):
                t = tok.strip()
                if t in ('undef', 'poison'):
                    if ty == 'i1': return self.false
                    if ty == 'double': return self.fp(self.s.mkBitVector(64, 0))
                    return self.s.mkBitVector(int(ty[1:]), 0)
                return self.const(ty, t, env)
            a_term = _sel_arm(av)
            b_term = _sel_arm(bv)
            if ty == 'double' and a_term in self._fp_bits and b_term in self._fp_bits:
                return self.fp(self.t(K.ITE, c_term, self._fp_bits[a_term], self._fp_bits[b_term])), self.true
            return self.t(K.ITE, c_term, a_term, b_term), self.true
        m = re.fullmatch(r'fneg double (.+)', op)
        if m:
            a = self.const('double', m.group(1), env)
            if a in self._fp_bits:
                return self.fp(self.t(K.BITVECTOR_XOR, self._fp_bits[a], self.s.mkBitVector(64, 1 << 63))), self.true
            return self.t(K.FLOATINGPOINT_NEG, a), self.true
        m = re.fullmatch(r'(fadd|fsub|fmul|fdiv) double ([^,]+), (.+)', op)
        if m:
            name, av, bv = m.groups()
            kinds = {'fadd': K.FLOATINGPOINT_ADD, 'fsub': K.FLOATINGPOINT_SUB, 'fmul': K.FLOATINGPOINT_MULT, 'fdiv': K.FLOATINGPOINT_DIV}
            return self.t(kinds[name], self.rm, self.const('double', av, env), self.const('double', bv, env)), self.true
        m = re.fullmatch(r'(sitofp|uitofp) (i(?:8|16|32|64)) (.+) to double', op)
        if m:
            name, ty, av = m.groups()
            op_kind = K.FLOATINGPOINT_TO_FP_FROM_SBV if name == 'sitofp' else K.FLOATINGPOINT_TO_FP_FROM_UBV
            return self.s.mkTerm(self.s.mkOp(op_kind, 11, 53), self.rm, self.const(ty, av, env)), self.true
        m = re.fullmatch(r'(?:tail )?call (?:noundef )?double @llvm\.fabs\.f64\(double ([^)]+)\)(?: #[0-9]+)?', op)
        if m:
            a = self.const('double', m.group(1), env)
            if a in self._fp_bits:
                return self.fp(self.t(K.BITVECTOR_AND, self._fp_bits[a], self.s.mkBitVector(64, (1 << 63) - 1))), self.true
            return self.t(K.FLOATINGPOINT_ABS, a), self.true
        m = re.fullmatch(r'bitcast double (%[-\w.$]+|0x[0-9a-fA-F]+|-?[0-9.eE+-]+) to i64', op)
        if m:
            a = self.const('double', m.group(1), env)
            if a in self._fp_bits:
                return self._fp_bits[a], self.true
            raise Unsupported('bitcast of computed non-bit-exact floating-point value requires NaN-payload policy')
        m = re.fullmatch(r'(?:tail )?call (?:noundef )?double @llvm\.(minnum|maxnum)\.f64\(double ([^,]+), double ([^)]+)\)(?: #[0-9]+)?', op)
        if m:
            name, av, bv = m.groups()
            a, b = self.const('double', av, env), self.const('double', bv, env)
            return self.t(K.FLOATINGPOINT_MIN if name == 'minnum' else K.FLOATINGPOINT_MAX, a, b), self.true
        m = re.fullmatch(r'(?:tail )?call (?:noundef )?double @llvm\.fmuladd\.f64\(double ([^,]+), double ([^,]+), double ([^)]+)\)(?: #[0-9]+)?', op)
        if m:
            a, b, c = (self.const('double', m.group(i), env) for i in (1, 2, 3))
            return self.t(K.FLOATINGPOINT_FMA, self.rm, a, b, c), self.true
        # Scalar integer min/max: LLVM LangRef, llvm.{s,u}{min,max}.
        # All producers accepted here are non-poison; poison/undef and flags
        # requiring poison propagation remain rejected by the existing grammar.
        m = re.fullmatch(r'(?:tail )?call (?:noundef )?(i(?:8|16|32|64|128)) @llvm\.(smin|smax|umin|umax)\.\1\(\1 (?:noundef )?([^,]+), \1 (?:noundef )?([^)]+)\)(?: #[0-9]+)?', op)
        if m:
            ty, name, av, bv = m.groups()
            a, b = self.const(ty, av, env), self.const(ty, bv, env)
            kinds={'smin':K.BITVECTOR_SLT,'smax':K.BITVECTOR_SGT,
                   'umin':K.BITVECTOR_ULT,'umax':K.BITVECTOR_UGT}
            return self.t(K.ITE,self.t(kinds[name],a,b),a,b),self.true
        m = re.fullmatch(r'(?:tail )?call (?:noundef )?(i\d+) @llvm\.(bswap|fshl|fshr)\.i\d+\((.*)\)(?: #[0-9]+)?', op)
        if m:
            ty, name, args = m.groups(); width = int(ty[1:]); vals = []
            for arg in split_args(args):
                am = re.fullmatch(r'(i\d+) (?:noundef )?(.+)', arg)
                if not am or am.group(1) != ty: raise Unsupported('intrinsic argument ' + arg)
                vals.append(self.const(ty, am.group(2), env))
            if name == 'bswap' and len(vals) == 1 and width % 16 == 0:
                chunks = [self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, i+7, i), vals[0]) for i in range(0, width, 8)]
                return self.t(K.BITVECTOR_CONCAT, *chunks), self.true
            if name in ['fshl', 'fshr'] and len(vals) == 3:
                if vals[0] == vals[1] and vals[2].isBitVectorValue():
                    amount = int(vals[2].getBitVectorValue(10)) % width
                    return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ROTATE_LEFT if name == 'fshl' else K.BITVECTOR_ROTATE_RIGHT, amount), vals[0]), self.true
                # General funnel shift per LLVM LangRef: concat(a, b) shifted by (c % width)
                cat = self.t(K.BITVECTOR_CONCAT, vals[0], vals[1])
                sh = self.t(K.BITVECTOR_UREM, vals[2], self.s.mkBitVector(width, width))
                sh2 = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, width), sh)
                if name == 'fshl':
                    shifted = self.t(K.BITVECTOR_SHL, cat, sh2)
                    return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, 2 * width - 1, width), shifted), self.true
                else:
                    shifted = self.t(K.BITVECTOR_LSHR, cat, sh2)
                    return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, width - 1, 0), shifted), self.true
            raise Unsupported('unsupported intrinsic form ' + op)
        raise Unsupported('unsupported instruction: ' + op)

    def statement(self,line,env):
        return None

    def body_lines(self,body):
        return body.splitlines()

    def terminator(self,line,env):
        """Optional exact successor list: [(block label, Boolean edge guard)]."""
        return None

    def parse_parameter(self,arg):
        am = re.fullmatch(r'(i\d+|double)\s+(?:(?:noundef|signext|zeroext|returned|inreg|range\([^)]*\))\s+)*(%[-\w.$]+)', arg)
        if not am:raise Unsupported('argument ' + arg)
        return am.groups()

    def initial_state(self, env):
        return env

    def copy_state(self, state):
        copied = dict(state)
        if '__np__' in state:
            copied['__np__'] = dict(state['__np__'])
        return copied

    def _force_np(self, np_term, context='use of uninitialized/poison value'):
        return np_term

    def _operand_np(self, text, state):
        np_map = state.get('__np__')
        if not np_map:
            return self.true
        guards = []
        for tok in re.findall(r'%[-\w.$]+', text):
            g = np_map.get(tok)
            if g is not None and g != self.true:
                guards.append(g)
        return self.conjunction(guards) if guards else self.true

    def _is_deferrable_poison_op(self, op):
        clean = re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef|prof|unpredictable|invariant\.load|nosanitize|captures)\s*!\d+', '', op).strip()
        if re.fullmatch(r'(?:add|sub|mul|shl|lshr|ashr|or) (?:(?:nuw|nsw|exact|disjoint) )+i\d+ [^,]+, .+', clean):
            return True
        if re.fullmatch(r'(?:shl|lshr|ashr) i\d+ [^,]+, .+', clean):
            return True
        if re.fullmatch(r'trunc (?:(?:nuw|nsw) )+i\d+ .+ to i\d+', clean):
            return True
        if re.fullmatch(r'zext nneg i\d+ .+ to i\d+', clean):
            return True
        if re.fullmatch(r'icmp samesign (?:eq|ne|ugt|uge|ult|ule|sgt|sge|slt|sle) i\d+ [^,]+, .+', clean):
            return True
        if re.fullmatch(r'(?:tail )?call (?:noundef )?i(?:8|16|32|64|128) @llvm\.(?:ctlz|cttz|abs)\.i(?:8|16|32|64|128)\([^)]*, i1 true\)(?: #\d+)?', clean):
            return True
        return False

    def _is_pure_poison_propagator(self, op):
        clean = re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef|prof|unpredictable|invariant\.load|nosanitize|captures)\s*!\d+', '', op).strip()
        if re.fullmatch(r'freeze (?:i\d+|double|ptr) .+', clean):
            return True
        if re.fullmatch(r'(?:add|sub|mul|and|or|xor) i\d+ [^,]+, .+', clean):
            return True
        if re.fullmatch(r'(?:icmp|fcmp) \w+ (?:i\d+|double) [^,]+, .+', clean):
            return True
        if re.fullmatch(r'(?:zext|sext|trunc) i\d+ .+ to i\d+', clean):
            return True
        if re.fullmatch(r'(?:fneg|fadd|fsub|fmul|fdiv|sitofp|uitofp|bitcast) .+', clean):
            return True
        if re.fullmatch(r'(?:tail )?call (?:noundef )?(?:i\d+|double) @llvm\.(?:fabs|minnum|maxnum|fmuladd|smin|smax|umin|umax|bswap|fshl|fshr|ctpop|scmp|ucmp|uadd\.sat|usub\.sat|sadd\.sat|ssub\.sat|expect)\..+', clean):
            return True
        return False

    def return_obligation(self, state):
        return self.true

    def returned(self, value, state):
        return value

    def execute(self, ir, name, initialize=False):
        # This parser intentionally accepts only the restricted grammar above.
        match = re.search(r'^define [^\n]*@' + re.escape(name) + r'\(([^\n]*)\)[^\n]*\{\n(.*?)^\}', ir, re.M | re.S)
        if not match: raise Unsupported('function not found: ' + name)
        env = {}; numeric = []; types = []
        for i, arg in enumerate(split_args(match.group(1)) if match.group(1).strip() else []):
            # signext/zeroext specify the scalar ABI, not input-domain limits.
            # returned promises result identity; execution still computes the
            # body and never uses that promise to restrict symbolic inputs.
            # Other attributes, including range/nonnull, remain unsupported.
            ty, symbol = self.parse_parameter(arg); types.append(ty)
            if symbol[1:].isdigit(): numeric.append(int(symbol[1:]))
            env[symbol] = self.input(ty, i) if initialize else self.values[i]
        if types != self.input_types: raise Unsupported('input signature mismatch')
        env = self.initial_state(env)
        env.setdefault('__np__', {})
        self._side_smt_prune_queries = 0
        pre_prune = self.precondition('all')
        pushed_pre = False
        if pre_prune != self.true:
            self.s.push()
            self.s.assertFormula(pre_prune)
            pushed_pre = True
        entry = str(max(numeric, default=-1) + 1); blocks = {}; current = entry
        for raw in self.body_lines(match.group(2)):
            line = raw.split(';')[0].strip()
            if not line: continue
            if line.endswith(':'):
                current = line[:-1]
                if not blocks: entry = current
                blocks.setdefault(current, [])
            else: blocks.setdefault(current, []).append(line)
        returns = []; steps = [0]

        def visit(label, predecessor, state, path, defined, history, branched=False):
            if path == self.false or self.s.simplify(path) == self.false:
                self._solver_stats['branches_pruned'] += 1
                return
            if branched and self._is_path_smt_unsat(path):
                self._solver_stats['branches_pruned'] += 1
                self._solver_stats['smt_branches_pruned'] += 1
                return
            steps[0] += 1
            if steps[0] > 30000: raise Unsupported('path budget exceeded')
            if history.count(label) > self.loop_bound:
                if not self.loop_bound: raise Unsupported('cyclic CFG requires an invariant')
                self.cutoffs.append(path)
                if hasattr(self, '_record_safety'):
                    self._record_safety('loop_bound_cutoff', f'block %{label} exceeded loop bound {self.loop_bound}', self.t(K.NOT, path))
                return
            if label not in blocks: raise Unsupported('missing block ' + label)
            state = self.copy_state(state); history = history + (label,); old_state = self.copy_state(state)
            instructions = blocks[label]
            # Any block terminating in LLVM `unreachable` (or a diverging `invoke` whose
            # normal and unwind targets both terminate in `unreachable`, e.g., Rust panic!)
            # cannot return safely; omitting it from `returns` forces safety to prove
            # `path` infeasible for every declared input.
            if instructions and instructions[-1] == 'unreachable':
                if hasattr(self, '_record_safety'):
                    self._record_safety('unreachable_reached', f'unreachable block %{label} reachable', self.t(K.NOT, path))
                return
            if instructions:
                inv_m = re.search(r'\binvoke\b.+\bto label %([-\w.$]+)\s+unwind label %([-\w.$]+)$', instructions[-1])
                if inv_m:
                    def_both_unreach = True
                    for tgt in (inv_m.group(1), inv_m.group(2)):
                        cur_b = tgt
                        reached_u = False
                        for _ in range(3):
                            b_insts = blocks.get(cur_b)
                            if not b_insts:
                                break
                            if b_insts[-1] == 'unreachable':
                                reached_u = True
                                break
                            bm_u = re.fullmatch(r'br label %([-\w.$]+)', b_insts[-1])
                            if not bm_u:
                                break
                            cur_b = bm_u.group(1)
                        if not reached_u:
                            def_both_unreach = False
                            break
                    if def_both_unreach:
                        if hasattr(self, '_record_safety'):
                            self._record_safety('unreachable_reached', f'diverging panic/invoke block %{label} reachable', self.t(K.NOT, path))
                        return
            # Phi nodes read predecessor values simultaneously.
            prev_path = self._current_path
            self._current_path = path
            try:
                for pos, line in enumerate(instructions):
                    if line.startswith('ret '):
                        # Float outputs need a separately declared NaN payload /
                        # signed-zero observation policy. This backend returns
                        # integers/booleans only, although inputs may be IEEE f64.
                        m = re.fullmatch(r'ret (i\d+) (.+)', line)
                        if not m or pos != len(instructions)-1: raise Unsupported('return syntax')
                        ret_np = self._force_np(self._operand_np(m.group(2), state), 'return of uninitialized/poison value')
                        returns.append((path, self.t(K.AND,defined,ret_np,self.return_obligation(state)), self.returned(self.const(m.group(1), m.group(2), state), state)))
                        return
                    m = re.fullmatch(r'br label %([-\w.$]+)(?:, !.*)?', line)
                    if m:
                        if pos != len(instructions)-1: raise Unsupported('branch not terminator')
                        visit(m.group(1), label, state, path, defined, history); return
                    m = re.fullmatch(r'br i1 ([^,]+), label %([-\w.$]+), label %([-\w.$]+)(?:, !.*)?', line)
                    if m:
                        if pos != len(instructions)-1: raise Unsupported('branch not terminator')
                        cond_np = self._force_np(self._operand_np(m.group(1), state), 'branch on uninitialized/poison value')
                        br_def = self.t(K.AND, defined, cond_np)
                        condition = self.const('i1', m.group(1), state)
                        visit(m.group(2), label, state, self.t(K.AND, path, condition), br_def, history, branched=True)
                        visit(m.group(3), label, state, self.t(K.AND, path, self.t(K.NOT, condition)), br_def, history, branched=True)
                        return
                    self._last_invoke_ok = self.true
                    successors=self.terminator(line,state)
                    if successors is not None:
                        if pos != len(instructions)-1:raise Unsupported('branch not terminator')
                        term_np = self._force_np(self._operand_np(line, state), 'terminator on uninitialized/poison value')
                        next_def = self.t(K.AND, defined, term_np, self._last_invoke_ok)
                        for destination,condition in successors:
                            visit(destination,label,state,self.t(K.AND,path,condition),next_def,history,branched=(condition != self.true))
                        return
                    self._statement_handled_np = False
                    obligation=self.statement(line,state)
                    if obligation is not None:
                        stmt_np = self.true if self._statement_handled_np else self._force_np(self._operand_np(line, state), 'statement using uninitialized/poison value')
                        defined=self.t(K.AND,defined,stmt_np,obligation);continue
                    m = re.fullmatch(r'(%[-\w.$]+) = (.+)', line)
                    if not m: raise Unsupported('instruction syntax: ' + line)
                    symbol, op = m.groups()
                    pm = re.fullmatch(r'phi (i\d+|double|ptr) (.+)', op)
                    if pm:
                        incoming = re.findall(r'\[\s*([^,]+),\s*%([-\w.$]+)\s*\]', pm.group(2))
                        residue = re.sub(r'\[\s*([^,]+),\s*%([-\w.$]+)\s*\]', '', pm.group(2)).replace(',', '').strip()
                        selected = [v for v, pred in incoming if pred == predecessor]
                        if not selected or len({v.strip() for v in selected}) != 1 or residue: raise Unsupported('phi incoming mismatch')
                        # LLVM repeats identical phi values for repeated switch edges.
                        # Conflicting values for one predecessor are never accepted.
                        for pred in {p for _,p in incoming}:
                            if len({v.strip() for v,p in incoming if p==pred})!=1:raise Unsupported('conflicting phi predecessor values')
                        sel_tok = selected[0].strip()
                        if sel_tok in ('undef', 'poison'):
                            # Sound deferred undef/poison tracking (e.g. inactive Rust Option/enum niche fields):
                            # mark non-poison predicate = false so any branch, dereference, or observable return fails closed,
                            # while dead niche fields stored to local stack slots and never read remain sound.
                            phi_ty = pm.group(1)
                            if phi_ty == 'ptr':
                                if hasattr(self, '_undef_pointer'):
                                    state[symbol] = self._undef_pointer(sel_tok)
                                else:
                                    raise Unsupported(sel_tok + ' ptr operand')
                            elif phi_ty == 'i1':
                                state[symbol] = self.false
                            elif phi_ty == 'double':
                                state[symbol] = self.fp(self.s.mkBitVector(64, 0))
                            else:
                                state[symbol] = self.s.mkBitVector(int(phi_ty[1:]), 0)
                            state.setdefault('__np__', {})[symbol] = self.false
                        else:
                            state[symbol] = self.const(pm.group(1), sel_tok, old_state)
                            sel_np = old_state.get('__np__', {}).get(sel_tok, self.true)
                            if sel_np != self.true:
                                state.setdefault('__np__', {})[symbol] = sel_np
                            else:
                                state.get('__np__', {}).pop(symbol, None)
                        if '__ptr_int_syms__' in state:
                            if sel_tok in old_state.get('__ptr_int_syms__', {}):
                                state['__ptr_int_syms__'][symbol] = old_state['__ptr_int_syms__'][sel_tok]
                            else:
                                state['__ptr_int_syms__'].pop(symbol, None)
                    else:
                        self._last_ptr_provenance = None
                        self._last_load_np = None
                        value, ok = self.instruction(op, state); state[symbol] = value
                        if '__ptr_int_syms__' in state:
                            if self._last_ptr_provenance is not None:
                                state['__ptr_int_syms__'][symbol] = self._last_ptr_provenance
                            else:
                                state['__ptr_int_syms__'].pop(symbol, None)
                        clean_op = re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef|prof|unpredictable|invariant\.load|nosanitize|captures)\s*!\d+', '', op).strip()
                        sel_m = re.fullmatch(r'select i1 ([^,]+), (i\d+|double|ptr) ([^,]+), \2 (.+)', clean_op)
                        if sel_m:
                            c_tok, _, a_tok, b_tok = sel_m.groups()
                            np_map = state.get('__np__', {})
                            c_np = self.false if c_tok.strip() in ('undef', 'poison') else np_map.get(c_tok.strip(), self.true)
                            a_np = self.false if a_tok.strip() in ('undef', 'poison') else np_map.get(a_tok.strip(), self.true)
                            b_np = self.false if b_tok.strip() in ('undef', 'poison') else np_map.get(b_tok.strip(), self.true)
                            if c_np == self.true and a_np == self.true and b_np == self.true:
                                np_map.pop(symbol, None)
                            else:
                                c_term = self.const('i1', c_tok, state)
                                res_np = self.t(K.AND, c_np, self.t(K.ITE, c_term, a_np, b_np))
                                if res_np == self.true:
                                    np_map.pop(symbol, None)
                                else:
                                    state.setdefault('__np__', {})[symbol] = res_np
                            defined = self.t(K.AND, defined, ok)
                        elif self._last_load_np is not None:
                            ops_np = self._force_np(self._operand_np(op, state), 'load address from uninitialized/poison value')
                            if self._last_load_np == self.true:
                                state.get('__np__', {}).pop(symbol, None)
                            else:
                                state.setdefault('__np__', {})[symbol] = self._last_load_np
                            defined = self.t(K.AND, defined, ops_np, ok)
                        elif self._is_deferrable_poison_op(op):
                            ops_np = self._operand_np(op, state)
                            res_np = self.t(K.AND, ops_np, ok)
                            if res_np == self.true:
                                state.get('__np__', {}).pop(symbol, None)
                            else:
                                state.setdefault('__np__', {})[symbol] = res_np
                        elif self._is_pure_poison_propagator(op):
                            ops_np = self._operand_np(op, state)
                            if ops_np == self.true:
                                state.get('__np__', {}).pop(symbol, None)
                            else:
                                state.setdefault('__np__', {})[symbol] = ops_np
                            defined = self.t(K.AND, defined, ok)
                        else:
                            ops_np = self._force_np(self._operand_np(op, state), 'observation of uninitialized/poison value')
                            state.get('__np__', {}).pop(symbol, None)
                            defined = self.t(K.AND, defined, ops_np, ok)
                raise Unsupported('missing terminator')
            finally:
                self._current_path = prev_path

        try:
            visit(entry, None, env, self.true, self.true, ())
        finally:
            # Break the recursive closure cycle before native solver terms are
            # destroyed. Letting cyclic GC choose their destruction order can
            # crash the cvc5 Python extension.
            visit = None
            if pushed_pre:
                try:
                    self.s.pop()
                except Exception:
                    pass
        if not returns:
            if self.cutoffs:
                raise Unsupported('loop_bound_cutoff: no terminating path within loop bound')
            raise Unsupported('no returns')
        # Exact value-grouped path merging: completed paths are pairwise disjoint and exhaustive
        # on all safe inputs (verified by memory-safety.smt2). Grouping identical AST values and
        # placing the most-frequent value as the default else-branch collapses redundant ITE chains.
        def _merge_values(items):
            groups = {}
            for path, val in items:
                groups.setdefault(val, []).append(path)
            if len(groups) == 1:
                return next(iter(groups))
            ordered = sorted(groups.items(), key=lambda kv: len(kv[1]))
            out_v = ordered[-1][0]
            for val, paths in reversed(ordered[:-1]):
                out_v = self.t(K.ITE, self.disjunction(paths), val, out_v)
            return out_v

        # Component-wise path merge for BITVECTOR_CONCAT outputs (mathematically equivalent by
        # distributivity of concat over ite): unmodified bytes collapse via _merge_values.
        if len(returns) > 1 and all(v.getKind() == K.BITVECTOR_CONCAT for _, _, v in returns):
            arities = {v.getNumChildren() for _, _, v in returns}
            if len(arities) == 1:
                n_parts = next(iter(arities))
                part_sorts = [returns[0][2][j].getSort() for j in range(n_parts)]
                if all(all(v[j].getSort() == part_sorts[j] for _, _, v in returns) for j in range(n_parts)):
                    merged_parts = [_merge_values([(path, value[j]) for path, _, value in returns]) for j in range(n_parts)]
                    output = self.t(K.BITVECTOR_CONCAT, *merged_parts)
                else:
                    output = _merge_values([(path, value) for path, _, value in returns])
            else:
                output = _merge_values([(path, value) for path, _, value in returns])
        else:
            output = _merge_values([(path, value) for path, _, value in returns])
        defined = self.disjunction([self.t(K.AND, path, ok) for path, ok, _ in returns])
        return output, defined, {'paths': len(returns), 'blocks': len(blocks), 'body_sha256': hashlib.sha256(match.group(0).encode()).hexdigest()}

    def precondition(self, mode):
        if isinstance(mode,dict):
            if set(mode)!={'ranges','types'}:raise Unsupported('invalid range domain')
            checks=[]
            for clause in mode['ranges']:
                i=clause['arg_index'];ty=mode['types'][i];width=int(ty[1:]);signed=ty.startswith('i')
                value=self.values[i]
                if self.input_types[i]!='i'+str(width):raise Unsupported('range domain width mismatch')
                lo=self.s.mkBitVector(width,clause['min'] % (1<<width));hi=self.s.mkBitVector(width,clause['max'] % (1<<width))
                checks.extend([self.t(K.BITVECTOR_SGE if signed else K.BITVECTOR_UGE,value,lo),self.t(K.BITVECTOR_SLE if signed else K.BITVECTOR_ULE,value,hi)])
            return self.conjunction(checks)
        if mode == 'all': return self.true
        if mode != 'finite-valid-boxes' or self.input_types != ['double']*12: raise Unsupported('invalid precondition')
        xs = [self.t(K.NOT, self.t(K.FLOATINGPOINT_IS_NAN, x)) for x in self.values]
        xs += [self.t(K.NOT, self.t(K.FLOATINGPOINT_IS_INF, x)) for x in self.values]
        xs += [self.t(K.FLOATINGPOINT_LEQ, self.values[i], self.values[i+1]) for i in range(0, 12, 2)]
        return self.conjunction(xs)

    def dump_query(self, query, path):
        lines = ['; Generated from compiled LLVM IR. Scope and provenance in results.json.', '(set-logic ALL)', '(set-option :produce-models true)']
        lines += [f'(declare-fun {x} () {x.getSort()})' for x in self.inputs]
        for tbl, _ in getattr(self, '_const_table_decls', []):
            lines.append(f'(declare-fun {tbl} () {tbl.getSort()})')
        for ax in getattr(self, '_const_table_axioms', []):
            lines.append(f'(assert {ax})')
        lines += [f'(assert {query})', '(check-sat)']
        path.write_text('\n'.join(lines) + '\n')


def verify(c_ir, r_ir, name, domain='all', timeout=30000, out=None):
    result = {'function': name, 'domain': domain, 'status': 'UNKNOWN', 'solver': 'cvc5 ' + cvc5.__version__}
    start = time.monotonic(); e = Engine(timeout)
    try:
        c, dc, cm = e.execute(c_ir, name, initialize=True)
        r, dr, rm = e.execute(r_ir, name)
        pre = e.precondition(domain)
        # Share `pre` at the base of the incremental cvc5 solver stack across
        # safety, feasibility, and equivalence queries while dumping full
        # standalone queries for independent SMT2 replay.
        safety = e.t(K.AND, pre, e.t(K.NOT, e.t(K.AND, dc, dr)))
        if out: e.dump_query(safety, out.parent/'definedness.smt2')
        e.s.push()
        e.s.assertFormula(pre)
        e._solver_stats['incremental_pre_reused'] = True
        try:
            e.s.push(); e.s.assertFormula(e.t(K.NOT, e.t(K.AND, dc, dr))); safe = e.s.checkSat(); e.s.pop()
            result['definedness_query'] = str(safe)
            result['solver_stats'] = dict(e._solver_stats)
            if not safe.isUnsat():
                result['reason'] = 'arithmetic/termination safety not established for every declared input'
                return result
            # Require a nonempty C-defined domain before querying equivalence.
            e.s.push(); e.s.assertFormula(dc); feasible = e.s.checkSat(); e.s.pop()
            result.update(c=cm, rust=rm, feasibility=str(feasible), input_types=e.input_types)
            if not feasible.isSat():
                result['reason'] = 'domain feasibility not established'
                return result
            query = e.conjunction([pre, dc, e.t(K.OR, e.t(K.NOT, dr), e.t(K.DISTINCT, c, r))])
            if out: e.dump_query(query, out)
            e.s.push(); e.s.assertFormula(e.conjunction([dc, e.t(K.OR, e.t(K.NOT, dr), e.t(K.DISTINCT, c, r))]))
            answer = e.s.checkSat(); result['solver_result'] = str(answer)
            if answer.isUnsat():
                result['status'] = 'PROVED_SCOPED'
            elif answer.isSat():
                result['status'] = 'COUNTEREXAMPLE_MODEL'
                result['input_bits'] = [int(e.s.getValue(x).getBitVectorValue(10)) if x.getSort().isBitVector() else e.s.getValue(x).getBooleanValue() for x in e.inputs]
                result['c_result'] = str(e.s.getValue(c)); result['rust_result'] = str(e.s.getValue(r))
                result['rust_defined'] = e.s.getValue(dr).getBooleanValue()
            else:
                result['reason'] = str(answer)
            e.s.pop()
        finally:
            e.s.pop()
            result['solver_stats'] = dict(e._solver_stats)
    except Unsupported as exc:
        result['reason'] = str(exc)
    finally:
        result['seconds'] = round(time.monotonic()-start, 3)
    return result


def main():
    p = argparse.ArgumentParser(); p.add_argument('--ir', type=Path, required=True); p.add_argument('--out', type=Path, required=True); p.add_argument('--timeout-ms', type=int, default=30000); a = p.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    jobs = [('xxhash', name, 'all') for name in ['swap32', 'swap64', 'round32', 'round64', 'merge64', 'avalanche32', 'avalanche64']]
    jobs += [('kd3', 'contains', 'all'), ('kd3', 'intersects', 'finite-valid-boxes'), ('kd3', 'enclosed', 'finite-valid-boxes')]
    jobs += [('kd3', 'intersects', 'all')]
    results = []
    for project, name, domain in jobs:
        cpath = a.ir/f'{project}-c.ll'; rpath = a.ir/f'{project}-rust.ll'
        record = verify(cpath.read_text(), rpath.read_text(), 'proof_'+name, domain, a.timeout_ms, a.out/f'{project}-{name}-{domain}.smt2')
        record.update(project=project, ir_sha256={p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in [cpath, rpath]})
        results.append(record); print(project, name, domain, record['status'], record.get('reason', ''), flush=True)
        (a.out/'results.json').write_text(json.dumps(results, indent=2))


if __name__ == '__main__': main()
