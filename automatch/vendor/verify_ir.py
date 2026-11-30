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
        self._smt_prune_limit = 24
        self._smt_prune_tlimit_ms = 25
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
        """Sound bounded SMT check: returns True ONLY if cvc5 proves `path` UNSAT."""
        if not self._smt_pruning_enabled or path == self.true:
            return False
        if path in self._prune_cache:
            return self._prune_cache[path]
        if self._solver_stats['smt_prune_queries'] >= self._smt_prune_limit:
            return False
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
        elif kind == K.DISTINCT and len(args) == 2:
            if args[0] == args[1]:
                self._solver_stats['terms_folded'] += 1
                return self.false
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
        op = re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef)\s*!\d+', '', op).strip()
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
        m = re.fullmatch(r'(zext|sext|trunc) (i\d+) (.+) to (i\d+)', op)
        if m:
            name, ty, av, dest = m.groups(); a = self.const(ty, av, env); width = int(dest[1:]); old = int(ty[1:])
            if ty == 'i1' and name in ['zext', 'sext'] and width > 1:
                return self.t(K.ITE, a, self.s.mkBitVector(width, 1 if name == 'zext' else (1 << width)-1), self.s.mkBitVector(width, 0)), self.true
            if name == 'trunc' and old > width:
                low = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, width-1, 0), a)
                return (self.t(K.EQUAL, low, self.s.mkBitVector(1, 1)) if width == 1 else low), self.true
            if name in ['zext', 'sext'] and old < width:
                return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND if name == 'zext' else K.BITVECTOR_SIGN_EXTEND, width-old), a), self.true
            raise Unsupported('invalid cast ' + op)
        m = re.fullmatch(r'select i1 ([^,]+), (i\d+|double) ([^,]+), \2 (.+)', op)
        if m:
            cond, ty, av, bv = m.groups()
            c_term = self.const('i1', cond, env)
            a_term = self.const(ty, av, env)
            b_term = self.const(ty, bv, env)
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
        m = re.fullmatch(r'(?:tail )?call (?:noundef )?(i(?:8|16|32|64)) @llvm\.(smin|smax|umin|umax)\.\1\(\1 ([^,]+), \1 ([^)]+)\)(?: #[0-9]+)?', op)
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
                am = re.fullmatch(r'(i\d+) (.+)', arg)
                if not am or am.group(1) != ty: raise Unsupported('intrinsic argument ' + arg)
                vals.append(self.const(ty, am.group(2), env))
            if name == 'bswap' and len(vals) == 1 and width % 16 == 0:
                chunks = [self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, i+7, i), vals[0]) for i in range(0, width, 8)]
                return self.t(K.BITVECTOR_CONCAT, *chunks), self.true
            if name in ['fshl', 'fshr'] and len(vals) == 3 and vals[0] == vals[1] and vals[2].isBitVectorValue():
                amount = int(vals[2].getBitVectorValue(10)) % width
                return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ROTATE_LEFT if name == 'fshl' else K.BITVECTOR_ROTATE_RIGHT, amount), vals[0]), self.true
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
        am = re.fullmatch(r'(i\d+|double)\s+(?:(?:noundef|signext|zeroext|returned)\s+)*(%[-\w.$]+)', arg)
        if not am:raise Unsupported('argument ' + arg)
        return am.groups()

    def initial_state(self, env):
        return env

    def copy_state(self, state):
        copied = dict(state)
        if '__np__' in state:
            copied['__np__'] = dict(state['__np__'])
        return copied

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
        clean = re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef)\s*!\d+', '', op).strip()
        if re.fullmatch(r'(?:add|sub|mul|shl|lshr|ashr|or) (?:(?:nuw|nsw|exact|disjoint) )+i\d+ [^,]+, .+', clean):
            return True
        if re.fullmatch(r'trunc (?:(?:nuw|nsw) )+i\d+ .+ to i\d+', clean):
            return True
        if re.fullmatch(r'zext nneg i\d+ .+ to i\d+', clean):
            return True
        if re.fullmatch(r'icmp samesign (?:eq|ne|ugt|uge|ult|ule|sgt|sge|slt|sle) i\d+ [^,]+, .+', clean):
            return True
        if re.fullmatch(r'(?:tail )?call (?:noundef )?i(?:8|16|32|64) @llvm\.(?:ctlz|cttz|abs)\.i(?:8|16|32|64)\([^)]*, i1 true\)(?: #\d+)?', clean):
            return True
        return False

    def _is_pure_poison_propagator(self, op):
        clean = re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef)\s*!\d+', '', op).strip()
        if re.fullmatch(r'(?:add|sub|mul|and|or|xor|shl|lshr|ashr) i\d+ [^,]+, .+', clean):
            return True
        if re.fullmatch(r'(?:icmp|fcmp) \w+ (?:i\d+|double) [^,]+, .+', clean):
            return True
        if re.fullmatch(r'(?:zext|sext|trunc) i\d+ .+ to i\d+', clean):
            return True
        if re.fullmatch(r'(?:fneg|fadd|fsub|fmul|fdiv|sitofp|uitofp|bitcast) .+', clean):
            return True
        if re.fullmatch(r'(?:tail )?call (?:noundef )?(?:i\d+|double) @llvm\.(?:fabs|minnum|maxnum|fmuladd|smin|smax|umin|umax|bswap|fshl|fshr|ctpop|scmp|ucmp)\..+', clean):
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

        def visit(label, predecessor, state, path, defined, history):
            if path == self.false or self.s.simplify(path) == self.false:
                self._solver_stats['branches_pruned'] += 1
                return
            if len(history) >= 3 and (steps[0] % 3 == 0) and self._is_path_smt_unsat(path):
                self._solver_stats['branches_pruned'] += 1
                self._solver_stats['smt_branches_pruned'] += 1
                return
            steps[0] += 1
            if steps[0] > 10000: raise Unsupported('path budget exceeded')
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
                        ret_np = self._operand_np(m.group(2), state)
                        returns.append((path, self.t(K.AND,defined,ret_np,self.return_obligation(state)), self.returned(self.const(m.group(1), m.group(2), state), state)))
                        return
                    m = re.fullmatch(r'br label %([-\w.$]+)', line)
                    if m:
                        if pos != len(instructions)-1: raise Unsupported('branch not terminator')
                        visit(m.group(1), label, state, path, defined, history); return
                    m = re.fullmatch(r'br i1 ([^,]+), label %([-\w.$]+), label %([-\w.$]+)(?:, !.*)?', line)
                    if m:
                        if pos != len(instructions)-1: raise Unsupported('branch not terminator')
                        cond_np = self._operand_np(m.group(1), state)
                        br_def = self.t(K.AND, defined, cond_np)
                        condition = self.const('i1', m.group(1), state)
                        visit(m.group(2), label, state, self.t(K.AND, path, condition), br_def, history)
                        visit(m.group(3), label, state, self.t(K.AND, path, self.t(K.NOT, condition)), br_def, history)
                        return
                    self._last_invoke_ok = self.true
                    successors=self.terminator(line,state)
                    if successors is not None:
                        if pos != len(instructions)-1:raise Unsupported('branch not terminator')
                        term_np = self._operand_np(line, state)
                        next_def = self.t(K.AND, defined, term_np, self._last_invoke_ok)
                        for destination,condition in successors:
                            visit(destination,label,state,self.t(K.AND,path,condition),next_def,history)
                        return
                    obligation=self.statement(line,state)
                    if obligation is not None:
                        stmt_np = self._operand_np(line, state)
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
                        value, ok = self.instruction(op, state); state[symbol] = value
                        if '__ptr_int_syms__' in state:
                            if self._last_ptr_provenance is not None:
                                state['__ptr_int_syms__'][symbol] = self._last_ptr_provenance
                            else:
                                state['__ptr_int_syms__'].pop(symbol, None)
                        clean_op = re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef|prof)\s*!\d+', '', op).strip()
                        sel_m = re.fullmatch(r'select i1 ([^,]+), (i\d+|double|ptr) ([^,]+), \2 (.+)', clean_op)
                        if sel_m:
                            c_tok, _, a_tok, b_tok = sel_m.groups()
                            np_map = state.get('__np__', {})
                            c_np = np_map.get(c_tok.strip(), self.true)
                            a_np = np_map.get(a_tok.strip(), self.true)
                            b_np = np_map.get(b_tok.strip(), self.true)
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
                            ops_np = self._operand_np(op, state)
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
        if not returns:
            if self.cutoffs:
                raise Unsupported('loop_bound_cutoff: no terminating path within loop bound')
            raise Unsupported('no returns')
        output = returns[-1][2]
        for path, _, value in reversed(returns[:-1]): output = self.t(K.ITE, path, value, output)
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
