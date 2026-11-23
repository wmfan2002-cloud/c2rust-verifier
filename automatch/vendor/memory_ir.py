"""Bounded disjoint allocation semantics with final-memory observations.

No address-to-integer conversion, pointer escape, uninitialized reads, heap
allocation, I/O, global state or unchecked calls. Each path owns a separate
memory snapshot, including bounded temporary stack allocations.
"""
import re
from dataclasses import dataclass
from cvc5 import Kind as K
try:
    from .verify_ir import Engine, Unsupported, split_args
except ImportError:
    from verify_ir import Engine, Unsupported, split_args

class Pointer:
    __slots__ = ('allocation', 'offset', 'branches')
    def __init__(self, allocation, offset, branches=None):
        self.allocation = allocation
        self.offset = offset
        if branches is not None:
            self.branches = tuple(branches)
            if len(self.branches) == 1 and self.branches[0][0] is None:
                self.allocation = self.branches[0][1]
                self.offset = self.branches[0][2]
        else:
            self.branches = ((None, allocation, offset),)
    @property
    def is_single(self):
        return len(self.branches) == 1 and isinstance(self.branches[0][1], int)
    @property
    def is_null_const(self):
        return len(self.branches) == 1 and self.branches[0][1] is None
    def __eq__(self, other):
        return isinstance(other, Pointer) and self.branches == other.branches
    def __hash__(self):
        return hash(self.branches)

@dataclass(frozen=True)
class OverflowResult:
    integer_type: str
    value: object
    overflow: object

class MemoryEngine(Engine):
    def __init__(self, allocations, timeout=30000, loop_bound=16, callee_summaries=None, subject=None, pointer_map=None, advanced_memory=True):
        super().__init__(timeout)
        self.allocations=allocations; self.initial=[]; self.flat_types=[]
        self.pointer_map=list(pointer_map) if pointer_map is not None else [{'kind': 'allocation', 'allocation': i} for i in range(len(allocations))]
        self.advanced_memory=bool(advanced_memory)
        self.loop_bound=loop_bound; self.pointer_attrs=[]
        self.lifetime_allocas=set()
        self.callee_summaries=list(callee_summaries or [])
        self.subject=dict(subject or {})
        self.active_language='c'
        self.current_ir=''
        self._call_stack=[]
        self._summary_cache={}
        self.summary_reuses=[]
    def bv(self,n,w=64):return self.s.mkBitVector(w,n % (1<<w))
    @staticmethod
    def _rust_symbol_matches(symbol, rust_name, qualified_name=''):
        clean = symbol.lstrip('\x01_')
        if clean == rust_name or symbol == rust_name:
            return True
        # Extract length-prefixed segments from Rust legacy (_ZN) or v0 (_RNv) mangled symbols
        segments = [m[1] for m in re.finditer(r'(?:^|_)(\d+)_?([A-Za-z_][A-Za-z0-9_$]*)', clean)
                    if len(m[2]) >= int(m[1])]
        parsed = []
        idx = 0
        while idx < len(clean):
            m = re.match(r'(\d+)_?', clean[idx:])
            if m and int(m.group(1)) > 0:
                length = int(m.group(1))
                start = idx + m.end()
                if start + length <= len(clean):
                    seg = clean[start:start + length]
                    if re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.$]*', seg):
                        parsed.append(seg)
                        idx = start + length
                        continue
            idx += 1
        if parsed and re.fullmatch(r'h[0-9a-fA-F]{16}', parsed[-1]):
            parsed = parsed[:-1]
        if parsed and parsed[-1] == rust_name:
            if qualified_name and '::' in qualified_name:
                qparts = [p for p in qualified_name.split('::') if re.fullmatch(r'[A-Za-z_]\w*', p)]
                if len(qparts) >= 2 and qparts[-2] not in parsed:
                    return False
            return True
        return False
    def _is_subject_symbol(self, symbol):
        clean = symbol.lstrip('\x01_')
        if clean.endswith('.cold') or '.cold.' in clean:
            return False
        if not self.subject:
            return False
        if self.active_language == 'c':
            return clean == self.subject.get('c_name') or symbol == self.subject.get('c_name')
        if '__automatch_observe_v09' in clean:
            return True
        return self._rust_symbol_matches(
            symbol,
            self.subject.get('rust_name', ''),
            self.subject.get('rust_qualified_name', ''),
        )
    def _merge_pointers(self, cond, pa, pb):
        if pa.is_single and pb.is_single and pa.allocation == pb.allocation:
            return Pointer(pa.allocation, self.t(K.ITE, cond, pa.offset, pb.offset))
        not_cond = self.t(K.NOT, cond)
        by_aid = {}
        order = []
        for g, aid, off in pa.branches:
            ng = cond if g is None else self.t(K.AND, cond, g)
            if self.s.simplify(ng) == self.false:
                continue
            if aid not in by_aid:
                order.append(aid)
                by_aid[aid] = (ng, off)
            else:
                og, ooff = by_aid[aid]
                by_aid[aid] = (self.t(K.OR, og, ng), self.t(K.ITE, og, ooff, off))
        for g, aid, off in pb.branches:
            ng = not_cond if g is None else self.t(K.AND, not_cond, g)
            if self.s.simplify(ng) == self.false:
                continue
            if aid not in by_aid:
                order.append(aid)
                by_aid[aid] = (ng, off)
            else:
                og, ooff = by_aid[aid]
                by_aid[aid] = (self.t(K.OR, og, ng), self.t(K.ITE, og, ooff, off))
        if not order:
            return Pointer(None, self.bv(0))
        if len(order) == 1:
            aid = order[0]
            return Pointer(aid, by_aid[aid][1])
        return Pointer(None, self.bv(0), branches=[(by_aid[aid][0], aid, by_aid[aid][1]) for aid in order])
    def _offset_pointer(self, p, delta_bv64):
        if p.is_single:
            return Pointer(p.allocation, self.t(K.BITVECTOR_ADD, p.offset, delta_bv64))
        return Pointer(None, self.bv(0), branches=[
            (g, aid, off if aid is None else self.t(K.BITVECTOR_ADD, off, delta_bv64))
            for g, aid, off in p.branches
        ])
    def _execute_memory_callee(self, ret_ty, symbol, call_vals, call_tys, caller_env):
        if symbol in self._call_stack or len(self._call_stack) >= 3:
            raise Unsupported(f'recursive or deep local call unsupported: @{symbol}')
        match = re.search(r'^define [^\n]*@' + re.escape(symbol) + r'\(([^\n]*)\)[^\n]*\{\n(.*?)^\}', self.current_ir, re.M | re.S)
        if not match:
            raise Unsupported(f'local definition not found for @{symbol}')
        param_specs = split_args(match.group(1)) if match.group(1).strip() else []
        if len(param_specs) != len(call_vals):
            raise Unsupported(f'call arity mismatch for @{symbol}: got {len(call_vals)}, expected {len(param_specs)}')
        base_env = self.copy_state({k: v for k, v in caller_env.items() if k.startswith('__') or k.startswith('@')})
        numeric = []
        for arg, val, cty in zip(param_specs, call_vals, call_tys):
            if arg.startswith('ptr '):
                pm = re.fullmatch(r'ptr\s+((?:(?:noundef|nocapture|readonly|writeonly|readnone|noalias|nonnull|returned|inreg|sret\([^)]*\)|byval\([^)]*\)|captures\([^)]*\)|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|initializes\(\(\d+, \d+\)\))\s+)*)(%[-\w.$]+)', arg)
                if not pm or not isinstance(val, Pointer):
                    raise Unsupported(f'unsupported pointer parameter in @{symbol}: {arg}')
                psym = pm.group(2)
                base_env[psym] = val
            else:
                pty, psym = super().parse_parameter(arg)
                base_env[psym] = self._coerce_term(val, pty, False)
            if psym[1:].isdigit():
                numeric.append(int(psym[1:]))
        body = match.group(2)
        saved_lifetimes = set(self.lifetime_allocas)
        self._call_stack.append(symbol)
        try:
            self.lifetime_allocas = {marker[2] for line in self.body_lines(body) if (marker := self.lifetime_marker(line)) is not None}
            entry = str(max(numeric, default=-1) + 1)
            blocks = {}
            current = entry
            for raw in self.body_lines(body):
                line = raw.split(';')[0].strip()
                if not line:
                    continue
                if line.endswith(':'):
                    current = line[:-1]
                    if not blocks:
                        entry = current
                    blocks.setdefault(current, [])
                else:
                    blocks.setdefault(current, []).append(line)
            returns = []
            steps = [0]
            def visit(label, predecessor, state, path, defined, history):
                if self.s.simplify(path) == self.false:
                    return
                steps[0] += 1
                if steps[0] > 10000:
                    raise Unsupported('path budget exceeded')
                if history.count(label) > self.loop_bound:
                    if not self.loop_bound:
                        raise Unsupported('cyclic CFG requires an invariant')
                    self.cutoffs.append(path)
                    return
                if label not in blocks:
                    raise Unsupported('missing block ' + label)
                state = self.copy_state(state)
                history = history + (label,)
                old_state = self.copy_state(state)
                instructions = blocks[label]
                if instructions and instructions[-1] == 'unreachable':
                    return
                for pos, line in enumerate(instructions):
                    if line.startswith('ret '):
                        if pos != len(instructions) - 1:
                            raise Unsupported('return syntax')
                        if line == 'ret void':
                            if ret_ty != 'void':
                                raise Unsupported('void return in non-void call')
                            returns.append((path, defined, None, self.copy_state(state)))
                            return
                        rm = re.fullmatch(r'ret (i\d+|double|ptr)\s+(?:(?:noundef|signext|zeroext|nonnull)\s+)*(.+)', line)
                        if not rm:
                            raise Unsupported('return syntax: ' + line)
                        rty, rexpr = rm.groups()
                        rval = self.pointer(rexpr, state) if rty == 'ptr' else self.const(rty, rexpr, state)
                        returns.append((path, defined, rval, self.copy_state(state)))
                        return
                    bm = re.fullmatch(r'br label %([-\w.$]+)', line)
                    if bm:
                        if pos != len(instructions) - 1:
                            raise Unsupported('branch not terminator')
                        visit(bm.group(1), label, state, path, defined, history)
                        return
                    bm = re.fullmatch(r'br i1 ([^,]+), label %([-\w.$]+), label %([-\w.$]+)(?:, !.*)?', line)
                    if bm:
                        if pos != len(instructions) - 1:
                            raise Unsupported('branch not terminator')
                        condition = self.const('i1', bm.group(1), state)
                        visit(bm.group(2), label, state, self.t(K.AND, path, condition), defined, history)
                        visit(bm.group(3), label, state, self.t(K.AND, path, self.t(K.NOT, condition)), defined, history)
                        return
                    successors = self.terminator(line, state)
                    if successors is not None:
                        if pos != len(instructions) - 1:
                            raise Unsupported('branch not terminator')
                        for destination, condition in successors:
                            visit(destination, label, state, self.t(K.AND, path, condition), defined, history)
                        return
                    if line == 'unreachable':
                        returns.append((path, self.false, None, self.copy_state(state)))
                        return
                    obligation = self.statement(line, state)
                    if obligation is not None:
                        defined = self.t(K.AND, defined, obligation)
                        continue
                    im = re.fullmatch(r'(%[-\w.$]+) = (.+)', line)
                    if not im:
                        raise Unsupported('instruction syntax: ' + line)
                    sym, op = im.groups()
                    pm = re.fullmatch(r'phi (i\d+|double|ptr) (.+)', op)
                    if pm:
                        incoming = re.findall(r'\[\s*([^,]+),\s*%([-\w.$]+)\s*\]', pm.group(2))
                        residue = re.sub(r'\[\s*([^,]+),\s*%([-\w.$]+)\s*\]', '', pm.group(2)).replace(',', '').strip()
                        selected = [v for v, pred in incoming if pred == predecessor]
                        if not selected or len({v.strip() for v in selected}) != 1 or residue:
                            raise Unsupported('phi incoming mismatch')
                        for pred in {p for _, p in incoming}:
                            if len({v.strip() for v, p in incoming if p == pred}) != 1:
                                raise Unsupported('conflicting phi predecessor values')
                        state[sym] = self.const(pm.group(1), selected[0], old_state)
                    else:
                        value, ok = self.instruction(op, state)
                        state[sym] = value
                        defined = self.t(K.AND, defined, ok)
                raise Unsupported('missing terminator')
            try:
                visit(entry, None, base_env, self.true, self.true, ())
            finally:
                visit = None
            if not returns:
                raise Unsupported('no returns in ' + symbol)
            valid_returns = [(p, ok, rv, st) for p, ok, rv, st in returns if rv is not None or ret_ty == 'void']
            merged_defined = self.disjunction([self.t(K.AND, p, ok) for p, ok, _, _ in returns])
            if not valid_returns:
                if ret_ty == 'void':
                    return None, merged_defined
                if ret_ty == 'ptr':
                    return Pointer(None, self.bv(0)), merged_defined
                return (self.fp(self.bv(0, 64)) if ret_ty == 'double' else self.bv(0, int(ret_ty[1:]))), merged_defined
            orig_region_count = len(caller_env['__regions__'])
            max_regions = max(len(st['__regions__']) for _, _, _, st in valid_returns)
            for aid in range(orig_region_count, max_regions):
                reg_meta = next(st['__regions__'][aid] for _, _, _, st in valid_returns if aid < len(st['__regions__']))
                caller_env['__regions__'].append(dict(reg_meta))
                sz = reg_meta['bytes']
                caller_env['__memory__'].append([self.bv(0, 8) for _ in range(sz)])
                caller_env['__initialized__'].append([self.false for _ in range(sz)])
                caller_env['__live__'].append(self.false)
            for aid in range(max_regions):
                sz = caller_env['__regions__'][aid]['bytes']
                is_callee_stack = aid >= orig_region_count and caller_env['__regions__'][aid].get('stack', False)
                for j in range(sz):
                    m_acc = valid_returns[-1][3]['__memory__'][aid][j] if aid < len(valid_returns[-1][3]['__memory__']) else self.bv(0, 8)
                    i_acc = valid_returns[-1][3]['__initialized__'][aid][j] if aid < len(valid_returns[-1][3]['__initialized__']) else self.false
                    for p, _, _, st in reversed(valid_returns[:-1]):
                        m_b = st['__memory__'][aid][j] if aid < len(st['__memory__']) else self.bv(0, 8)
                        i_b = st['__initialized__'][aid][j] if aid < len(st['__initialized__']) else self.false
                        m_acc = self.t(K.ITE, p, m_b, m_acc)
                        i_acc = self.t(K.ITE, p, i_b, i_acc)
                    caller_env['__memory__'][aid][j] = m_acc
                    caller_env['__initialized__'][aid][j] = i_acc
                if is_callee_stack:
                    caller_env['__live__'][aid] = self.false
                else:
                    l_acc = valid_returns[-1][3]['__live__'][aid] if aid < len(valid_returns[-1][3]['__live__']) else self.false
                    for p, _, _, st in reversed(valid_returns[:-1]):
                        l_b = st['__live__'][aid] if aid < len(st['__live__']) else self.false
                        l_acc = self.t(K.ITE, p, l_b, l_acc)
                    caller_env['__live__'][aid] = l_acc
            merged_slots = dict(valid_returns[-1][3].get('__ptr_slots__', {}))
            for p, _, _, st in reversed(valid_returns[:-1]):
                st_slots = st.get('__ptr_slots__', {})
                for k, v in st_slots.items():
                    if k in merged_slots and merged_slots[k] != v:
                        merged_slots[k] = self._merge_pointers(p, v, merged_slots[k])
                    else:
                        merged_slots[k] = v
            caller_env['__ptr_slots__'] = merged_slots
            if ret_ty == 'void':
                return None, merged_defined
            out_acc = valid_returns[-1][2]
            for p, _, rv, _ in reversed(valid_returns[:-1]):
                if ret_ty == 'ptr':
                    out_acc = self._merge_pointers(p, rv, out_acc)
                else:
                    out_acc = self.t(K.ITE, p, rv, out_acc)
            if ret_ty == 'ptr':
                return out_acc, merged_defined
            return self._coerce_term(out_acc, ret_ty, False), merged_defined
        finally:
            self._call_stack.pop()
            self.lifetime_allocas = saved_lifetimes
    def _match_callee_summary(self, symbol):
        clean = symbol.lstrip('\x01_')
        if clean.endswith('.cold') or '.cold.' in clean:
            return None
        for s in self.callee_summaries:
            if self.active_language == 'c':
                if clean == s.get('c_name') or symbol == s.get('c_name'):
                    return s
            else:
                if self._rust_symbol_matches(symbol, s.get('rust_name', ''), s.get('rust_qualified_name', '')):
                    return s
        return None
    def _coerce_term(self, term, target_ty, signed=False):
        if target_ty == 'double':
            if term.getSort().isFloatingPoint():
                return term
            if term.getSort().isBitVector() and term.getSort().getBitVectorSize() == 64:
                return self.fp(term)
            raise Unsupported('cannot coerce argument to double')
        if target_ty == 'i1':
            if term.getSort().isBoolean():
                return term
            if term.getSort().isBitVector():
                w = term.getSort().getBitVectorSize()
                return self.t(K.DISTINCT, term, self.bv(0, w))
            raise Unsupported('cannot coerce argument to i1')
        if re.fullmatch(r'i\d+', target_ty):
            tw = int(target_ty[1:])
            if term.getSort().isBoolean():
                return self.t(K.ITE, term, self.bv(1, tw), self.bv(0, tw))
            if term.getSort().isBitVector():
                sw = term.getSort().getBitVectorSize()
                if sw == tw:
                    return term
                if sw < tw:
                    op = self.s.mkOp(K.BITVECTOR_SIGN_EXTEND if signed else K.BITVECTOR_ZERO_EXTEND, tw - sw)
                    return self.s.mkTerm(op, term)
                return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, tw - 1, 0), term)
        raise Unsupported('unsupported summary coercion to ' + str(target_ty))
    def _compile_summary_template(self, summary):
        sid = summary['summary_id']
        if sid in self._summary_cache:
            return self._summary_cache[sid]
        entry_ir = summary.get('postconditions', {}).get('canonical_entry_ir')
        if not entry_ir:
            raise Unsupported(f'callee summary {sid} lacks a scalar transfer template')
        match = re.search(r'^define [^\n]*@automatch_entry\(([^\n]*)\)[^\n]*\{\n', entry_ir, re.M)
        if not match:
            raise Unsupported(f'invalid canonical_entry_ir in summary {sid}')
        param_types = []
        for arg in (split_args(match.group(1)) if match.group(1).strip() else []):
            ty, _ = super().parse_parameter(arg)
            param_types.append(ty)
        saved = (
            list(self.inputs),
            list(self.input_types),
            list(self.values),
            self.active_language,
            list(self.cutoffs),
            list(self.pointer_attrs),
            set(self.lifetime_allocas),
            list(self.initial),
            list(self.flat_types),
            self.current_ir,
            dict(self.subject),
            list(self._call_stack),
        )
        try:
            self.inputs = []
            self.input_types = list(param_types)
            self.values = []
            for idx, ty in enumerate(param_types):
                sym = self.s.mkConst(self.sort(ty), f'__summary_{sid}_arg{idx}')
                self.inputs.append(sym)
                self.values.append(sym)
            self.active_language = 'c'
            self.cutoffs = []
            self.pointer_attrs = []
            self.lifetime_allocas = set()
            self.initial = []
            self.flat_types = []
            self.current_ir = entry_ir
            self.subject = {
                'c_name': summary.get('c_name', ''),
                'rust_name': summary.get('rust_name', ''),
                'rust_qualified_name': summary.get('rust_qualified_name', ''),
            }
            self._call_stack = []
            tmpl_out, tmpl_def, _ = super().execute(entry_ir, 'automatch_entry', initialize=False)
            tmpl_vars = list(self.values)
            compiled = (tmpl_vars, param_types, tmpl_out, tmpl_def)
            self._summary_cache[sid] = compiled
            return compiled
        finally:
            (
                self.inputs,
                self.input_types,
                self.values,
                self.active_language,
                self.cutoffs,
                self.pointer_attrs,
                self.lifetime_allocas,
                self.initial,
                self.flat_types,
                self.current_ir,
                self.subject,
                self._call_stack,
            ) = saved
    def _invoke_callee_summary(self, ret_ty, symbol, args_str, env):
        raw_args = split_args(args_str) if args_str.strip() else []
        call_vals = []
        call_tys = []
        has_ptr_arg = False
        for arg in raw_args:
            if arg.startswith('ptr '):
                pm = re.fullmatch(r'ptr\s+(?:(?:noundef|nocapture|readonly|writeonly|readnone|noalias|nonnull|returned|inreg|sret\([^)]*\)|byval\([^)]*\)|captures\([^)]*\)|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|initializes\(\(\d+, \d+\)\))\s+)*(null|[%@][-\w.$]+)', arg)
                if not pm:
                    raise Unsupported(f'unsupported pointer call argument syntax in @{symbol}: {arg}')
                call_tys.append('ptr')
                call_vals.append(self.pointer(pm.group(1), env))
                has_ptr_arg = True
                continue
            am = re.fullmatch(r'(i\d+|double)\s+(?:(?:noundef|signext|zeroext|inreg|returned)\s+)*(.+)', arg)
            if not am:
                raise Unsupported(f'unsupported call argument syntax in @{symbol}: {arg}')
            aty, aexpr = am.groups()
            call_tys.append(aty)
            call_vals.append(self.const(aty, aexpr, env))
        if self._is_subject_symbol(symbol):
            return self._execute_memory_callee(ret_ty, symbol, call_vals, call_tys, env)
        summary = self._match_callee_summary(symbol)
        if summary is None:
            raise Unsupported(f'unverified callee dependency: @{symbol}')
        pre = summary.get('preconditions', {})
        rel_kind = summary.get('relation_kind', 'scalar')
        if has_ptr_arg or ret_ty in {'void', 'ptr'} or rel_kind not in {'scalar', 'plain_char_bits', 'finite_interface'}:
            pre_guards = []
            if pre.get('nonnull_pointers'):
                for v in call_vals:
                    if isinstance(v, Pointer):
                        for g, aid, _ in v.branches:
                            if aid is None:
                                pre_guards.append(self.false if g is None else self.t(K.NOT, g))
            out_val, out_def = self._execute_memory_callee(ret_ty, symbol, call_vals, call_tys, env)
            self.summary_reuses.append({
                'summary_id': summary['summary_id'],
                'c_name': summary.get('c_name'),
                'rust_name': summary.get('rust_name'),
                'language': self.active_language,
                'symbol': symbol,
            })
            return out_val, self.t(K.AND, self.conjunction(pre_guards), out_def)
        c_input_types = pre.get('c_input_types', [])
        if len(call_vals) != len(c_input_types):
            raise Unsupported(f'callee summary arity mismatch for @{symbol}: got {len(call_vals)}, expected {len(c_input_types)}')
        if self.active_language == 'c':
            c_ordered = list(call_vals)
        else:
            perm = pre.get('rust_argument_indices', list(range(len(call_vals))))
            if len(perm) != len(call_vals) or sorted(perm) != list(range(len(call_vals))):
                raise Unsupported(f'invalid parameter permutation in summary for @{symbol}')
            c_ordered = [None] * len(call_vals)
            for r_idx, c_idx in enumerate(perm):
                c_ordered[c_idx] = call_vals[r_idx]
        pre_guards = []
        for clause in pre.get('input_ranges', []):
            idx = clause['arg_index']
            cty = c_input_types[idx]
            w = int(cty[1:])
            signed = cty.startswith('i')
            v = self._coerce_term(c_ordered[idx], f'i{w}', signed)
            lo = self.bv(clause['min'], w)
            hi = self.bv(clause['max'], w)
            pre_guards.append(self.t(K.BITVECTOR_SGE if signed else K.BITVECTOR_UGE, v, lo))
            pre_guards.append(self.t(K.BITVECTOR_SLE if signed else K.BITVECTOR_ULE, v, hi))
        for ed in pre.get('enum_domains', []):
            idx = ed['arg_index']
            v = c_ordered[idx]
            w = v.getSort().getBitVectorSize() if v.getSort().isBitVector() else 32
            v_bv = self._coerce_term(v, f'i{w}', False)
            pre_guards.append(self.disjunction([self.t(K.EQUAL, v_bv, self.bv(val, w)) for val in ed['values']]))
        tmpl_vars, param_types, tmpl_out, tmpl_def = self._compile_summary_template(summary)
        if len(tmpl_vars) != len(c_ordered):
            raise Unsupported(f'summary template parameter count mismatch for @{symbol}')
        coerced_args = []
        for i, (val, pty) in enumerate(zip(c_ordered, param_types)):
            signed = i < len(c_input_types) and c_input_types[i].startswith('i')
            coerced_args.append(self._coerce_term(val, pty, signed))
        sub_out = tmpl_out.substitute(tmpl_vars, coerced_args) if tmpl_vars else tmpl_out
        sub_def = tmpl_def.substitute(tmpl_vars, coerced_args) if tmpl_vars else tmpl_def
        out_signed = summary.get('postconditions', {}).get('output_type', '').startswith('i')
        final_out = self._coerce_term(sub_out, ret_ty, out_signed)
        self.summary_reuses.append({
            'summary_id': summary['summary_id'],
            'c_name': summary.get('c_name'),
            'rust_name': summary.get('rust_name'),
            'language': self.active_language,
            'symbol': symbol,
        })
        return final_out, self.t(K.AND, self.conjunction(pre_guards), sub_def)
    def lifetime_marker(self,line):
        # Recognize only modeled pointer attributes. Both attributes are
        # already satisfied by a direct modeled alloca; no new alias, extent,
        # liveness or initializedness facts are imported from them.
        line=line.split(';')[0].strip()
        if not re.match(r'(?:tail )?call void @llvm\.lifetime\.',line):return None
        line=self.clean(line)
        marker=re.fullmatch(r'(?:tail )?call void @llvm\.lifetime\.(start|end)\.p0\((?:i64 (-?\d+), )?ptr (?:(?:noundef|nonnull) )*(%[-\w.$]+)\)(?: #\d+)?',line)
        return marker.groups() if marker else None
    def execute(self,ir,name,initialize=False):
        self.active_language='c' if initialize else 'rust'
        self.current_ir=ir
        # Initial liveness of an alloca with lifetime markers differs from an
        # unmarked alloca. Match only the selected function, not other bodies.
        match=re.search(r'^define [^\n]*@'+re.escape(name)+r'\([^\n]*\)[^\n]*\{\n(.*?)^\}',ir,re.M|re.S)
        body=match.group(1) if match else ''
        try:
            from .layout_ir import Layout
        except ImportError:
            from layout_ir import Layout
        self.layout=Layout(ir)
        if re.search(r'"(?:no-nans-fp-math|no-infs-fp-math|unsafe-fp-math)"="true"',ir):raise Unsupported('uncontracted fast-math assumptions')
        for mode in re.findall(r'"denormal-fp-math(?:-f32)?"="([^"]+)"',ir):
            if any(part!='ieee' for part in mode.split(',')):raise Unsupported('non-IEEE denormal mode')
        self.constant_regions=self.parse_constants(ir,body)
        self.range_metadata={m[1]:m[2] for m in re.finditer(r'^!(\d+) = !\{([^\n]*)\}$',ir,re.M)}
        self.lifetime_allocas={marker[2] for line in self.body_lines(body) if (marker:=self.lifetime_marker(line)) is not None}
        return super().execute(ir,name,initialize)
    def body_lines(self,body):
        lines=[];pending=None
        for raw in body.splitlines():
            line=raw.split(';')[0].strip()
            if pending is not None:
                pending+=' '+line
                if ']' in line:
                    lines.append(pending);pending=None
            elif line.startswith('switch ') and '[' in line and ']' not in line:pending=line
            else:lines.append(line)
        if pending is not None:raise Unsupported('unterminated switch case list')
        return lines
    def terminator(self,line,env):
        if not line.startswith('switch '):return None
        # Every integer value follows exactly one edge; use the original source
        # block as predecessor, preserving phi semantics in destination blocks.
        line=re.sub(r',\s*!(?:prof|unpredictable|dbg|llvm\.loop)\s*!\d+','',line)
        m=re.fullmatch(r'switch (i(?:8|16|32|64|128)) ([^,]+), label %([-\w.$]+)\s*\[(.*)\]',line)
        if not m:raise Unsupported('unsupported switch syntax: '+line)
        ty,operand,default,cases=m.groups();value=self.const(ty,operand,env)
        edges=[];conditions=[];seen=set();rest=cases
        while rest.strip():
            case=re.match(r'\s*(i\d+) (-?\d+), label %([-\w.$]+)(?=\s|$)',rest)
            if not case or case.group(1)!=ty:raise Unsupported('unsupported switch case list')
            _,number,target=case.groups();bits=int(number)%(1<<int(ty[1:]))
            if bits in seen:raise Unsupported('duplicate switch case value')
            seen.add(bits);condition=self.t(K.EQUAL,value,self.bv(bits,int(ty[1:])))
            edges.append((target,condition));conditions.append(condition);rest=rest[case.end():]
            if len(edges)>256:raise Unsupported('switch case budget exceeded')
        edges.append((default,self.t(K.NOT,self.disjunction(conditions))))
        return edges
    def parse_parameter(self,arg):
        if not arg.startswith('ptr '):return super().parse_parameter(arg)
        m=re.fullmatch(r'ptr\s+((?:(?:noundef|nocapture|readonly|writeonly|readnone|noalias|nonnull|captures\((?:none|address_is_null|address|read_provenance|address, read_provenance)\)|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|initializes\(\(\d+, \d+\)(?:, \(\d+, \d+\))*\))\s+)*)(%[-\w.$]+)',arg)
        if not m:raise Unsupported('unsupported memory pointer attributes: '+arg)
        if not self.pointer_map:raise Unsupported('pointer parameter requires an explicit allocation contract')
        index=len(self.pointer_attrs)%len(self.pointer_map)
        attrs=m.group(1);pm=self.pointer_map[index]
        if any(int(x) not in [1,2,4,8,16] for x in re.findall(r'align (\d+)',attrs)):raise Unsupported('pointer alignment exceeds contract')
        if pm.get('kind')=='null':
            if 'nonnull' in attrs or re.search(r'dereferenceable\(\d+\)',attrs):
                raise Unsupported('null pointer topology rejected by nonnull/dereferenceable attribute')
        else:
            aid=pm['allocation'];size=self.allocations[aid]['bytes']
            if 'noalias' in attrs and sum(1 for x in self.pointer_map if x.get('kind')=='allocation' and x.get('allocation')==aid)>1:
                raise Unsupported('aliased pointer topology rejected by noalias attribute')
            if any(int(x)>size for x in re.findall(r'dereferenceable\((\d+)\)',attrs)):raise Unsupported('pointer extent attribute exceeds contract')
            for init_grp in re.findall(r'initializes\(((?:\(\d+, \d+\)(?:, )?)+)\)',attrs):
                for lo,hi in re.findall(r'\((\d+), (\d+)\)',init_grp):
                    if not 0<=int(lo)<int(hi)<=size:raise Unsupported('initializes range exceeds contract')
        self.pointer_attrs.append(attrs)
        return 'ptr',m.group(2)
    def _ensure_initial_allocations(self):
        while len(self.initial)<len(self.allocations):
            aid=len(self.initial)
            data=[]
            for j in range(self.allocations[aid]['bytes']):
                term=self.s.mkConst(self.sort('i8'),f'buffer{aid}_byte{j}')
                self.inputs.append(term);self.flat_types.append('i8');data.append(term)
            self.initial.append(data)
    def input(self,ty,index):
        if ty!='ptr':
            self.flat_types.append(ty)
            return super().input(ty,index)
        p_idx=sum(1 for t in self.input_types if t=='ptr')
        if p_idx>=len(self.pointer_map):raise Unsupported('allocation count mismatch')
        self._ensure_initial_allocations()
        pm=self.pointer_map[p_idx]
        value=Pointer(None,self.bv(0)) if pm.get('kind')=='null' else Pointer(pm['allocation'],self.bv(0))
        self.input_types.append('ptr');self.values.append(value)
        return value
    def initial_state(self,env):
        self._ensure_initial_allocations()
        if len(self.initial)!=len(self.allocations):raise Unsupported('allocation signature mismatch')
        param_attrs=self.pointer_attrs[-len(self.pointer_map):] if self.pointer_map else []
        self.active_attrs=[]
        for i in range(len(self.allocations)):
            mapped=[a for a,pm in zip(param_attrs,self.pointer_map) if pm.get('kind')=='allocation' and pm.get('allocation')==i]
            if len(mapped)<=1:
                self.active_attrs.append(mapped[0] if mapped else '')
            else:
                tokens=[]
                if all('readonly' in a for a in mapped):tokens.append('readonly')
                if all('readnone' in a for a in mapped):tokens.append('readnone')
                for a in mapped:
                    for grp in re.findall(r'initializes\((?:\(\d+, \d+\)(?:, )?)+\)',a):
                        tokens.append(grp)
                self.active_attrs.append(' '.join(tokens))
        initialized=[]
        for i,attrs in enumerate(self.active_attrs):
            ranges=[(int(lo),int(hi)) for grp in re.findall(r'initializes\(((?:\(\d+, \d+\)(?:, )?)+)\)',attrs) for lo,hi in re.findall(r'\((\d+), (\d+)\)',grp)]
            initialized.append([self.false if any(lo<=j<hi for lo,hi in ranges) else self.true for j in range(self.allocations[i]['bytes'])])
        state={**env,'__memory__':[list(x) for x in self.initial],'__initialized__':initialized,
                '__regions__':[{**x,'alignment':16,'attrs':self.active_attrs[i],'stack':False,'heap':False} for i,x in enumerate(self.allocations)],
                '__live__':[self.true for x in self.allocations],'__ptr_slots__':{}}
        for symbol,data,alignment in self.constant_regions:
            aid=len(state['__regions__']);state[symbol]=Pointer(aid,self.bv(0))
            state['__regions__'].append({'bytes':len(data),'mutable':False,'alignment':alignment,'attrs':'readonly','stack':False,'heap':False})
            state['__memory__'].append([self.bv(x,8) for x in data])
            state['__initialized__'].append([self.true]*len(data));state['__live__'].append(self.true)
        return state
    def parse_constants(self,ir,body):
        """Immutable private integer tables only; no symbolic/global state."""
        used=set(re.findall(r'@[-\w.$]+',body));values=[];total=0
        for line in ir.splitlines():
            if not line.startswith('@') or line.split(' ',1)[0] not in used:continue
            m=re.fullmatch(r'(@[-\w.$]+) = (?:private|internal) (?:(?:unnamed_addr|local_unnamed_addr) )?constant (i(?:8|16|32|64)|\[\d+ x i(?:8|16|32|64)\]) (.+), align (\d+)',line)
            if not m:continue # Unsupported globals remain inaccessible.
            symbol,ty,literal,align=m.groups();align=int(align)
            array=re.fullmatch(r'\[(\d+) x (i\d+)\]',ty)
            count,element=(int(array[1]),array[2]) if array else (1,ty)
            width=int(element[1:])//8;size=count*width
            if not 0<size<=4096 or total+size>4096 or align not in [1,2,4,8,16]:continue
            if literal=='zeroinitializer':data=bytes(size)
            elif array and element=='i8' and re.fullmatch(r'c"(?:[^"\\]|\\[0-9A-Fa-f]{2})*"',literal):
                parts=re.findall(r'\\([0-9A-Fa-f]{2})|([^\\])',literal[2:-1])
                if any(b and ord(b)>127 for a,b in parts):continue
                data=bytes(int(a,16) if a else ord(b) for a,b in parts)
            else:
                lanes=split_args(literal[1:-1]) if array and literal.startswith('[') and literal.endswith(']') else [element+' '+literal] if not array else []
                if len(lanes)!=count:continue
                matches=[re.fullmatch(re.escape(element)+r' (-?\d+)',lane) for lane in lanes]
                if not all(matches):continue
                data=b''.join((int(x[1])%(1<<(width*8))).to_bytes(width,'little') for x in matches)
            if len(data)!=size:raise Unsupported('immutable constant length mismatch')
            total+=size;values.append((symbol,data,align))
        return values

    def copy_state(self,state):
        return {**state,'__memory__':[list(x) for x in state['__memory__']],'__initialized__':[list(x) for x in state['__initialized__']],
                '__regions__':list(state['__regions__']),'__live__':list(state['__live__']),'__ptr_slots__':dict(state.get('__ptr_slots__',{}))}
    def return_obligation(self,state):
        # Only caller-visible bytes must be initialized on return. Unread stack
        # padding is allowed; every load checks its own shadow initializedness.
        return self.conjunction([x for group in state['__initialized__'][:len(self.allocations)] for x in group])
    def returned(self,value,state):
        if value.getSort().isBoolean():value=self.t(K.ITE,value,self.bv(1,8),self.bv(0,8))
        terms=[value]+[x for data in state['__memory__'][:len(self.allocations)] for x in data]
        return terms[0] if len(terms)==1 else self.t(K.BITVECTOR_CONCAT,*terms)
    def pointer(self,p,env):
        p=p.strip()
        if p=='null':return Pointer(None,self.bv(0))
        dm=re.fullmatch(r'inttoptr \(i64 (\d+) to ptr\)',p)
        if dm:
            addr=int(dm.group(1))
            return Pointer(None,self.bv(0)) if addr==0 else Pointer(('dangling',addr),self.bv(0))
        value=env.get(p)
        if not isinstance(value,Pointer):raise Unsupported('access outside declared allocations: '+p)
        return value
    def const(self,ty,value,env):
        if ty=='ptr':return self.pointer(value,env)
        return super().const(ty,value,env)
    def _single_access(self,aid,offset,width,align,env=None):
        if not isinstance(aid,int):return self.false
        region=(env['__regions__'] if env is not None else self.allocations)[aid]
        size=region['bytes']
        if align not in [1,2,4,8,16,32,64,128]:raise Unsupported('unsupported memory alignment')
        if width>size or align>region.get('alignment',16):return self.false
        live=env['__live__'][aid] if env is not None else self.true
        return self.t(K.AND,live,self.t(K.BITVECTOR_ULE,offset,self.bv(size-width)),self.t(K.EQUAL,self.t(K.BITVECTOR_UREM,offset,self.bv(align)),self.bv(0)))
    def access(self,p,width,align,env=None):
        if p.is_single:return self._single_access(p.allocation,p.offset,width,align,env)
        if align not in [1,2,4,8,16,32,64,128]:raise Unsupported('unsupported memory alignment')
        guards=[]
        for g,aid,off in p.branches:
            gt=self.true if g is None else g
            if not isinstance(aid,int):guards.append(self.t(K.NOT,gt))
            else:guards.append(self.t(K.IMPLIES,gt,self._single_access(aid,off,width,align,env)))
        return self.conjunction(guards)
    def _single_read_safe(self,aid,offset,width,env):
        if not isinstance(aid,int):return self.false
        if 'readnone' in env['__regions__'][aid]['attrs']:return self.false
        constant=self.s.simplify(offset)
        if constant.isBitVectorValue():
            start=int(constant.getBitVectorValue(10))
            if start+width>len(env['__initialized__'][aid]):return self.false
            return self.conjunction(env['__initialized__'][aid][start:start+width])
        guards=[]
        for j,initialized in enumerate(env['__initialized__'][aid]):
            touched=self.disjunction([self.t(K.EQUAL,offset,self.bv(j-k)) for k in range(width)])
            guards.append(self.t(K.OR,self.t(K.NOT,touched),initialized))
        return self.conjunction(guards)
    def read_safe(self,p,width,env):
        if p.is_single:return self._single_read_safe(p.allocation,p.offset,width,env)
        guards=[]
        for g,aid,off in p.branches:
            if not isinstance(aid,int):continue
            gt=self.true if g is None else g
            guards.append(self.t(K.IMPLIES,gt,self._single_read_safe(aid,off,width,env)))
        return self.conjunction(guards)
    def _single_read(self,aid,offset,width,env):
        data=env['__memory__'][aid];value=self.bv(0,width*8)
        constant=self.s.simplify(offset)
        if constant.isBitVectorValue():
            start=int(constant.getBitVectorValue(10));chunk=data[start:start+width]
            if len(chunk)!=width:return value
            return chunk[0] if width==1 else self.t(K.BITVECTOR_CONCAT,*reversed(chunk))
        for j in reversed(range(len(data)-width+1)):
            chunk=data[j] if width==1 else self.t(K.BITVECTOR_CONCAT,*reversed(data[j:j+width]))
            value=self.t(K.ITE,self.t(K.EQUAL,offset,self.bv(j)),chunk,value)
        return value
    def read(self,p,width,env):
        if p.is_single:return self._single_read(p.allocation,p.offset,width,env)
        value=self.bv(0,width*8)
        for g,aid,off in reversed(p.branches):
            if not isinstance(aid,int):continue
            branch_val=self._single_read(aid,off,width,env)
            value=branch_val if g is None else self.t(K.ITE,g,branch_val,value)
        return value
    def _single_write(self,aid,offset,value,width,env):
        data=env['__memory__'][aid]
        constant=self.s.simplify(offset)
        if constant.isBitVectorValue():
            start=int(constant.getBitVectorValue(10))
            if start+width>len(data):return self.false
            for k in range(width):
                data[start+k]=value if width==1 else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,8*k+7,8*k),value)
                env['__initialized__'][aid][start+k]=self.true
            region=env['__regions__'][aid]
            return self.true if region['mutable'] and not any(x in region['attrs'] for x in ['readonly','readnone']) else self.false
        for j in range(len(data)):
            term=data[j]
            for k in range(width):
                byte=value if width==1 else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,8*k+7,8*k),value)
                term=self.t(K.ITE,self.t(K.EQUAL,offset,self.bv(j-k)),byte,term)
            data[j]=term
            touched=self.disjunction([self.t(K.EQUAL,offset,self.bv(j-k)) for k in range(width)])
            env['__initialized__'][aid][j]=self.t(K.OR,env['__initialized__'][aid][j],touched)
        region=env['__regions__'][aid]
        return self.true if region['mutable'] and not any(x in region['attrs'] for x in ['readonly','readnone']) else self.false
    def write(self,p,value,width,env):
        if p.is_single:return self._single_write(p.allocation,p.offset,value,width,env)
        guards=[]
        for g,aid,off in p.branches:
            gt=self.true if g is None else g
            if not isinstance(aid,int):
                guards.append(self.t(K.NOT,gt))
                continue
            if g is None:
                guards.append(self._single_write(aid,off,value,width,env))
            else:
                old_mem=list(env['__memory__'][aid])
                old_init=list(env['__initialized__'][aid])
                ok_b=self._single_write(aid,off,value,width,env)
                env['__memory__'][aid]=[self.t(K.ITE,gt,nb,ob) for nb,ob in zip(env['__memory__'][aid],old_mem)]
                env['__initialized__'][aid]=[self.t(K.ITE,gt,ni,oi) for ni,oi in zip(env['__initialized__'][aid],old_init)]
                guards.append(self.t(K.IMPLIES,gt,ok_b))
        return self.conjunction(guards)
    def _heap_alloc(self, size, align, zeroed, env):
        if not self.advanced_memory:
            raise Unsupported('bounded heap allocation requires advanced memory mode')
        if align not in [1,2,4,8,16,32,64,128] or not 0<size<=2048:
            raise Unsupported('bounded heap allocation requires 1..2048 constant bytes and bounded power-of-two alignment')
        if sum(x['bytes'] for x in env['__regions__'])+size>4096:
            raise Unsupported('bounded heap memory budget exceeded')
        aid=len(env['__regions__'])
        env['__regions__'].append({'bytes':size,'mutable':True,'alignment':align,'attrs':'','stack':False,'heap':True,'origin':f'heap_{aid}'})
        env['__memory__'].append([self.bv(0,8) for _ in range(size)])
        env['__initialized__'].append([self.true if zeroed else self.false for _ in range(size)])
        env['__live__'].append(self.true)
        return Pointer(aid,self.bv(0)),self.true
    def _heap_free(self, p, env, expected_size=None, expected_align=None):
        guards=[]
        for g,aid,off in p.branches:
            gt=self.true if g is None else g
            if aid is None:
                # C free(NULL) is a valid no-op; Rust __rust_dealloc requires nonnull.
                if expected_size is not None:
                    guards.append(self.t(K.NOT,gt))
                continue
            if not isinstance(aid,int):
                guards.append(self.t(K.NOT,gt))
                continue
            reg=env['__regions__'][aid]
            if not reg.get('heap',False):
                guards.append(self.t(K.NOT,gt))
                continue
            if expected_size is not None and reg['bytes']!=expected_size:
                guards.append(self.t(K.NOT,gt))
                continue
            if expected_align is not None and reg.get('alignment')!=expected_align:
                guards.append(self.t(K.NOT,gt))
                continue
            ok_b=self.t(K.AND,env['__live__'][aid],self.t(K.EQUAL,off,self.bv(0)))
            guards.append(ok_b if g is None else self.t(K.IMPLIES,gt,ok_b))
            env['__live__'][aid]=self.false if g is None else self.t(K.AND,env['__live__'][aid],self.t(K.NOT,gt))
        return self.conjunction(guards)
    def _gep_apply(self, p, delta_128, flags, env, extra_ok=None):
        if p.is_single:
            start=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),p.offset)
            total=self.t(K.BITVECTOR_ADD,start,delta_128)
            ok=self.t(K.BITVECTOR_ULE,total,self.bv(env['__regions__'][p.allocation]['bytes'],128))
            if extra_ok is not None:ok=self.t(K.AND,ok,extra_ok)
            return Pointer(p.allocation,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),total)),ok
        new_branches=[];guards=[]
        for g,aid,off in p.branches:
            gt=self.true if g is None else g
            if aid is None:
                ok_b=self.t(K.EQUAL,delta_128,self.bv(0,128)) if 'inbounds' in flags else self.true
                new_branches.append((g,None,off))
                guards.append(self.t(K.IMPLIES,gt,ok_b))
            else:
                start=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),off)
                total=self.t(K.BITVECTOR_ADD,start,delta_128)
                ok_b=self.t(K.BITVECTOR_ULE,total,self.bv(env['__regions__'][aid]['bytes'],128))
                if extra_ok is not None:ok_b=self.t(K.AND,ok_b,extra_ok)
                new_branches.append((g,aid,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),total)))
                guards.append(self.t(K.IMPLIES,gt,ok_b))
        return Pointer(None,self.bv(0),branches=new_branches),self.conjunction(guards)
    def _compare_pointers(self, pred, pa, pb):
        if pa.is_single and pb.is_single and pa.allocation==pb.allocation:
            kind={'eq':K.EQUAL,'ne':K.DISTINCT,'ult':K.BITVECTOR_ULT,'ule':K.BITVECTOR_ULE,'ugt':K.BITVECTOR_UGT,'uge':K.BITVECTOR_UGE}[pred]
            return self.t(kind,pa.offset,pb.offset)
        if not self.advanced_memory:
            if pa.is_single and pb.is_null_const and pred in {'eq','ne'}:
                return self.true if pred=='ne' else self.false
            raise Unsupported('cross-allocation pointer comparison requires address relation')
        terms=[]
        for ga,aida,offa in pa.branches:
            for gb,aidb,offb in pb.branches:
                if ga is None and gb is None:gp=self.true
                elif ga is None:gp=gb
                elif gb is None:gp=ga
                else:gp=self.t(K.AND,ga,gb)
                if aida==aidb:
                    if not isinstance(aida,int):
                        bres=self.true if pred in {'eq','ule','uge'} else self.false
                    else:
                        kind={'eq':K.EQUAL,'ne':K.DISTINCT,'ult':K.BITVECTOR_ULT,'ule':K.BITVECTOR_ULE,'ugt':K.BITVECTOR_UGT,'uge':K.BITVECTOR_UGE}[pred]
                        bres=self.t(kind,offa,offb)
                else:
                    if pred=='eq':bres=self.false
                    elif pred=='ne':bres=self.true
                    elif aida is None:bres=self.true if pred in {'ult','ule'} else self.false
                    elif aidb is None:bres=self.true if pred in {'ugt','uge'} else self.false
                    else:raise Unsupported('cross-allocation relational pointer comparison requires address order')
                terms.append(self.t(K.AND,gp,bres))
        return self.disjunction(terms)
    def clean(self,line):
        line=re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef|llvm\.loop)\s*!\d+','',line).strip()
        if '!' in line:raise Unsupported('unsupported memory metadata: '+line)
        return line
    def statement(self,line,env):
        if re.match(r'%[-\w.$]+ = load ',line) and ', !range !' in line:return None
        # This marker only declares an optimization alias scope. No alias facts
        # are imported: all accesses still use the explicit allocation model.
        if re.fullmatch(r'(?:tail )?call void @llvm\.experimental\.noalias\.scope\.decl\(metadata !\d+\)(?: #\d+)?',line):return self.true
        line=self.clean(line)
        m=re.fullmatch(r'(%[-\w.$]+) = alloca (i8|i16|i32|i64|i128|double|ptr|%[-\w.$]+|\[\d+ x i(?:8|16|32|64|128)\])(?:, i(?:32|64) (\d+))?, align (\d+)',line)
        if m:
            symbol,ty,count,alignment=m.groups();alignment=int(alignment)
            array=re.fullmatch(r'\[(\d+) x i(\d+)\]',ty)
            base_size=8 if ty in {'double','ptr'} else (self.layout.supported(ty)['size'] if ty.startswith('%') else (int(array.group(1))*int(array.group(2))//8 if array else int(ty[1:])//8))
            size=base_size*int(count or 1)
            if alignment not in [1,2,4,8,16,32,64,128] or not 0<size<=2048:raise Unsupported('stack allocation requires 1..2048 constant bytes and bounded power-of-two alignment')
            if sum(x['bytes'] for x in env['__regions__'])+size>4096:raise Unsupported('bounded stack memory budget exceeded')
            aid=len(env['__regions__']);env[symbol]=Pointer(aid,self.bv(0))
            env['__regions__'].append({'bytes':size,'mutable':True,'alignment':alignment,'attrs':'','stack':True,'heap':False,'origin':symbol})
            # Terms for unread bytes have arbitrary values, but cannot affect a
            # successful proof: loads require initializedness for every byte.
            env['__memory__'].append([self.bv(0,8) for _ in range(size)])
            env['__initialized__'].append([self.false for _ in range(size)])
            env['__live__'].append(self.false if symbol in self.lifetime_allocas else self.true)
            return self.true
        marker=self.lifetime_marker(line)
        if marker is not None:
            action,size,symbol=marker;p=self.pointer(symbol,env);region=env['__regions__'][p.allocation]
            if not region['stack'] or symbol!=region['origin'] or size is not None and int(size) not in {-1,region['bytes']}:raise Unsupported('lifetime marker requires the complete direct stack allocation')
            if action=='start':
                env['__initialized__'][p.allocation]=[self.false for _ in range(region['bytes'])]
                env['__live__'][p.allocation]=self.true
            else:env['__live__'][p.allocation]=self.false
            return self.t(K.EQUAL,p.offset,self.bv(0))
        m=re.fullmatch(r'store <(\d+) x (i8|i16|i32|i64|i128)> (zeroinitializer|<.*>), ptr ([%@][-\w.$]+), align (\d+)',line)
        if m:
            count,ty,literal,p,alignment=m.groups();count=int(count);bits=int(ty[1:]);width=count*bits//8
            if not 0<width<=128:raise Unsupported('constant vector store exceeds bounded byte width')
            if literal=='zeroinitializer':value=self.bv(0,width*8)
            else:
                lanes=split_args(literal[1:-1])
                if len(lanes)!=count:raise Unsupported('constant vector lane count mismatch')
                values=[]
                for lane in lanes:
                    element=re.fullmatch(re.escape(ty)+r' (-?\d+)',lane)
                    if not element:raise Unsupported('vector stores require initialized integer constant lanes')
                    values.append(self.const(ty,element.group(1),env))
                # Little-endian lane order: lane zero occupies the first bytes.
                value=values[0] if count==1 else self.t(K.BITVECTOR_CONCAT,*reversed(values))
            p=self.pointer(p,env)
            return self.t(K.AND,self.access(p,width,int(alignment),env),self.write(p,value,width,env))
        m=re.fullmatch(r'store double ([^,]+), ptr ([%@][-\w.$]+), align (\d+)',line)
        if m:
            value,p,alignment=m.groups();fp_val=self.const('double',value,env)
            if fp_val not in self._fp_bits:raise Unsupported('storing computed non-bit-exact floating-point value to memory requires NaN-payload policy')
            p=self.pointer(p,env)
            return self.t(K.AND,self.access(p,8,int(alignment),env),self.write(p,self._fp_bits[fp_val],8,env))
        m=re.fullmatch(r'store ptr (null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+), ptr ([%@][-\w.$]+), align (\d+)',line)
        if m:
            val_sym,dest_sym,alignment=m.groups();val_ptr=self.pointer(val_sym,env);dest_ptr=self.pointer(dest_sym,env)
            if val_ptr.is_null_const:sentinel=self.bv(0,64)
            elif len(val_ptr.branches)==1 and isinstance(val_ptr.branches[0][1],tuple):sentinel=self.bv(val_ptr.branches[0][1][1],64)
            else:sentinel=self.bv(0x1000,64)
            ok=self.t(K.AND,self.access(dest_ptr,8,int(alignment),env),self.write(dest_ptr,sentinel,8,env))
            if dest_ptr.is_single:
                co=self.s.simplify(dest_ptr.offset)
                if co.isBitVectorValue():
                    env.setdefault('__ptr_slots__',{})[(dest_ptr.allocation,int(co.getBitVectorValue(10)))]=val_ptr
            return ok
        m=re.fullmatch(r'store (i8|i16|i24|i32|i40|i48|i56|i64|i72|i80|i88|i96|i104|i112|i120|i128) ([^,]+), ptr ([%@][-\w.$]+), align (\d+)',line)
        if m:
            ty,value,p,alignment=m.groups();width=int(ty[1:])//8;p=self.pointer(p,env)
            return self.t(K.AND,self.access(p,width,int(alignment),env),self.write(p,self.const(ty,value,env),width,env))
        m=re.fullmatch(r'(?:tail )?call void @llvm\.assume\(i1 ([^)]+)\)(?: #\d+)?',line)
        if m:return self.const('i1',m.group(1),env)
        if re.fullmatch(r'(?:tail )?call void @[-\w.$\x01]*__rust_no_alloc_shim_is_unstable(?:_v\d+)?\(\)(?: #\d+)?',line):
            if not self.advanced_memory:
                raise Unsupported('heap allocation shim requires advanced memory mode')
            return self.true
        m=re.fullmatch(r'(?:tail )?call void @free\(ptr (?:(?:noundef|nonnull|nocapture|noalias|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|captures\([^)]*\))\s+)*(null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+)\)(?: #\d+)?',line)
        if m:return self._heap_free(self.pointer(m.group(1),env),env)
        m=re.fullmatch(r'(?:tail )?call void @[-\w.$\x01]*__rust_dealloc\(ptr (?:(?:noundef|nonnull|nocapture|noalias|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|captures\([^)]*\))\s+)*(null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+), i64 (?:noundef )?(\d+), i64 (?:noundef )?(\d+)\)(?: #\d+)?',line)
        if m:return self._heap_free(self.pointer(m.group(1),env),env,expected_size=int(m.group(2)),expected_align=int(m.group(3)))
        m=re.fullmatch(r'(?:tail )?call void @llvm\.(memcpy|memmove|memset)\.[\w.]+\((.*)\)(?: #\d+)?',line)
        if m:
            name,args=m.groups();args=split_args(args)
            if len(args)!=4 or args[3] not in {'i1 false','i1 noundef false'}:raise Unsupported('unsupported/volatile memory intrinsic')
            count=re.fullmatch(r'i(?:32|64) (?:noundef )?(\d+)',args[2])
            if not count or int(count.group(1))>2048:raise Unsupported('memory intrinsic requires bounded constant length')
            n=int(count.group(1))
            def ptr_arg(arg):
                am=re.fullmatch(r'ptr (?:(?:noundef|nonnull|noalias|align \d+|dereferenceable\(\d+\)) )*([%@][-\w.$]+)',arg)
                if not am:raise Unsupported('memory intrinsic pointer syntax')
                p=self.pointer(am.group(1),env);ok=self.access(p,n,1,env)
                for alignment in re.findall(r'align (\d+)',arg):ok=self.t(K.AND,ok,self.access(p,0,int(alignment),env))
                for extent in re.findall(r'dereferenceable\((\d+)\)',arg):ok=self.t(K.AND,ok,self.access(p,int(extent),1,env))
                return p,ok
            dest,ok=ptr_arg(args[0])
            if name=='memset':
                am=re.fullmatch(r'i8 (?:noundef )?(.+)',args[1])
                if not am:raise Unsupported('memory fill value syntax')
                vals=[self.const('i8',am.group(1),env)]*n
            else:
                src,valid=ptr_arg(args[1]);ok=self.t(K.AND,ok,valid,self.read_safe(src,n,env))
                if name=='memcpy' and n:
                    for gs,sa,so in src.branches:
                        for gd,da,do in dest.branches:
                            if sa is not None and sa==da:
                                non_ov=self.t(K.OR,self.t(K.BITVECTOR_ULE,self.t(K.BITVECTOR_ADD,so,self.bv(n)),do),self.t(K.BITVECTOR_ULE,self.t(K.BITVECTOR_ADD,do,self.bv(n)),so))
                                cond=self.true if (gs is None and gd is None) else (gd if gs is None else (gs if gd is None else self.t(K.AND,gs,gd)))
                                ok=self.t(K.AND,ok,self.t(K.IMPLIES,cond,non_ov))
                # Snapshot before writes implements memmove overlap correctly.
                vals=[self.read(self._offset_pointer(src,self.bv(j)),1,env) for j in range(n)]
            for j,value in enumerate(vals):ok=self.t(K.AND,ok,self.write(self._offset_pointer(dest,self.bv(j)),value,1,env))
            return ok
        m=re.fullmatch(r'(?:tail )?call (?:(?:fastcc|coldcc|cc\d+) )?void @([-\w.$\x01]+)\((.*)\)(?: #\d+)?',line)
        if m and not m.group(1).startswith('llvm.'):
            _,ok=self._invoke_callee_summary('void',m.group(1),m.group(2),env)
            return ok
        return None
    def instruction(self,op,env):
        ranged=re.search(r', !range !(\d+)(?=,|$)',op)
        if ranged:
            base=op[:ranged.start()]+op[ranged.end():]
            if not base.startswith('load '):raise Unsupported('range metadata only modeled on integer loads')
            ty=re.match(r'load (i\d+),',base)
            if not ty:raise Unsupported('range metadata requires scalar integer load')
            ty=ty[1];width=int(ty[1:]);raw=self.range_metadata.get(ranged[1],'')
            bounds=[re.fullmatch(re.escape(ty)+r' (-?\d+)',x) for x in split_args(raw)]
            if not bounds or len(bounds)%2 or len(bounds)>64 or not all(bounds):raise Unsupported('invalid integer range metadata')
            value,ok=self.instruction(base,env);guards=[]
            for lo,hi in zip(bounds[::2],bounds[1::2]):
                lo,hi=int(lo[1])%(1<<width),int(hi[1])%(1<<width)
                if lo==hi:raise Unsupported('empty/full range metadata is invalid')
                ge=self.t(K.BITVECTOR_UGE,value,self.bv(lo,width));lt=self.t(K.BITVECTOR_ULT,value,self.bv(hi,width))
                guards.append(self.t(K.AND if lo<hi else K.OR,ge,lt))
            return value,self.t(K.AND,ok,self.disjunction(guards))
        op=self.clean(op)
        try:
            from .aggregate_ir import operation
        except ImportError:
            from aggregate_ir import operation
        aggregate=operation(self,op,env)
        if aggregate is not None:return aggregate
        m=re.fullmatch(r'(?:tail )?call (?:(?:noalias|noundef|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*ptr @malloc\(i64 (?:noundef )?(\d+)\)(?: #\d+)?',op)
        if m:return self._heap_alloc(int(m.group(1)),16,False,env)
        m=re.fullmatch(r'(?:tail )?call (?:(?:noalias|noundef|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*ptr @calloc\(i64 (?:noundef )?(\d+), i64 (?:noundef )?(\d+)\)(?: #\d+)?',op)
        if m:return self._heap_alloc(int(m.group(1))*int(m.group(2)),16,True,env)
        m=re.fullmatch(r'(?:tail )?call (?:(?:noalias|noundef|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*ptr @[-\w.$\x01]*(__rust_alloc(?:_zeroed)?)\(i64 (?:noundef )?(\d+), i64 (?:noundef )?(\d+)\)(?: #\d+)?',op)
        if m:return self._heap_alloc(int(m.group(2)),int(m.group(3)),m.group(1).endswith('_zeroed'),env)
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) (%[-\w.$]+), ptr (null|[%@][-\w.$]+), (.+)',op)
        if m:
            flags,ty,symbol,indices=m.groups();p=self.pointer(symbol,env);desc=self.layout.supported(ty)
            items=split_args(indices)
            if not items or not re.fullmatch(r'i(?:32|64) 0',items[0]):raise Unsupported('record GEP requires zero outer index')
            offset=0
            for item in items[1:]:
                idx=re.fullmatch(r'i(?:32|64) (\d+)',item)
                if not idx:raise Unsupported('record GEP requires constant member indices')
                index=int(idx[1])
                if desc['kind']=='struct' and index<len(desc['fields']):delta,desc=desc['fields'][index]
                elif desc['kind']=='array' and index<desc['count']:delta=index*desc['element']['size'];desc=desc['element']
                else:raise Unsupported('record GEP index outside aggregate')
                offset+=delta
            return self._gep_apply(p,self.bv(offset,128),flags,env)
        m=re.fullmatch(r'bitcast i64 (%[-\w.$]+|-?\d+) to double',op)
        if m:return self.fp(self.const('i64',m[1],env)),self.true
        m=re.fullmatch(r'(?:tail )?call \{ (i(?:8|16|32|64|128)), i1 \} @llvm\.([us])(add|sub|mul)\.with\.overflow\.\1\(\1 (?:noundef )?([^,]+), \1 (?:noundef )?([^)]+)\)(?: #\d+)?',op)
        if m:
            ty,signed,name,av,bv=m.groups();width=int(ty[1:]);a=self.const(ty,av,env);b=self.const(ty,bv,env)
            kind={'add':K.BITVECTOR_ADD,'sub':K.BITVECTOR_SUB,'mul':K.BITVECTOR_MULT}[name]
            value=self.t(kind,a,b);ext=K.BITVECTOR_SIGN_EXTEND if signed=='s' else K.BITVECTOR_ZERO_EXTEND
            wide=lambda x:self.s.mkTerm(self.s.mkOp(ext,width),x)
            overflow=self.t(K.DISTINCT,self.t(kind,wide(a),wide(b)),wide(value))
            # Overflow intrinsics return a flag; overflow is valid behavior.
            return OverflowResult(ty,value,overflow),self.true
        m=re.fullmatch(r'extractvalue \{ (i(?:8|16|32|64|128)), i1 \} (%[-\w.$]+), ([01])',op)
        if m:
            ty,symbol,index=m.groups();value=env.get(symbol)
            if not isinstance(value,OverflowResult) or value.integer_type!=ty:raise Unsupported('extractvalue requires matching modeled overflow aggregate')
            return value.overflow if index=='1' else value.value,self.true
        # For a homogeneous array GEP the first index scales the whole array,
        # and the second scales an element. Re-express it as a byte GEP only
        # after computing both offsets at double pointer width.
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) \[(\d+) x (i8|i16|i32|i64|i128|double|ptr)\], ptr (null|[%@][-\w.$]+), (i32|i64) ([^,]+), (i32|i64) (.+)',op)
        if m:
            flags,count,ty,p,it,outer,jt,inner=m.groups();p=self.pointer(p,env)
            if not 0<int(count)<=256 or outer.strip()!='0':raise Unsupported('array GEP requires bounded array and zero outer index')
            def index(ty,value):return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,128-int(ty[1:])),self.const(ty,value,env))
            oi,ii=index(it,outer),index(jt,inner);size=8 if ty in {'double','ptr'} else int(ty[1:])//8
            delta=self.t(K.BITVECTOR_ADD,self.t(K.BITVECTOR_MULT,oi,self.bv(int(count)*size,128)),self.t(K.BITVECTOR_MULT,ii,self.bv(size,128)))
            extra=self.true
            if 'nuw' in flags:extra=self.t(K.AND,extra,self.t(K.BITVECTOR_SGE,oi,self.bv(0,128)),self.t(K.BITVECTOR_SGE,ii,self.bv(0,128)),self.t(K.BITVECTOR_ULE,delta,self.bv((1<<64)-1,128)))
            if 'nusw' in flags:
                low=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),delta)
                extra=self.t(K.AND,extra,self.t(K.EQUAL,delta,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,64),low)))
            return self._gep_apply(p,delta,flags,env,extra_ok=extra)
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) (i8|i16|i32|i64|i128|double|ptr), ptr (null|[%@][-\w.$]+), (i32|i64) (.+)',op)
        if m:
            flags,ty,p,it,index=m.groups();p=self.pointer(p,env);delta=self.const(it,index,env)
            wide=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,128-int(it[1:])),delta)
            size=8 if ty in {'double','ptr'} else int(ty[1:])//8
            scaled=self.t(K.BITVECTOR_MULT,wide,self.bv(size,128))
            extra=self.true
            if 'nuw' in flags:extra=self.t(K.AND,extra,self.t(K.BITVECTOR_SGE,wide,self.bv(0,128)))
            if 'nusw' in flags:
                low=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),scaled)
                extra=self.t(K.AND,extra,self.t(K.EQUAL,scaled,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,64),low)))
            return self._gep_apply(p,scaled,flags,env,extra_ok=extra)
        m=re.fullmatch(r'load ptr, ptr (null|[%@][-\w.$]+), align (\d+)',op)
        if m:
            p_sym,alignment=m.groups();p=self.pointer(p_sym,env)
            ok=self.t(K.AND,self.access(p,8,int(alignment),env),self.read_safe(p,8,env))
            if p.is_single:
                co=self.s.simplify(p.offset)
                if co.isBitVectorValue():
                    key=(p.allocation,int(co.getBitVectorValue(10)))
                    if key in env.get('__ptr_slots__',{}):
                        return env['__ptr_slots__'][key],ok
                    raw_val=self.s.simplify(self.read(p,8,env))
                    if raw_val.isBitVectorValue() and int(raw_val.getBitVectorValue(10))==0:
                        return Pointer(None,self.bv(0)),ok
            raise Unsupported('loading symbolic pointer value requires tracked pointer slot or null-initialized memory')
        m=re.fullmatch(r'load (double|i8|i16|i24|i32|i40|i48|i56|i64|i72|i80|i88|i96|i104|i112|i120|i128), ptr (null|[%@][-\w.$]+), align (\d+)',op)
        if m:
            ty,p,alignment=m.groups();p=self.pointer(p,env);width=8 if ty=='double' else int(ty[1:])//8
            value=self.read(p,width,env)
            return (self.fp(value) if ty=='double' else value),self.t(K.AND,self.access(p,width,int(alignment),env),self.read_safe(p,width,env))
        m=re.fullmatch(r'icmp (eq|ne|ult|ule|ugt|uge) ptr (null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+), (null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+)',op)
        if m:
            pred,a,b=m.groups()
            return self._compare_pointers(pred,self.pointer(a,env),self.pointer(b,env)),self.true
        m=re.fullmatch(r'select i1 ([^,]+), ptr (null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+), ptr (null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+)',op)
        if m:
            cond,a,b=m.groups();pa=self.pointer(a,env);pb=self.pointer(b,env)
            if not self.advanced_memory and not (pa.is_single and pb.is_single and pa.allocation==pb.allocation):
                raise Unsupported('cross-allocation pointer select')
            return self._merge_pointers(self.const('i1',cond,env),pa,pb),self.true
        m=re.fullmatch(r'(?:tail )?call (?:(?:fastcc|coldcc|cc\d+) )?(?:(?:noundef|signext|zeroext|inreg|returned|noalias|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*(i\d+|double|ptr)\s+@([-\w.$\x01]+)\((.*)\)(?: #\d+)?',op)
        if m and not m.group(2).startswith('llvm.'):
            ret_ty,callee_sym,call_args=m.groups()
            return self._invoke_callee_summary(ret_ty,callee_sym,call_args,env)
        return super().instruction(op,env)

def verify_memory(c_ir,r_ir,name,allocations,timeout,out,loop_bound=16,domain='all',callee_summaries=None,subject=None,pointer_map=None,advanced_memory=True):
    import time
    started=time.monotonic()
    e=MemoryEngine(allocations,timeout,loop_bound,callee_summaries=callee_summaries,subject=subject,pointer_map=pointer_map,advanced_memory=advanced_memory);result={'status':'UNKNOWN','allocations':allocations,'pointer_map':e.pointer_map,'loop_visit_bound':loop_bound}
    try:
        c,dc,cm=e.execute(c_ir,name,initialize=True);r,dr,rm=e.execute(r_ir,name)
        result.update(c=cm,rust=rm,input_types=e.input_types,flat_types=e.flat_types,cutoff_paths=len(e.cutoffs),summary_reuses=list(e.summary_reuses))
        pre=e.precondition(domain)
        e.s.push();e.s.assertFormula(pre);feasible=e.s.checkSat();e.s.pop()
        if not feasible.isSat():result['reason']='input contract feasibility not established';return result
        safety=e.t(K.AND,pre,e.t(K.NOT,e.t(K.AND,dc,dr)));e.dump_query(safety,out.parent/'memory-safety.smt2')
        e.s.push();e.s.assertFormula(safety);safe=e.s.checkSat()
        result['memory_safety_query']=str(safe)
        if safe.isSat():result['unsafe_input_bits']=[int(e.s.getValue(x).getBitVectorValue(10)) if x.getSort().isBitVector() else e.s.getValue(x).getBooleanValue() for x in e.inputs]
        e.s.pop()
        if not safe.isUnsat():
            result['reason']='memory/arithmetic safety or bounded termination not established for every declared input';return result
        if c.getSort()!=r.getSort():raise Unsupported('observation type mismatch')
        query=e.t(K.AND,pre,e.t(K.DISTINCT,c,r));e.dump_query(query,out);e.s.assertFormula(query);answer=e.s.checkSat();result['solver_result']=str(answer)
        if answer.isUnsat():result['status']='PROVED_SCOPED'
        elif answer.isSat():
            result.update(status='COUNTEREXAMPLE_MODEL',input_bits=[int(e.s.getValue(x).getBitVectorValue(10)) if x.getSort().isBitVector() else e.s.getValue(x).getBooleanValue() for x in e.inputs],c_result=str(e.s.getValue(c)),rust_result=str(e.s.getValue(r)))
        else:result['reason']='solver unknown'
    except Unsupported as exc:result['reason']=str(exc)
    finally:result['seconds']=round(time.monotonic()-started,4)
    return result
