"""Bounded disjoint allocation semantics with final-memory observations.

No address-to-integer conversion, pointer escape, uninitialized reads, heap
allocation, I/O, global state or unchecked calls. Each path owns a separate
memory snapshot, including bounded temporary stack allocations.
"""
import ctypes
import ctypes.util
import hashlib
import re
import struct
import sys
from dataclasses import dataclass
from cvc5 import Kind as K
try:
    from .verify_ir import Engine, Unsupported, split_args
except ImportError:
    from verify_ir import Engine, Unsupported, split_args

_DEFAULT_RUNE_LOCALE_BYTES = None

def _load_default_rune_locale():
    """Load the exact immutable Darwin POSIX C-locale _DefaultRuneLocale table (3208 bytes)."""
    global _DEFAULT_RUNE_LOCALE_BYTES
    if _DEFAULT_RUNE_LOCALE_BYTES is not None:
        return _DEFAULT_RUNE_LOCALE_BYTES
    if sys.platform != 'darwin':
        _DEFAULT_RUNE_LOCALE_BYTES = b''
        return b''
    try:
        libc_name = ctypes.util.find_library('c') or '/usr/lib/libSystem.B.dylib'
        libc = ctypes.CDLL(libc_name)
        buf = (ctypes.c_uint8 * 3208).in_dll(libc, '_DefaultRuneLocale')
        _DEFAULT_RUNE_LOCALE_BYTES = bytes(buf)
    except Exception:
        _DEFAULT_RUNE_LOCALE_BYTES = b''
    return _DEFAULT_RUNE_LOCALE_BYTES

_PTR_OPERAND_RE = r'(?:null|inttoptr \(i64 \d+ to ptr\)|getelementptr(?: (?:inbounds|nuw|nusw))* \([^)]+\)|[%@][-\w.$]+)'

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
    def __init__(self, allocations, timeout=30000, loop_bound=16, callee_summaries=None, subject=None, pointer_map=None, advanced_memory=True, heap_graph=None, check_no_heap_leak=False, byte_constraints=None):
        super().__init__(timeout)
        self.allocations=allocations; self.initial=[]; self.flat_types=[]
        self.pointer_map=list(pointer_map) if pointer_map is not None else [{'kind': 'allocation', 'allocation': i} for i in range(len(allocations))]
        self.advanced_memory=bool(advanced_memory)
        self.heap_graph=heap_graph
        self.check_no_heap_leak=bool(check_no_heap_leak)
        self.byte_constraints=list(byte_constraints or [])
        self.loop_bound=loop_bound; self.pointer_attrs=[]
        self.lifetime_allocas=set()
        self.callee_summaries=list(callee_summaries or [])
        self.subject=dict(subject or {})
        self.active_language='c'
        self.current_ir=''
        self._call_stack=[]
        self._summary_cache={}
        self._mem_summary_cache={}
        self._const_array_cache={}
        self._const_abv_arrays={}
        self._const_table_decls=[]
        self._const_table_axioms=[]
        self.summary_reuses=[]
        self.safety_checks=[]
    def _byte_constraint_formula(self):
        if not self.byte_constraints:
            return self.true
        checks = []
        for bc in self.byte_constraints:
            aid = int(bc['allocation'])
            if aid < 0 or aid >= len(self.initial):
                raise Unsupported(f'byte constraint references invalid allocation {aid}')
            buf = self.initial[aid]
            kind = bc.get('kind')
            if kind == 'utf8_cstring':
                n=int(bc['payload_length'])
                if not 0<=n<len(buf) or n>4:raise Unsupported('invalid UTF-8 payload length')
                # Prefix DP for well-formed scalar encodings. Disallow embedded NUL,
                # overlong encodings, surrogates and values above U+10FFFF.
                def between(byte,lo,hi):
                    return self.t(K.AND,self.t(K.BITVECTOR_UGE,byte,self.bv(lo,8)),
                                   self.t(K.BITVECTOR_ULE,byte,self.bv(hi,8)))
                cont=(128,191)
                words=(((1,127),),((194,223),cont),((224,224),(160,191),cont),
                       ((225,236),cont,cont),((237,237),(128,159),cont),((238,239),cont,cont),
                       ((240,240),(144,191),cont,cont),((241,243),cont,cont,cont),((244,244),(128,143),cont,cont))
                valid=[self.true]
                for end in range(1,n+1):
                    alts=[]
                    for word in words:
                        start=end-len(word)
                        if start<0:continue
                        alts.append(self.conjunction([valid[start]]+[between(buf[start+k],*pair) for k,pair in enumerate(word)]))
                    valid.append(self.t(K.OR,*alts) if len(alts)>1 else alts[0])
                checks.extend([valid[n],self.t(K.EQUAL,buf[n],self.bv(0,8))])
            elif kind == 'cstring':
                plen = int(bc['payload_length'])
                if plen < 0 or plen >= len(buf):
                    raise Unsupported(f'cstring payload_length {plen} exceeds allocation size {len(buf)}')
                ascii_only = bool(bc.get('ascii_only', False))
                for j in range(plen):
                    checks.append(self.t(K.DISTINCT, buf[j], self.bv(0, 8)))
                    if ascii_only:
                        checks.append(self.t(K.BITVECTOR_ULE, buf[j], self.bv(0x7F, 8)))
                checks.append(self.t(K.EQUAL, buf[plen], self.bv(0, 8)))
                if bc.get('zero_tail', False):
                    for j in range(plen + 1, len(buf)):
                        checks.append(self.t(K.EQUAL, buf[j], self.bv(0, 8)))
            elif kind == 'ascii_bytes':
                plen = int(bc.get('payload_length', len(buf)))
                if plen < 0 or plen > len(buf):
                    raise Unsupported(f'ascii_bytes length {plen} exceeds allocation size {len(buf)}')
                nonzero = bool(bc.get('nonzero', False))
                for j in range(plen):
                    checks.append(self.t(K.BITVECTOR_ULE, buf[j], self.bv(0x7F, 8)))
                    if nonzero:
                        checks.append(self.t(K.DISTINCT, buf[j], self.bv(0, 8)))
            elif kind == 'byte_range':
                start = int(bc.get('start', 0))
                end = int(bc.get('end', len(buf)))
                lo = int(bc.get('min', 0))
                hi = int(bc.get('max', 255))
                if not (0 <= start <= end <= len(buf) and 0 <= lo <= hi <= 255):
                    raise Unsupported('invalid byte_range constraint')
                for j in range(start, end):
                    checks.append(self.t(K.BITVECTOR_UGE, buf[j], self.bv(lo, 8)))
                    checks.append(self.t(K.BITVECTOR_ULE, buf[j], self.bv(hi, 8)))
            elif kind == 'signed_int_range':
                off = int(bc['offset'])
                w = int(bc['width'])
                lo = int(bc['min'])
                hi = int(bc['max'])
                if w not in (1, 2, 4, 8) or off < 0 or off + w > len(buf):
                    raise Unsupported('invalid signed_int_range constraint')
                bits = w * 8
                val = buf[off] if w == 1 else self.t(K.BITVECTOR_CONCAT, *reversed(buf[off:off + w]))
                checks.append(self.t(K.BITVECTOR_SGE, val, self.bv(lo % (1 << bits), bits)))
                checks.append(self.t(K.BITVECTOR_SLE, val, self.bv(hi % (1 << bits), bits)))
            elif kind == 'byte_eq':
                idx = int(bc['index'])
                val = int(bc['value']) & 0xFF
                if not (0 <= idx < len(buf)):
                    raise Unsupported('invalid byte_eq constraint')
                checks.append(self.t(K.EQUAL, buf[idx], self.bv(val, 8)))
            elif kind == 'byte_neq':
                start = int(bc.get('start', 0))
                end = int(bc.get('end', len(buf)))
                val = int(bc['value']) & 0xFF
                if not (0 <= start <= end <= len(buf)):
                    raise Unsupported('invalid byte_neq constraint')
                for j in range(start, end):
                    checks.append(self.t(K.DISTINCT, buf[j], self.bv(val, 8)))
            else:
                raise Unsupported(f'unsupported byte constraint kind: {kind}')
        return self.conjunction(checks)
    def precondition(self, mode):
        base = super().precondition(mode)
        return self.t(K.AND, base, self._byte_constraint_formula())
    def _max_scan_bound(self, p, env, cap=64):
        sizes = [env['__regions__'][aid]['bytes'] for _, aid, _ in p.branches if isinstance(aid, int) and aid < len(env['__regions__'])]
        return min(max(sizes, default=0), cap)
    def _remaining_bytes(self, p, env, cap=64):
        best = 0
        for _, aid, off in p.branches:
            if isinstance(aid, int) and aid < len(env['__regions__']):
                reg_b = env['__regions__'][aid]['bytes']
                off_c = self.s.simplify(off)
                if off_c.isBitVectorValue():
                    ov = int(off_c.getBitVectorValue(10))
                    rem = reg_b - ov if ov < reg_b else 0
                else:
                    rem = reg_b
                if rem > best:
                    best = rem
        return min(best, cap)
    def _term_const_upper_bound(self, term, cap=64):
        """Return a fast syntactic upper bound <= cap for a 64-bit BV length term (safety still checks len <= bound)."""
        t = self.s.simplify(term)
        if t.isBitVectorValue():
            return min(int(t.getBitVectorValue(10)), cap)
        k = t.getKind()
        if k == K.BITVECTOR_AND:
            for ch in t:
                if ch.isBitVectorValue():
                    return min(int(ch.getBitVectorValue(10)), cap)
        elif k == K.BITVECTOR_UREM and t.getNumChildren() == 2 and t[1].isBitVectorValue():
            d = int(t[1].getBitVectorValue(10))
            if d > 0:
                return min(d - 1, cap)
        elif k == K.ITE and t.getNumChildren() == 3:
            b1 = self._term_const_upper_bound(t[1], cap)
            b2 = self._term_const_upper_bound(t[2], cap)
            if t[1].isBitVectorValue() or t[2].isBitVectorValue():
                cond = t[0]
                ck = cond.getKind()
                if t[2].isBitVectorValue() and ck in (K.BITVECTOR_ULT, K.BITVECTOR_ULE) and cond[0] == t[1] and cond[1] == t[2]:
                    return min(int(t[2].getBitVectorValue(10)), cap)
                if t[1].isBitVectorValue() and ck in (K.BITVECTOR_UGT, K.BITVECTOR_UGE) and cond[0] == t[2] and cond[1] == t[1]:
                    return min(int(t[1].getBitVectorValue(10)), cap)
                if t[1].isBitVectorValue() and ck in (K.BITVECTOR_ULT, K.BITVECTOR_ULE) and cond[1] == t[2] and cond[0] == t[1]:
                    return min(int(t[1].getBitVectorValue(10)), cap)
                if t[2].isBitVectorValue() and ck in (K.BITVECTOR_UGT, K.BITVECTOR_UGE) and cond[1] == t[1] and cond[0] == t[2]:
                    return min(int(t[2].getBitVectorValue(10)), cap)
            return min(max(b1, b2), cap)
        elif k == K.BITVECTOR_ZERO_EXTEND and t.getNumChildren() == 1:
            return self._term_const_upper_bound(t[0], cap)
        return cap
    def _c_string_builtin(self, ret_ty, symbol, call_args, env):
        # SOH is LLVM's no-mangle marker. Never strip arbitrary leading
        # underscores (e.g. _strlen is not strlen and __memcpy_chk has two).
        clean = symbol.removeprefix('\x01')
        if clean in ('__tolower','__toupper'):
            # Darwin's ctype inline wrappers can lower to these declarations.
            # Do not guess from the name on another target or for a definition.
            if (not re.search(r'^target triple = "(?:arm64|x86_64)-apple-macosx',self.current_ir,re.M)
                    or not re.search(r'^declare i32 @'+clean+r'\(i32(?: noundef)?\)',self.current_ir,re.M)
                    or re.search(r'^define [^\n]*@'+clean+r'\(',self.current_ir,re.M)):
                return None
            clean=clean[2:]
        if clean not in {
            'strlen', 'strnlen', 'strcmp', 'strncmp', 'memcmp', 'bcmp',
            'strchr', 'strrchr', 'memchr', 'strcspn', 'strspn', 'strtol',
            'strcpy', 'strncpy', '__strcpy_chk', '__strncpy_chk',
            '__memcpy_chk', '__memmove_chk', '__memset_chk',
            'tolower', 'toupper', '__maskrune', 'maskrune',
            'isspace', 'isdigit', 'isxdigit', 'isalpha', 'isalnum',
            'islower', 'isupper', 'isprint', 'ispunct', 'iscntrl', 'isblank', 'isgraph', 'isascii',
        }:
            return None
        if re.search(r'^define\s+[^\n]*@'+re.escape(symbol)+r'\(',self.current_ir,re.M):
            return None  # A user implementation takes precedence over the external model.
        args = split_args(call_args) if call_args.strip() else []
        def parse_arg(arg):
            m_p = re.fullmatch(r'ptr\s+(?:(?:noundef|nonnull|nocapture|noalias|readonly|writeonly|writable|nofree|captures\([^)]*\)|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\))\s+)*(' + _PTR_OPERAND_RE + r')', arg.strip())
            if m_p:
                return 'ptr', self.pointer(m_p.group(1), env)
            m_i = re.fullmatch(r'(i\d+)\s+(?:(?:noundef|signext|zeroext|inreg|range\([^)]*\))\s+)*(.+)', arg.strip())
            if m_i:
                return m_i.group(1), self.const(m_i.group(1), m_i.group(2), env)
            raise Unsupported(f'unsupported C builtin argument for @{clean}: {arg}')
        if clean == 'strlen' and ret_ty == 'i64' and len(args) == 1:
            ty0, p = parse_arg(args[0])
            if ty0 != 'ptr':
                raise Unsupported('strlen expects ptr')
            bound = self._max_scan_bound(p, env, cap=64)
            if bound <= 0:
                ok = self.access(p, 1, 1, env)
                return self.bv(0, 64), ok
            still = self.true
            length_val = self.bv(0, 64)
            ok = self.true
            for k in range(bound):
                pk = self._offset_pointer(p, self.bv(k, 64))
                step_ok = self.t(K.AND, self.access(pk, 1, 1, env), self.read_safe(pk, 1, env))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, still, step_ok))
                b = self.read(pk, 1, env)
                is_zero = self.t(K.EQUAL, b, self.bv(0, 8))
                length_val = self.t(K.ITE, self.t(K.AND, still, is_zero), self.bv(k, 64), length_val)
                still = self.t(K.AND, still, self.t(K.NOT, is_zero))
            ok = self.t(K.AND, ok, self._record_safety('out_of_bounds', f'strlen did not find NUL terminator within {bound} bytes', self.t(K.NOT, still)))
            return length_val, ok
        if clean in {'memcmp', 'bcmp'} and ret_ty == 'i32' and len(args) == 3:
            ty0, pa = parse_arg(args[0]); ty1, pb = parse_arg(args[1]); ty2, n_term = parse_arg(args[2])
            if ty0 != 'ptr' or ty1 != 'ptr' or ty2 not in {'i32', 'i64'}:
                raise Unsupported(f'{clean} signature mismatch')
            n64 = n_term if ty2 == 'i64' else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 32), n_term)
            bound = min(max(self._max_scan_bound(pa, env, 64), self._max_scan_bound(pb, env, 64)), 64)
            ok = self._record_safety('out_of_bounds', f'{clean} length exceeds bounded allocation limit {bound}', self.t(K.BITVECTOR_ULE, n64, self.bv(bound, 64)))
            still = self.true
            diff_val = self.bv(0, 32)
            for k in range(bound):
                in_len = self.t(K.BITVECTOR_ULT, self.bv(k, 64), n64)
                active = self.t(K.AND, still, in_len)
                pka = self._offset_pointer(pa, self.bv(k, 64))
                pkb = self._offset_pointer(pb, self.bv(k, 64))
                step_ok = self.t(K.AND, self.access(pka, 1, 1, env), self.read_safe(pka, 1, env), self.access(pkb, 1, 1, env), self.read_safe(pkb, 1, env))
                # memcmp/bcmp require *both* complete ranges even if an earlier byte differs.
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, in_len, step_ok))
                ba = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 24), self.read(pka, 1, env))
                bb = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 24), self.read(pkb, 1, env))
                neq = self.t(K.DISTINCT, ba, bb)
                diff_val = self.t(K.ITE, self.t(K.AND, active, neq), self.t(K.BITVECTOR_SUB, ba, bb), diff_val)
                still = self.t(K.AND, still, self.t(K.IMPLIES, in_len, self.t(K.NOT, neq)))
            return diff_val, ok
        if clean in {'strcmp', 'strncmp'} and ret_ty == 'i32' and len(args) == (2 if clean == 'strcmp' else 3):
            ty0, pa = parse_arg(args[0]); ty1, pb = parse_arg(args[1])
            if ty0 != 'ptr' or ty1 != 'ptr':
                raise Unsupported(f'{clean} signature mismatch')
            bound = min(max(self._max_scan_bound(pa, env, 64), self._max_scan_bound(pb, env, 64)), 64)
            if clean == 'strncmp':
                ty2, n_term = parse_arg(args[2])
                n64 = n_term if ty2 == 'i64' else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 32), n_term)
                ok = self.true
            else:
                n64 = self.bv(bound, 64)
                ok = self.true
            still = self.true
            diff_val = self.bv(0, 32)
            for k in range(bound):
                in_len = self.t(K.BITVECTOR_ULT, self.bv(k, 64), n64)
                active = self.t(K.AND, still, in_len)
                pka = self._offset_pointer(pa, self.bv(k, 64))
                pkb = self._offset_pointer(pb, self.bv(k, 64))
                step_ok = self.t(K.AND, self.access(pka, 1, 1, env), self.read_safe(pka, 1, env), self.access(pkb, 1, 1, env), self.read_safe(pkb, 1, env))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, active, step_ok))
                ba8 = self.read(pka, 1, env); bb8 = self.read(pkb, 1, env)
                ba = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 24), ba8)
                bb = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 24), bb8)
                stop = self.t(K.OR, self.t(K.DISTINCT, ba8, bb8), self.t(K.EQUAL, ba8, self.bv(0, 8)))
                diff_val = self.t(K.ITE, self.t(K.AND, active, stop), self.t(K.BITVECTOR_SUB, ba, bb), diff_val)
                still = self.t(K.AND, still, self.t(K.IMPLIES, in_len, self.t(K.NOT, stop)))
            if clean == 'strcmp':
                ok = self.t(K.AND, ok, self._record_safety('out_of_bounds', f'strcmp did not terminate within {bound} bytes', self.t(K.NOT, still)))
            else:
                exceeded = self.t(K.AND, still, self.t(K.BITVECTOR_UGT, n64, self.bv(bound, 64)))
                ok = self.t(K.AND, ok, self._record_safety('out_of_bounds', f'strncmp did not terminate within {bound} bytes', self.t(K.NOT, exceeded)))
            return diff_val, ok
        if clean == 'strchr' and ret_ty == 'ptr' and len(args) == 2:
            ty0, p = parse_arg(args[0]); ty1, ch_term = parse_arg(args[1])
            if ty0 != 'ptr' or ty1 != 'i32':
                raise Unsupported('strchr signature mismatch')
            target_b = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, 7, 0), ch_term)
            bound = self._max_scan_bound(p, env, 64)
            still = self.true
            found_ptr = Pointer(None, self.bv(0))
            ok = self.true
            for k in range(bound):
                pk = self._offset_pointer(p, self.bv(k, 64))
                step_ok = self.t(K.AND, self.access(pk, 1, 1, env), self.read_safe(pk, 1, env))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, still, step_ok))
                b = self.read(pk, 1, env)
                hit = self.t(K.EQUAL, b, target_b)
                is_nul = self.t(K.EQUAL, b, self.bv(0, 8))
                found_ptr = self._merge_pointers(self.t(K.AND, still, hit), pk, found_ptr)
                still = self.t(K.AND, still, self.t(K.NOT, self.t(K.OR, hit, is_nul)))
            ok = self.t(K.AND, ok, self._record_safety('out_of_bounds', f'strchr did not find NUL terminator within {bound} bytes', self.t(K.NOT, still)))
            return found_ptr, ok
        if clean == 'memchr' and ret_ty == 'ptr' and len(args) == 3:
            ty0, p = parse_arg(args[0]); ty1, ch_term = parse_arg(args[1]); ty2, n_term = parse_arg(args[2])
            if ty0 != 'ptr' or ty1 != 'i32' or ty2 not in {'i32', 'i64'}:
                raise Unsupported('memchr signature mismatch')
            target_b = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, 7, 0), ch_term)
            n64 = n_term if ty2 == 'i64' else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 32), n_term)
            bound = self._max_scan_bound(p, env, 64)
            ok = self._record_safety('out_of_bounds', f'memchr length exceeds allocation size {bound}', self.t(K.BITVECTOR_ULE, n64, self.bv(bound, 64)))
            still = self.true
            found_ptr = Pointer(None, self.bv(0))
            for k in range(bound):
                in_len = self.t(K.BITVECTOR_ULT, self.bv(k, 64), n64)
                active = self.t(K.AND, still, in_len)
                pk = self._offset_pointer(p, self.bv(k, 64))
                step_ok = self.t(K.AND, self.access(pk, 1, 1, env), self.read_safe(pk, 1, env))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, active, step_ok))
                b = self.read(pk, 1, env)
                hit = self.t(K.EQUAL, b, target_b)
                found_ptr = self._merge_pointers(self.t(K.AND, active, hit), pk, found_ptr)
                still = self.t(K.AND, still, self.t(K.IMPLIES, in_len, self.t(K.NOT, hit)))
            return found_ptr, ok
        if clean in {'__maskrune', 'maskrune'} and ret_ty == 'i32' and len(args) == 2:
            ty0, ch_term = parse_arg(args[0]); ty1, f_term = parse_arg(args[1])
            if ty0 != 'i32' or ty1 not in {'i32', 'i64'}:
                raise Unsupported('__maskrune signature mismatch')
            # ISO C11 §7.4p1: ctype argument must be EOF (-1) or representable as unsigned char (0..255).
            valid_c = self.t(K.OR, self.t(K.EQUAL, ch_term, self.bv(-1, 32)), self.t(K.AND, self.t(K.BITVECTOR_SGE, ch_term, self.bv(0, 32)), self.t(K.BITVECTOR_SLE, ch_term, self.bv(255, 32))))
            ok = self._record_safety('invalid_ctype_arg', '__maskrune requires EOF (-1) or unsigned char 0..255 (ISO C11 7.4p1)', valid_c)
            f32 = f_term if ty1 == 'i32' else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, 31, 0), f_term)
            # Under ISO C "C"/POSIX locale, 128..255 and -1 have runetype mask 0; 0..127 read _DefaultRuneLocale.__runetype[c].
            rune_bytes = _load_default_rune_locale()
            if rune_bytes:
                is_ascii = self.t(K.AND, self.t(K.BITVECTOR_SGE, ch_term, self.bv(0, 32)), self.t(K.BITVECTOR_SLE, ch_term, self.bv(127, 32)))
                if self.s.simplify(is_ascii) == self.false:
                    return self.bv(0, 32), ok
                val_to_chars = {}
                for ci in range(128):
                    rv = int.from_bytes(rune_bytes[60 + ci * 4:64 + ci * 4], 'little')
                    if rv != 0:
                        val_to_chars.setdefault(rv, []).append(ci)
                lookup = self.bv(0, 32)
                for rv, chars in sorted(val_to_chars.items()):
                    cond = self.disjunction([self.t(K.EQUAL, ch_term, self.bv(ci, 32)) for ci in chars])
                    lookup = self.t(K.ITE, cond, self.bv(rv, 32), lookup)
                masked = self.t(K.BITVECTOR_AND, lookup, f32)
                return self.t(K.ITE, is_ascii, masked, self.bv(0, 32)), ok
            # Non-Darwin fallback: still sound for 128..255 -> 0 under C locale
            return self.bv(0, 32), ok
        if clean in {'tolower', 'toupper'} and ret_ty == 'i32' and len(args) == 1:
            ty0, ch_term = parse_arg(args[0])
            if ty0 != 'i32':
                raise Unsupported(f'{clean} signature mismatch')
            # Sound ASCII-only domain guard: C tolower/toupper is locale-dependent above 127 or < 0 (except EOF=-1)
            is_ascii = self.t(K.AND, self.t(K.BITVECTOR_SGE, ch_term, self.bv(0, 32)), self.t(K.BITVECTOR_SLE, ch_term, self.bv(127, 32)))
            ok = self._record_safety('locale_dependent_char_op', f'{clean} requires ASCII 0..127 input for locale-independent proof', is_ascii)
            if clean == 'tolower':
                in_rng = self.t(K.AND, self.t(K.BITVECTOR_SGE, ch_term, self.bv(ord('A'), 32)), self.t(K.BITVECTOR_SLE, ch_term, self.bv(ord('Z'), 32)))
                res = self.t(K.ITE, in_rng, self.t(K.BITVECTOR_ADD, ch_term, self.bv(32, 32)), ch_term)
            else:
                in_rng = self.t(K.AND, self.t(K.BITVECTOR_SGE, ch_term, self.bv(ord('a'), 32)), self.t(K.BITVECTOR_SLE, ch_term, self.bv(ord('z'), 32)))
                res = self.t(K.ITE, in_rng, self.t(K.BITVECTOR_SUB, ch_term, self.bv(32, 32)), ch_term)
            return res, ok
        if clean in {'isspace', 'isdigit', 'isxdigit', 'isalpha', 'isalnum', 'islower', 'isupper', 'isprint', 'ispunct', 'iscntrl', 'isblank', 'isgraph', 'isascii'} and ret_ty == 'i32' and len(args) == 1:
            ty0, ch_term = parse_arg(args[0])
            if ty0 != 'i32':
                raise Unsupported(f'{clean} signature mismatch')
            if clean == 'isascii':
                cond = self.t(K.EQUAL, self.t(K.BITVECTOR_AND, ch_term, self.bv(~0x7F, 32)), self.bv(0, 32))
                return self.t(K.ITE, cond, self.bv(1, 32), self.bv(0, 32)), self.true
            # Sound POSIX C-locale domain guard: valid unsigned char [0..255] or EOF (-1)
            valid_c = self.t(K.OR, self.t(K.EQUAL, ch_term, self.bv(-1, 32)), self.t(K.AND, self.t(K.BITVECTOR_SGE, ch_term, self.bv(0, 32)), self.t(K.BITVECTOR_SLE, ch_term, self.bv(255, 32))))
            ok = self._record_safety('invalid_ctype_arg', f'{clean} requires EOF (-1) or unsigned char 0..255', valid_c)
            def rng(lo, hi):
                return self.t(K.AND, self.t(K.BITVECTOR_SGE, ch_term, self.bv(lo, 32)), self.t(K.BITVECTOR_SLE, ch_term, self.bv(hi, 32)))
            def eqs(vals):
                return self.disjunction([self.t(K.EQUAL, ch_term, self.bv(v, 32)) for v in vals])
            if clean == 'isspace':
                cond = eqs([0x20, 0x09, 0x0A, 0x0B, 0x0C, 0x0D])
            elif clean == 'isblank':
                cond = eqs([0x20, 0x09])
            elif clean == 'isdigit':
                cond = rng(ord('0'), ord('9'))
            elif clean == 'islower':
                cond = rng(ord('a'), ord('z'))
            elif clean == 'isupper':
                cond = rng(ord('A'), ord('Z'))
            elif clean == 'isalpha':
                cond = self.t(K.OR, rng(ord('a'), ord('z')), rng(ord('A'), ord('Z')))
            elif clean == 'isalnum':
                cond = self.t(K.OR, rng(ord('0'), ord('9')), rng(ord('a'), ord('z')), rng(ord('A'), ord('Z')))
            elif clean == 'isxdigit':
                cond = self.t(K.OR, rng(ord('0'), ord('9')), rng(ord('a'), ord('f')), rng(ord('A'), ord('F')))
            elif clean == 'isprint':
                cond = rng(0x20, 0x7E)
            elif clean == 'isgraph':
                cond = rng(0x21, 0x7E)
            elif clean == 'iscntrl':
                cond = self.t(K.OR, rng(0x00, 0x1F), self.t(K.EQUAL, ch_term, self.bv(0x7F, 32)))
            else:  # ispunct
                cond = self.t(K.AND, rng(0x21, 0x7E), self.t(K.NOT, self.t(K.OR, rng(ord('0'), ord('9')), rng(ord('a'), ord('z')), rng(ord('A'), ord('Z')))))
            return self.t(K.ITE, cond, self.bv(1, 32), self.bv(0, 32)), ok
        if clean == 'strnlen' and ret_ty == 'i64' and len(args) == 2:
            ty0, p = parse_arg(args[0]); ty1, max_t = parse_arg(args[1])
            if ty0 != 'ptr' or ty1 not in {'i32', 'i64'}:
                raise Unsupported('strnlen signature mismatch')
            n64 = max_t if ty1 == 'i64' else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 32), max_t)
            bound = min(self._max_scan_bound(p, env, cap=64), self._term_const_upper_bound(n64, cap=64))
            still = self.true; length_val = n64; ok = self.true
            for k in range(bound):
                in_len = self.t(K.BITVECTOR_ULT, self.bv(k, 64), n64)
                active = self.t(K.AND, still, in_len)
                pk = self._offset_pointer(p, self.bv(k, 64))
                step_ok = self.t(K.AND, self.access(pk, 1, 1, env), self.read_safe(pk, 1, env))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, active, step_ok))
                b = self.read(pk, 1, env)
                is_zero = self.t(K.EQUAL, b, self.bv(0, 8))
                length_val = self.t(K.ITE, self.t(K.AND, active, is_zero), self.bv(k, 64), length_val)
                still = self.t(K.AND, still, self.t(K.IMPLIES, in_len, self.t(K.NOT, is_zero)))
            exceeded = self.t(K.AND, still, self.t(K.BITVECTOR_UGT, n64, self.bv(bound, 64)))
            ok = self.t(K.AND, ok, self._record_safety('out_of_bounds', f'strnlen exceeded allocation bound {bound}', self.t(K.NOT, exceeded)))
            return length_val, ok
        if clean == 'strrchr' and ret_ty == 'ptr' and len(args) == 2:
            ty0, p = parse_arg(args[0]); ty1, ch_term = parse_arg(args[1])
            if ty0 != 'ptr' or ty1 != 'i32':
                raise Unsupported('strrchr signature mismatch')
            target_b = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, 7, 0), ch_term)
            bound = self._max_scan_bound(p, env, cap=64)
            still = self.true; found_ptr = Pointer(None, self.bv(0)); ok = self.true
            for k in range(bound):
                pk = self._offset_pointer(p, self.bv(k, 64))
                step_ok = self.t(K.AND, self.access(pk, 1, 1, env), self.read_safe(pk, 1, env))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, still, step_ok))
                b = self.read(pk, 1, env)
                hit = self.t(K.EQUAL, b, target_b)
                is_nul = self.t(K.EQUAL, b, self.bv(0, 8))
                found_ptr = self._merge_pointers(self.t(K.AND, still, hit), pk, found_ptr)
                still = self.t(K.AND, still, self.t(K.NOT, is_nul))
            ok = self.t(K.AND, ok, self._record_safety('out_of_bounds', f'strrchr did not find NUL terminator within {bound} bytes', self.t(K.NOT, still)))
            return found_ptr, ok
        if clean in {'strcspn', 'strspn'} and ret_ty == 'i64' and len(args) == 2:
            ty0, ps = parse_arg(args[0]); ty1, pset = parse_arg(args[1])
            if ty0 != 'ptr' or ty1 != 'ptr':
                raise Unsupported(f'{clean} signature mismatch')
            bs = self._max_scan_bound(ps, env, cap=32)
            bset = self._max_scan_bound(pset, env, cap=32)
            ok = self.true
            # Read set characters up to NUL
            set_bytes = []; set_active = []; st_set = self.true
            for j in range(bset):
                pj = self._offset_pointer(pset, self.bv(j, 64))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, st_set, self.t(K.AND, self.access(pj, 1, 1, env), self.read_safe(pj, 1, env))))
                bj = self.read(pj, 1, env)
                is_z = self.t(K.EQUAL, bj, self.bv(0, 8))
                set_bytes.append(bj)
                set_active.append(self.t(K.AND, st_set, self.t(K.NOT, is_z)))
                st_set = self.t(K.AND, st_set, self.t(K.NOT, is_z))
            ok = self.t(K.AND, ok, self._record_safety('out_of_bounds', f'{clean} set string unterminated within {bset} bytes', self.t(K.NOT, st_set)))
            still = self.true; res_len = self.bv(0, 64)
            for k in range(bs):
                pk = self._offset_pointer(ps, self.bv(k, 64))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, still, self.t(K.AND, self.access(pk, 1, 1, env), self.read_safe(pk, 1, env))))
                bk = self.read(pk, 1, env)
                is_z = self.t(K.EQUAL, bk, self.bv(0, 8))
                in_set = self.disjunction([self.t(K.AND, sa, self.t(K.EQUAL, bk, sb)) for sa, sb in zip(set_active, set_bytes)]) if set_bytes else self.false
                stop = self.t(K.OR, is_z, in_set if clean == 'strcspn' else self.t(K.NOT, in_set))
                res_len = self.t(K.ITE, self.t(K.AND, still, stop), self.bv(k, 64), res_len)
                still = self.t(K.AND, still, self.t(K.NOT, stop))
            ok = self.t(K.AND, ok, self._record_safety('out_of_bounds', f'{clean} did not terminate within {bs} bytes', self.t(K.NOT, still)))
            return res_len, ok
        if clean == 'strtol' and ret_ty == 'i64' and len(args) == 3:
            ty0, ps = parse_arg(args[0]); ty1, pend = parse_arg(args[1]); ty2, base_t = parse_arg(args[2])
            if ty0 != 'ptr' or ty1 != 'ptr' or ty2 != 'i32':
                raise Unsupported('strtol signature mismatch')
            base_c = self.s.simplify(base_t)
            if not base_c.isBitVectorValue() or int(base_c.getBitVectorValue(10)) != 10:
                raise Unsupported('strtol currently models constant base 10 only')
            bound = self._max_scan_bound(ps, env, cap=12)
            ok = self.true
            # Step 1: skip leading ASCII whitespace
            skipping = self.true
            start_idx = self.bv(0, 64)
            bytes_s = []
            for k in range(bound):
                pk = self._offset_pointer(ps, self.bv(k, 64))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, skipping, self.t(K.AND, self.access(pk, 1, 1, env), self.read_safe(pk, 1, env))))
                bk = self.read(pk, 1, env)
                bytes_s.append(bk)
                is_sp = self.disjunction([self.t(K.EQUAL, bk, self.bv(v, 8)) for v in (0x20, 0x09, 0x0A, 0x0B, 0x0C, 0x0D)])
                start_idx = self.t(K.ITE, self.t(K.AND, skipping, self.t(K.NOT, is_sp)), self.bv(k, 64), start_idx)
                skipping = self.t(K.AND, skipping, is_sp)
            # Step 2: optional '+' or '-' sign at start_idx
            def byte_at(idx_t):
                acc_b = self.bv(0, 8)
                for k in reversed(range(bound)):
                    acc_b = self.t(K.ITE, self.t(K.EQUAL, idx_t, self.bv(k, 64)), bytes_s[k], acc_b)
                return acc_b
            b0 = byte_at(start_idx)
            is_minus = self.t(K.AND, self.t(K.NOT, skipping), self.t(K.EQUAL, b0, self.bv(ord('-'), 8)))
            is_plus = self.t(K.AND, self.t(K.NOT, skipping), self.t(K.EQUAL, b0, self.bv(ord('+'), 8)))
            has_sign = self.t(K.OR, is_minus, is_plus)
            dig_start = self.t(K.ITE, has_sign, self.t(K.BITVECTOR_ADD, start_idx, self.bv(1, 64)), start_idx)
            # Step 3: parse decimal digits up to bound (at most 12 digits, never overflows i64!)
            parsing = self.t(K.NOT, skipping)
            any_digit = self.false
            val = self.bv(0, 64)
            cur_idx = dig_start
            for step_i in range(bound):
                in_b = self.t(K.BITVECTOR_ULT, cur_idx, self.bv(bound, 64))
                active = self.t(K.AND, parsing, in_b)
                pk = self._offset_pointer(ps, cur_idx)
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, active, self.t(K.AND, self.access(pk, 1, 1, env), self.read_safe(pk, 1, env))))
                bk = byte_at(cur_idx)
                is_dig = self.t(K.AND, self.t(K.BITVECTOR_UGE, bk, self.bv(ord('0'), 8)), self.t(K.BITVECTOR_ULE, bk, self.bv(ord('9'), 8)))
                take = self.t(K.AND, active, is_dig)
                d64 = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 56), self.t(K.BITVECTOR_SUB, bk, self.bv(ord('0'), 8)))
                next_val = self.t(K.BITVECTOR_ADD, self.t(K.BITVECTOR_MULT, val, self.bv(10, 64)), d64)
                val = self.t(K.ITE, take, next_val, val)
                any_digit = self.t(K.OR, any_digit, take)
                cur_idx = self.t(K.ITE, take, self.t(K.BITVECTOR_ADD, cur_idx, self.bv(1, 64)), cur_idx)
                parsing = self.t(K.AND, parsing, take)
            # If digits hit end of allocation without encountering non-digit/NUL, fail closed!
            ok = self.t(K.AND, ok, self._record_safety('out_of_bounds', f'strtol did not reach terminator within {bound} bytes', self.t(K.NOT, parsing)))
            signed_val = self.t(K.ITE, is_minus, self.t(K.BITVECTOR_NEG, val), val)
            final_val = self.t(K.ITE, any_digit, signed_val, self.bv(0, 64))
            # Store endptr if non-null: ps + cur_idx if any_digit else ps
            if not pend.is_null_const:
                end_off = self.t(K.ITE, any_digit, cur_idx, self.bv(0, 64))
                end_p = self._offset_pointer(ps, end_off)
                ok = self.t(K.AND, ok, self.access(pend, 8, 8, env), self.write(pend, self.bv(0x1000, 64), 8, env))
                if pend.is_single:
                    co = self.s.simplify(pend.offset)
                    if co.isBitVectorValue():
                        env.setdefault('__ptr_slots__', {})[(pend.allocation, int(co.getBitVectorValue(10)))] = end_p
                else:
                    raise Unsupported('strtol endptr requires concrete pointer slot')
            return final_val, ok
        if clean in {'strcpy', '__strcpy_chk'} and ret_ty == 'ptr' and len(args) in (2, 3):
            ty0, pd = parse_arg(args[0]); ty1, ps = parse_arg(args[1])
            if ty0 != 'ptr' or ty1 != 'ptr':
                raise Unsupported(f'{clean} signature mismatch')
            bos = parse_arg(args[2])[1] if len(args) == 3 else None
            bound = min(self._max_scan_bound(ps, env, cap=64), self._max_scan_bound(pd, env, cap=64))
            still = self.true; ok = self.true
            for k in range(bound):
                pk_s = self._offset_pointer(ps, self.bv(k, 64))
                pk_d = self._offset_pointer(pd, self.bv(k, 64))
                step_r = self.t(K.AND, self.access(pk_s, 1, 1, env), self.read_safe(pk_s, 1, env))
                step_w = self.access(pk_d, 1, 1, env)
                if bos is not None:
                    step_w = self.t(K.AND, step_w, self.t(K.BITVECTOR_ULT, self.bv(k, 64), bos))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, still, self.t(K.AND, step_r, step_w)))
                b = self.read(pk_s, 1, env)
                old_d = self.read(pk_d, 1, env); old_i = self.read_init(pk_d, env)
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, still, self.write(pk_d, self.t(K.ITE, still, b, old_d), 1, env, init_flag=self.t(K.ITE, still, self.true, old_i))))
                still = self.t(K.AND, still, self.t(K.DISTINCT, b, self.bv(0, 8)))
            ok = self.t(K.AND, ok, self._record_safety('out_of_bounds', f'{clean} did not terminate within {bound} bytes', self.t(K.NOT, still)))
            return pd, ok
        if clean in {'__memcpy_chk', '__memmove_chk'} and ret_ty == 'ptr' and len(args) == 4:
            ty0, pd = parse_arg(args[0]); ty1, ps = parse_arg(args[1]); ty2, n_t = parse_arg(args[2]); ty3, bos_t = parse_arg(args[3])
            if ty0 != 'ptr' or ty1 != 'ptr':
                raise Unsupported(f'{clean} signature mismatch')
            n64 = n_t if ty2 == 'i64' else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 32), n_t)
            bos64 = bos_t if ty3 == 'i64' else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 32), bos_t)
            bound = self._max_scan_bound(pd, env, cap=64)
            ok = self._record_safety('out_of_bounds', f'{clean} length exceeds bound or object size', self.t(K.AND, self.t(K.BITVECTOR_ULE, n64, self.bv(bound, 64)), self.t(K.BITVECTOR_ULE, n64, bos64)))
            vals = []; inits = []
            for j in range(bound):
                in_l = self.t(K.BITVECTOR_ULT, self.bv(j, 64), n64)
                sp = self._offset_pointer(ps, self.bv(j, 64))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, in_l, self.access(sp, 1, 1, env)))
                vals.append(self.read(sp, 1, env)); inits.append(self.read_init(sp, env))
            for j in range(bound):
                in_l = self.t(K.BITVECTOR_ULT, self.bv(j, 64), n64)
                dp = self._offset_pointer(pd, self.bv(j, 64))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, in_l, self.access(dp, 1, 1, env)))
                old_v = self.read(dp, 1, env); old_i = self.read_init(dp, env)
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, in_l, self.write(dp, self.t(K.ITE, in_l, vals[j], old_v), 1, env, init_flag=self.t(K.ITE, in_l, inits[j], old_i))))
            return pd, ok
        if clean == '__memset_chk' and ret_ty == 'ptr' and len(args) == 4:
            ty0, pd = parse_arg(args[0]); ty1, ch_t = parse_arg(args[1]); ty2, n_t = parse_arg(args[2]); ty3, bos_t = parse_arg(args[3])
            if ty0 != 'ptr':
                raise Unsupported('__memset_chk signature mismatch')
            fill_b = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, 7, 0), ch_t) if ty1 != 'i8' else ch_t
            n64 = n_t if ty2 == 'i64' else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 32), n_t)
            bos64 = bos_t if ty3 == 'i64' else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND, 32), bos_t)
            bound = self._max_scan_bound(pd, env, cap=64)
            ok = self._record_safety('out_of_bounds', f'__memset_chk length exceeds bound or object size', self.t(K.AND, self.t(K.BITVECTOR_ULE, n64, self.bv(bound, 64)), self.t(K.BITVECTOR_ULE, n64, bos64)))
            for j in range(bound):
                in_l = self.t(K.BITVECTOR_ULT, self.bv(j, 64), n64)
                dp = self._offset_pointer(pd, self.bv(j, 64))
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, in_l, self.access(dp, 1, 1, env)))
                old_v = self.read(dp, 1, env); old_i = self.read_init(dp, env)
                ok = self.t(K.AND, ok, self.t(K.IMPLIES, in_l, self.write(dp, self.t(K.ITE, in_l, fill_b, old_v), 1, env, init_flag=self.t(K.ITE, in_l, self.true, old_i))))
            return pd, ok
        return None
    def _force_np(self, np_term, context='use of uninitialized/poison value'):
        if np_term == self.true:
            return self.true
        return self._record_safety('uninitialized_read', context, np_term)

    def _record_safety(self, kind, detail, guard):
        obligation = self.t(K.IMPLIES, self._current_path, guard)
        if obligation != self.true and len(self.safety_checks) < 2048:
            self.safety_checks.append((self.active_language, kind, detail, obligation))
        return guard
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
        if self.advanced_memory and ('drop_glue' in clean or 'drop_in_place' in clean):
            if re.search(r'^define [^\n]*@' + re.escape(symbol) + r'\(', self.current_ir, re.M):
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
        rec_count = self._call_stack.count(symbol)
        max_rec = min(self.loop_bound, 6) if self.advanced_memory and (self._is_subject_symbol(symbol) or 'drop_glue' in symbol or 'drop_in_place' in symbol) else 0
        if rec_count > max_rec:
            if max_rec > 0:
                # Sound bounded recursion cutoff: memory-safety.smt2 MUST prove this cutoff path is unreachable!
                self.cutoffs.append(self._current_path)
                self._record_safety('loop_bound_cutoff', f'recursive call @{symbol} exceeded recursion depth bound {max_rec}', self.t(K.NOT, self._current_path))
                if ret_ty == 'void':
                    return None, self.false
                if ret_ty == 'ptr':
                    return Pointer(None, self.bv(0)), self.false
                return (self.fp(self.bv(0, 64)) if ret_ty == 'double' else self.bv(0, int(ret_ty[1:]))), self.false
            raise Unsupported(f'recursive or deep local call unsupported: @{symbol}')
        if len(self._call_stack) >= 10:
            raise Unsupported(f'recursive or deep local call unsupported: @{symbol}')
        match = re.search(r'^define [^\n]*@' + re.escape(symbol) + r'\(([^\n]*)\)[^\n]*\{\n(.*?)^\}', self.current_ir, re.M | re.S)
        if not match:
            raise Unsupported(f'local definition not found for @{symbol}')
        param_specs = split_args(match.group(1)) if match.group(1).strip() else []
        if len(param_specs) != len(call_vals):
            raise Unsupported(f'call arity mismatch for @{symbol}: got {len(call_vals)}, expected {len(param_specs)}')
        base_env = self.copy_state({k: v for k, v in caller_env.items() if k.startswith('__') or k.startswith('@')})
        base_env['__ptr_int_syms__'] = {}
        numeric = []
        for arg, val, cty in zip(param_specs, call_vals, call_tys):
            if arg.startswith('ptr '):
                pm = re.fullmatch(r'ptr\s+((?:(?:noundef|nocapture|readonly|writeonly|readnone|noalias|nonnull|nofree|writable|dead_on_unwind|dead_on_return|returned|inreg|sret\([^)]*\)|byval\([^)]*\)|captures\([^)]*\)|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|initializes\((?:\(\d+, \d+\)(?:, )?)+\))\s+)*)(%[-\w.$]+)', arg)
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
        caller_outer_path = self._current_path
        def _callee_dummy():
            if ret_ty == 'void':
                return None
            if ret_ty == 'ptr':
                return Pointer(None, self.bv(0))
            if ret_ty == 'double':
                return self.fp(self.bv(0, 64))
            return self.bv(0, int(ret_ty[1:]))
        if caller_outer_path != self.true:
            q_dead = self.s.simplify(self.t(K.AND, self.precondition('all'), caller_outer_path))
            is_dead = (q_dead == self.false)
            if not is_dead:
                self.s.push()
                try:
                    self.s.assertFormula(q_dead)
                    is_dead = self.s.checkSat().isUnsat()
                finally:
                    self.s.pop()
            if is_dead:
                return _callee_dummy(), self.true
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
            def visit(label, predecessor, state, path, defined, history, branched=False):
                if path == self.false or self.s.simplify(path) == self.false:
                    self._solver_stats['branches_pruned'] += 1
                    return
                if branched and self._is_path_smt_unsat(self.t(K.AND, caller_outer_path, path)):
                    self._solver_stats['branches_pruned'] += 1
                    self._solver_stats['smt_branches_pruned'] += 1
                    return
                steps[0] += 1
                if steps[0] > 10000:
                    raise Unsupported('path budget exceeded')
                if history.count(label) > self.loop_bound:
                    if not self.loop_bound:
                        raise Unsupported('cyclic CFG requires an invariant')
                    self.cutoffs.append(path)
                    self._record_safety('loop_bound_cutoff', f'callee @{symbol} block %{label} exceeded loop bound {self.loop_bound}', self.t(K.NOT, self.t(K.AND, caller_outer_path, path)))
                    return
                if label not in blocks:
                    raise Unsupported('missing block ' + label)
                state = self.copy_state(state)
                history = history + (label,)
                old_state = self.copy_state(state)
                instructions = blocks[label]
                if instructions and instructions[-1] == 'unreachable':
                    self._record_safety('unreachable_reached', f'callee @{symbol} reached unreachable block %{label}', self.t(K.NOT, self.t(K.AND, caller_outer_path, path)))
                    return
                prev_path = self._current_path
                self._current_path = self.t(K.AND, caller_outer_path, path)
                try:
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
                            ret_np = self._operand_np(rexpr, state)
                            rval = self.pointer(rexpr, state) if rty == 'ptr' else self.const(rty, rexpr, state)
                            returns.append((path, self.t(K.AND, defined, ret_np), rval, self.copy_state(state)))
                            return
                        bm = re.fullmatch(r'br label %([-\w.$]+)(?:, !.*)?', line)
                        if bm:
                            if pos != len(instructions) - 1:
                                raise Unsupported('branch not terminator')
                            visit(bm.group(1), label, state, path, defined, history)
                            return
                        bm = re.fullmatch(r'br i1 ([^,]+), label %([-\w.$]+), label %([-\w.$]+)(?:, !.*)?', line)
                        if bm:
                            if pos != len(instructions) - 1:
                                raise Unsupported('branch not terminator')
                            cond_np = self._operand_np(bm.group(1), state)
                            br_def = self.t(K.AND, defined, cond_np)
                            condition = self.const('i1', bm.group(1), state)
                            visit(bm.group(2), label, state, self.t(K.AND, path, condition), br_def, history, branched=True)
                            visit(bm.group(3), label, state, self.t(K.AND, path, self.t(K.NOT, condition)), br_def, history, branched=True)
                            return
                        self._last_invoke_ok = self.true
                        successors = self.terminator(line, state)
                        if successors is not None:
                            if pos != len(instructions) - 1:
                                raise Unsupported('branch not terminator')
                            term_np = self._operand_np(line, state)
                            next_def = self.t(K.AND, defined, term_np, self._last_invoke_ok)
                            for destination, condition in successors:
                                visit(destination, label, state, self.t(K.AND, path, condition), next_def, history, branched=(condition != self.true))
                            return
                        if line == 'unreachable':
                            returns.append((path, self.false, None, self.copy_state(state)))
                            return
                        self._statement_handled_np = False
                        obligation = self.statement(line, state)
                        if obligation is not None:
                            stmt_np = self.true if self._statement_handled_np else self._operand_np(line, state)
                            defined = self.t(K.AND, defined, stmt_np, obligation)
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
                            sel_tok = selected[0].strip()
                            if sel_tok in ('undef', 'poison'):
                                phi_ty = pm.group(1)
                                if phi_ty == 'ptr':
                                    state[sym] = self._undef_pointer(sel_tok)
                                elif phi_ty == 'i1':
                                    state[sym] = self.false
                                elif phi_ty == 'double':
                                    state[sym] = self.fp(self.s.mkBitVector(64, 0))
                                else:
                                    state[sym] = self.s.mkBitVector(int(phi_ty[1:]), 0)
                                state.setdefault('__np__', {})[sym] = self.false
                            else:
                                state[sym] = self.const(pm.group(1), sel_tok, old_state)
                                sel_np = old_state.get('__np__', {}).get(sel_tok, self.true)
                                if sel_np != self.true:
                                    state.setdefault('__np__', {})[sym] = sel_np
                                else:
                                    state.get('__np__', {}).pop(sym, None)
                            if sel_tok in old_state.get('__ptr_int_syms__', {}):
                                state['__ptr_int_syms__'][sym] = old_state['__ptr_int_syms__'][sel_tok]
                            else:
                                state['__ptr_int_syms__'].pop(sym, None)
                        else:
                            self._last_ptr_provenance = None
                            self._last_load_np = None
                            value, ok = self.instruction(op, state)
                            state[sym] = value
                            if self._last_ptr_provenance is not None:
                                state['__ptr_int_syms__'][sym] = self._last_ptr_provenance
                            else:
                                state['__ptr_int_syms__'].pop(sym, None)
                            clean_op = re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef|prof|unpredictable|invariant\.load|nosanitize|captures)\s*!\d+', '', op).strip()
                            sel_m = re.fullmatch(r'select i1 ([^,]+), (i\d+|double|ptr) ([^,]+), \2 (.+)', clean_op)
                            if sel_m:
                                c_tok, _, a_tok, b_tok = sel_m.groups()
                                np_map = state.get('__np__', {})
                                c_np = self.false if c_tok.strip() in ('undef', 'poison') else np_map.get(c_tok.strip(), self.true)
                                a_np = self.false if a_tok.strip() in ('undef', 'poison') else np_map.get(a_tok.strip(), self.true)
                                b_np = self.false if b_tok.strip() in ('undef', 'poison') else np_map.get(b_tok.strip(), self.true)
                                if c_np == self.true and a_np == self.true and b_np == self.true:
                                    np_map.pop(sym, None)
                                else:
                                    c_term = self.const('i1', c_tok, state)
                                    res_np = self.t(K.AND, c_np, self.t(K.ITE, c_term, a_np, b_np))
                                    if res_np == self.true:
                                        np_map.pop(sym, None)
                                    else:
                                        state.setdefault('__np__', {})[sym] = res_np
                                defined = self.t(K.AND, defined, ok)
                            elif self._last_load_np is not None:
                                ops_np = self._operand_np(op, state)
                                if self._last_load_np == self.true:
                                    state.get('__np__', {}).pop(sym, None)
                                else:
                                    state.setdefault('__np__', {})[sym] = self._last_load_np
                                defined = self.t(K.AND, defined, ops_np, ok)
                            elif self._is_deferrable_poison_op(op):
                                ops_np = self._operand_np(op, state)
                                res_np = self.t(K.AND, ops_np, ok)
                                if res_np == self.true:
                                    state.get('__np__', {}).pop(sym, None)
                                else:
                                    state.setdefault('__np__', {})[sym] = res_np
                            elif self._is_pure_poison_propagator(op):
                                ops_np = self._operand_np(op, state)
                                if ops_np == self.true:
                                    state.get('__np__', {}).pop(sym, None)
                                else:
                                    state.setdefault('__np__', {})[sym] = ops_np
                                defined = self.t(K.AND, defined, ok)
                            else:
                                ops_np = self._operand_np(op, state)
                                state.get('__np__', {}).pop(sym, None)
                                defined = self.t(K.AND, defined, ops_np, ok)
                    raise Unsupported('missing terminator')
                finally:
                    self._current_path = prev_path
            try:
                visit(entry, None, base_env, self.true, self.true, ())
            finally:
                visit = None
            if not returns:
                if not self.cutoffs:
                    q_dead = self.s.simplify(self.t(K.AND, self.precondition('all'), caller_outer_path))
                    if q_dead == self.false:
                        return _callee_dummy(), self.true
                    self.s.push()
                    try:
                        self.s.assertFormula(q_dead)
                        if self.s.checkSat().isUnsat():
                            return _callee_dummy(), self.true
                    finally:
                        self.s.pop()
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
                regs_at_aid = [st['__regions__'][aid] for _, _, _, st in valid_returns if aid < len(st['__regions__'])]
                reg_meta = dict(regs_at_aid[0])
                max_sz = max(r['bytes'] for r in regs_at_aid)
                reg_meta['bytes'] = max_sz
                reg_meta['heap'] = any(r.get('heap', False) for r in regs_at_aid)
                reg_meta['stack'] = all(r.get('stack', False) for r in regs_at_aid)
                heap_regs = [r for r in regs_at_aid if r.get('heap', False)]
                if heap_regs:
                    heap_aligns = {r.get('alignment', 1) for r in heap_regs}
                    if len(heap_aligns) == 1:
                        reg_meta['alignment'] = next(iter(heap_aligns))
                    else:
                        def _reg_al_bv(st):
                            if aid >= len(st['__regions__']):
                                return self.bv(0, 64)
                            rm = st['__regions__'][aid]
                            return rm['sym_align'] if rm.get('sym_align') is not None else self.bv(rm.get('alignment', 1), 64)
                        al_acc = _reg_al_bv(valid_returns[-1][3])
                        for p, _, _, st in reversed(valid_returns[:-1]):
                            al_acc = self.t(K.ITE, p, _reg_al_bv(st), al_acc)
                        reg_meta['sym_align'] = al_acc
                        reg_meta['alignment'] = max(r.get('alignment', 1) for r in regs_at_aid)
                has_varying_sz = any(r['bytes'] != max_sz or r.get('sym_size') is not None for r in regs_at_aid) or len(regs_at_aid) < len(valid_returns)
                if has_varying_sz:
                    def _reg_sz_bv(st):
                        if aid >= len(st['__regions__']):
                            return self.bv(0, 64)
                        rm = st['__regions__'][aid]
                        return rm['sym_size'] if rm.get('sym_size') is not None else self.bv(rm['bytes'], 64)
                    sz_acc = _reg_sz_bv(valid_returns[-1][3])
                    for p, _, _, st in reversed(valid_returns[:-1]):
                        sz_acc = self.t(K.ITE, p, _reg_sz_bv(st), sz_acc)
                    reg_meta['sym_size'] = sz_acc
                caller_env['__regions__'].append(reg_meta)
                caller_env['__memory__'].append([self.bv(0, 8) for _ in range(max_sz)])
                caller_env['__initialized__'].append([self.false for _ in range(max_sz)])
                caller_env['__live__'].append(self.false)
            for aid in range(max_regions):
                sz = caller_env['__regions__'][aid]['bytes']
                for j in range(sz):
                    last_mem = valid_returns[-1][3]['__memory__']
                    last_init = valid_returns[-1][3]['__initialized__']
                    m_acc = last_mem[aid][j] if (aid < len(last_mem) and j < len(last_mem[aid])) else self.bv(0, 8)
                    i_acc = last_init[aid][j] if (aid < len(last_init) and j < len(last_init[aid])) else self.false
                    for p, _, _, st in reversed(valid_returns[:-1]):
                        smem = st['__memory__']
                        sinit = st['__initialized__']
                        m_b = smem[aid][j] if (aid < len(smem) and j < len(smem[aid])) else self.bv(0, 8)
                        i_b = sinit[aid][j] if (aid < len(sinit) and j < len(sinit[aid])) else self.false
                        m_acc = self.t(K.ITE, p, m_b, m_acc)
                        i_acc = self.t(K.ITE, p, i_b, i_acc)
                    caller_env['__memory__'][aid][j] = m_acc
                    caller_env['__initialized__'][aid][j] = i_acc
                def _path_live(st):
                    if aid >= len(st['__live__']):
                        return self.false
                    if aid >= orig_region_count and st['__regions__'][aid].get('stack', False):
                        return self.false
                    return st['__live__'][aid]
                l_acc = _path_live(valid_returns[-1][3])
                for p, _, _, st in reversed(valid_returns[:-1]):
                    l_acc = self.t(K.ITE, p, _path_live(st), l_acc)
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
        clean = symbol.removeprefix('\x01')
        if clean.endswith('.cold') or '.cold.' in clean:
            return None
        matches=[]
        for s in self.callee_summaries:
            if self.active_language == 'c':
                if clean == s.get('c_name'):
                    matches.append(s)
            elif self._rust_symbol_matches(symbol,s.get('rust_name',''),s.get('rust_qualified_name','')):
                matches.append(s)
        # An ambiguous entry (including multiple ABI hypotheses) has no unique summary.
        return matches[0] if len(matches)==1 else None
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
    def _pointer_overlap_cond(self, pa, pb):
        terms = []
        for ga, aida, _ in pa.branches:
            for gb, aidb, _ in pb.branches:
                if isinstance(aida, int) and aida == aidb:
                    if ga is None and gb is None:
                        return self.true
                    cond = gb if ga is None else (ga if gb is None else self.t(K.AND, ga, gb))
                    terms.append(cond)
        return self.disjunction(terms)
    def _compile_memory_summary_template(self, summary, topo_key, topo_spec):
        cache_key = (summary['summary_id'], topo_key)
        if cache_key in self._mem_summary_cache:
            return self._mem_summary_cache[cache_key]
        entry_ir = topo_spec.get('c_ir')
        t_allocs = topo_spec.get('allocations') or []
        t_pmap = topo_spec.get('pointer_map') or []
        if not entry_ir:
            return None
        match = re.search(r'^define [^\n]*@automatch_entry\(([^\n]*)\)[^\n]*\{\n(.*?)^\}', entry_ir, re.M | re.S)
        if not match:
            return None
        saved = (
            list(self.allocations),
            list(self.pointer_map),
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
            self.heap_graph,
            self._current_path,
            list(self.safety_checks),
        )
        try:
            self.allocations = [dict(a) for a in t_allocs]
            self.pointer_map = [dict(pm) for pm in t_pmap]
            self.inputs = []
            self.input_types = []
            self.values = []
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
            self.heap_graph = None
            self._current_path = self.true
            self.safety_checks = []
            # Execute the verified callee entry IR capturing per-return full state
            try:
                from .layout_ir import Layout
            except ImportError:
                from layout_ir import Layout
            self.layout = Layout(entry_ir)
            body = match.group(2)
            self.constant_regions = self.parse_constants(entry_ir, body)
            self.range_metadata = {m[1]: m[2] for m in re.finditer(r'^!(\d+) = !\{([^\n]*)\}$', entry_ir, re.M)}
            self.lifetime_allocas = {marker[2] for line in self.body_lines(body) if (marker := self.lifetime_marker(line)) is not None}
            env = {}
            numeric = []
            scalar_vars = []
            scalar_types = []
            for i, arg in enumerate(split_args(match.group(1)) if match.group(1).strip() else []):
                ty, sym = self.parse_parameter(arg)
                if sym[1:].isdigit():
                    numeric.append(int(sym[1:]))
                val = self.input(ty, i)
                env[sym] = val
                if ty != 'ptr':
                    scalar_vars.append(val)
                    scalar_types.append(ty)
            env = self.initial_state(env)
            in_byte_vars = [b for group in self.initial for b in group]
            entry_lbl = str(max(numeric, default=-1) + 1)
            blocks = {}
            cur = entry_lbl
            for raw in self.body_lines(body):
                line = raw.split(';')[0].strip()
                if not line:
                    continue
                if line.endswith(':'):
                    cur = line[:-1]
                    if not blocks:
                        entry_lbl = cur
                    blocks.setdefault(cur, [])
                else:
                    blocks.setdefault(cur, []).append(line)
            returns = []
            steps = [0]
            def visit(label, pred, state, path, defined, history):
                if path == self.false or self.s.simplify(path) == self.false:
                    return
                steps[0] += 1
                if steps[0] > 10000:
                    raise Unsupported('summary template path budget exceeded')
                if history.count(label) > self.loop_bound:
                    return
                state = self.copy_state(state)
                history = history + (label,)
                old_state = self.copy_state(state)
                insts = blocks[label]
                if insts and insts[-1] == 'unreachable':
                    return
                for pos, line in enumerate(insts):
                    if line.startswith('ret '):
                        rm = re.fullmatch(r'ret (i\d+|double) (.+)', line)
                        if not rm or pos != len(insts) - 1:
                            raise Unsupported('summary template return syntax')
                        rval = self.const(rm.group(1), rm.group(2), state)
                        returns.append((path, self.t(K.AND, defined, self.return_obligation(state)), rval, self.copy_state(state)))
                        return
                    bm = re.fullmatch(r'br label %([-\w.$]+)', line)
                    if bm:
                        visit(bm.group(1), label, state, path, defined, history); return
                    bm = re.fullmatch(r'br i1 ([^,]+), label %([-\w.$]+), label %([-\w.$]+)(?:, !.*)?', line)
                    if bm:
                        cond = self.const('i1', bm.group(1), state)
                        visit(bm.group(2), label, state, self.t(K.AND, path, cond), defined, history)
                        visit(bm.group(3), label, state, self.t(K.AND, path, self.t(K.NOT, cond)), defined, history)
                        return
                    self._last_invoke_ok = self.true
                    succ = self.terminator(line, state)
                    if succ is not None:
                        next_def = self.t(K.AND, defined, self._last_invoke_ok)
                        for dst, cond in succ:
                            visit(dst, label, state, self.t(K.AND, path, cond), next_def, history)
                        return
                    ob = self.statement(line, state)
                    if ob is not None:
                        defined = self.t(K.AND, defined, ob); continue
                    im = re.fullmatch(r'(%[-\w.$]+) = (.+)', line)
                    if not im:
                        raise Unsupported('summary template syntax')
                    sym, op = im.groups()
                    pm = re.fullmatch(r'phi (i\d+|double|ptr) (.+)', op)
                    if pm:
                        inc = re.findall(r'\[\s*([^,]+),\s*%([-\w.$]+)\s*\]', pm.group(2))
                        sel = [v for v, pr in inc if pr == pred]
                        sel_tok = sel[0].strip()
                        state[sym] = self.const(pm.group(1), sel_tok, old_state)
                        if sel_tok in old_state.get('__ptr_int_syms__', {}):
                            state['__ptr_int_syms__'][sym] = old_state['__ptr_int_syms__'][sel_tok]
                        else:
                            state['__ptr_int_syms__'].pop(sym, None)
                    else:
                        self._last_ptr_provenance = None
                        v, ok = self.instruction(op, state)
                        state[sym] = v
                        if self._last_ptr_provenance is not None:
                            state['__ptr_int_syms__'][sym] = self._last_ptr_provenance
                        else:
                            state['__ptr_int_syms__'].pop(sym, None)
                        defined = self.t(K.AND, defined, ok)
            try:
                visit(entry_lbl, None, env, self.true, self.true, ())
            finally:
                visit = None
            if not returns:
                return None
            # Reject template caching if any return produced untracked pointer slots or heap allocations
            if any(len(st['__regions__']) > len(t_allocs) and any(r.get('heap') for r in st['__regions__'][len(t_allocs):]) for _, _, _, st in returns):
                return None
            tmpl_ret = returns[-1][2]
            tmpl_def = self.disjunction([self.t(K.AND, p, ok) for p, ok, _, _ in returns])
            final_mem = [[None] * a['bytes'] for a in t_allocs]
            final_init = [[None] * a['bytes'] for a in t_allocs]
            final_live = [None] * len(t_allocs)
            for aid, a in enumerate(t_allocs):
                for j in range(a['bytes']):
                    m_acc = returns[-1][3]['__memory__'][aid][j]
                    i_acc = returns[-1][3]['__initialized__'][aid][j]
                    for p, _, _, st in reversed(returns[:-1]):
                        m_acc = self.t(K.ITE, p, st['__memory__'][aid][j], m_acc)
                        i_acc = self.t(K.ITE, p, st['__initialized__'][aid][j], i_acc)
                    final_mem[aid][j] = m_acc
                    final_init[aid][j] = i_acc
                l_acc = returns[-1][3]['__live__'][aid]
                for p, _, _, st in reversed(returns[:-1]):
                    l_acc = self.t(K.ITE, p, st['__live__'][aid], l_acc)
                final_live[aid] = l_acc
            for p, _, rv, _ in reversed(returns[:-1]):
                tmpl_ret = self.t(K.ITE, p, rv, tmpl_ret)
            compiled = {
                'in_byte_vars': in_byte_vars,
                'scalar_vars': scalar_vars,
                'scalar_types': scalar_types,
                'allocations': [dict(a) for a in t_allocs],
                'pointer_map': [dict(pm) for pm in t_pmap],
                'tmpl_ret': tmpl_ret,
                'tmpl_def': tmpl_def,
                'final_mem': final_mem,
                'final_init': final_init,
                'final_live': final_live,
            }
            self._mem_summary_cache[cache_key] = compiled
            return compiled
        except Unsupported:
            return None
        finally:
            (
                self.allocations,
                self.pointer_map,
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
                self.heap_graph,
                self._current_path,
                self.safety_checks,
            ) = saved
    def _try_apply_memory_summary_template(self, summary, ret_ty, symbol, call_vals, call_tys, env):
        templates = summary.get('postconditions', {}).get('topology_templates') or {}
        if not templates:
            return None
        # Only apply when pointer arguments are single-branch offset-0 or null matching a verified topology template
        ptr_params = summary.get('preconditions', {}).get('pointer_params') or []
        if not ptr_params:
            return None
        # Map caller arguments to canonical (pointer_vals, scalar_vals)
        caller_ptrs = [v for v, t in zip(call_vals, call_tys) if t == 'ptr']
        caller_scalars = [(v, t) for v, t in zip(call_vals, call_tys) if t != 'ptr']
        if len(caller_ptrs) != len(ptr_params):
            return None
        # Require each pointer to be null or single-branch at constant offset 0
        caller_aids = []
        for pv in caller_ptrs:
            if pv.is_null_const:
                caller_aids.append(None)
            elif pv.is_single:
                co = self.s.simplify(pv.offset)
                if not co.isBitVectorValue() or int(co.getBitVectorValue(10)) != 0:
                    return None
                caller_aids.append(pv.allocation)
            else:
                return None
        # Build canonical caller pointer_map and check against stored verified topology templates
        aid_to_slot = {}
        caller_slot_aids = []
        caller_pmap = []
        for aid in caller_aids:
            if aid is None:
                caller_pmap.append({'kind': 'null'})
            else:
                if aid not in aid_to_slot:
                    aid_to_slot[aid] = len(caller_slot_aids)
                    caller_slot_aids.append(aid)
                caller_pmap.append({'kind': 'allocation', 'allocation': aid_to_slot[aid]})
        matched_key = None
        matched_spec = None
        for topo_key, topo_spec in templates.items():
            t_pmap = topo_spec.get('pointer_map') or []
            t_allocs = topo_spec.get('allocations') or []
            if t_pmap != caller_pmap or len(t_allocs) != len(caller_slot_aids):
                continue
            if all(env['__regions__'][caid]['bytes'] == ta['bytes'] for caid, ta in zip(caller_slot_aids, t_allocs)):
                # Ensure writability matches if template mutates the slot
                if any(ta.get('mutable') and (not env['__regions__'][caid]['mutable'] or any(x in env['__regions__'][caid]['attrs'] for x in ['readonly', 'readnone'])) for caid, ta in zip(caller_slot_aids, t_allocs)):
                    continue
                matched_key, matched_spec = topo_key, topo_spec
                break
        if matched_spec is None:
            return None
        # For Rust side, reorder scalar arguments if summary has a scalar permutation; require simple matching scalar arity
        compiled = self._compile_memory_summary_template(summary, matched_key, matched_spec)
        if compiled is None or len(caller_scalars) != len(compiled['scalar_vars']):
            return None
        # Verify caller bytes are initialized for every template allocation that is read, and allocations are live
        extra_ok = self.true
        sub_vars = []
        sub_vals = []
        byte_idx = 0
        for t_aid, c_aid in enumerate(caller_slot_aids):
            sz = compiled['allocations'][t_aid]['bytes']
            live_ok = self._record_safety('use_after_free', f'callee @{symbol} accessed freed region {c_aid}', env['__live__'][c_aid])
            extra_ok = self.t(K.AND, extra_ok, live_ok)
            for j in range(sz):
                sub_vars.append(compiled['in_byte_vars'][byte_idx])
                sub_vals.append(env['__memory__'][c_aid][j])
                init_ok = self._record_safety('uninitialized_read', f'callee @{symbol} read uninitialized byte {j} of region {c_aid}', env['__initialized__'][c_aid][j])
                extra_ok = self.t(K.AND, extra_ok, init_ok)
                byte_idx += 1
        for (sv, _), tv, tty in zip(caller_scalars, compiled['scalar_vars'], compiled['scalar_types']):
            sub_vars.append(tv)
            sub_vals.append(self._coerce_term(sv, tty, False))
        def _sub(term):
            return term.substitute(sub_vars, sub_vals) if sub_vars else term
        sub_def = _sub(compiled['tmpl_def'])
        sub_ret = _sub(compiled['tmpl_ret'])
        for t_aid, c_aid in enumerate(caller_slot_aids):
            sz = compiled['allocations'][t_aid]['bytes']
            for j in range(sz):
                env['__memory__'][c_aid][j] = _sub(compiled['final_mem'][t_aid][j])
                env['__initialized__'][c_aid][j] = _sub(compiled['final_init'][t_aid][j])
            env['__live__'][c_aid] = self.t(K.AND, env['__live__'][c_aid], _sub(compiled['final_live'][t_aid]))
        self.summary_reuses.append({
            'summary_id': summary['summary_id'],
            'c_name': summary.get('c_name'),
            'rust_name': summary.get('rust_name'),
            'language': self.active_language,
            'symbol': symbol,
            'reuse_mode': 'smt_memory_template',
            'topology': matched_key,
            'memory_effects': summary.get('postconditions', {}).get('memory_effects_summary', {}),
        })
        final_ret = None if ret_ty == 'void' else self._coerce_term(sub_ret, ret_ty, False)
        return final_ret, self.t(K.AND, extra_ok, sub_def)
    @staticmethod
    def _is_diverging_panic_or_assert(symbol: str) -> bool:
        clean = symbol.lstrip('\x01_')
        if clean in {'__assert_rtn', '__assert_fail', 'abort'}:
            return True
        if any(tok in symbol for tok in (
            '9panicking', 'panic_bounds_check', 'slice_end_index_len_fail',
            'slice_start_index_len_fail', 'slice_index_order_fail',
            'unwrap_failed', 'expect_failed', 'capacity_overflow',
            'handle_alloc_error', '12handle_error', 'rust_begin_unwind',
        )):
            return True
        return False

    def _rust_stdlib_builtin(self, ret_ty, symbol, call_vals, call_tys, env):
        """Exact semantics for Rust stdlib RawVec<T>::grow_one and String::from_utf8_lossy."""
        if ret_ty != 'void':
            return None
        # 1. <alloc::string::String>::from_utf8_lossy(sret out_cow, ptr src, i64 len)
        if '6String15from_utf8_lossy' in symbol and len(call_vals) == 3 and call_tys == ['ptr', 'ptr', 'i64']:
            out_p, src_p, src_len = call_vals
            out_ok = self.access(out_p, 24, 8, env)
            max_len = self._prove_sym_upper_bound(src_len)
            # Verify every live byte src_p[0..src_len] is initialized and ASCII (<= 0x7F);
            # fail closed on any non-ASCII byte so Cow::Borrowed is 100% exact.
            pre_f = self.precondition('all')
            ascii_checks = []
            read_ok = self.true
            for j in range(max_len):
                in_b = self.t(K.BITVECTOR_ULT, self.bv(j, 64), src_len)
                bp = self._offset_pointer(src_p, self.bv(j, 64))
                read_ok = self.t(K.AND, read_ok, self.t(K.IMPLIES, in_b, self.t(K.AND, self.access(bp, 1, 1, env), self.read_safe(bp, 1, env))))
                byte_v = self.read(bp, 1, env, align=1)
                is_asc = self.t(K.BITVECTOR_ULE, byte_v, self.bv(0x7F, 8))
                q_na = self.s.simplify(self.t(K.AND, pre_f, self._current_path, in_b, self.t(K.NOT, is_asc)))
                if q_na != self.false:
                    self.s.push()
                    try:
                        self.s.assertFormula(q_na)
                        if not self.s.checkSat().isUnsat():
                            raise Unsupported('String::from_utf8_lossy requires proved-ASCII input slice')
                    finally:
                        self.s.pop()
                ascii_checks.append(self.t(K.IMPLIES, in_b, is_asc))
            # Cow::Borrowed(&str) layout: [0..8] = -1 (niche tag), [8..16] = ptr, [16..24] = len
            w0 = self.write(out_p, self.bv((1 << 64) - 1, 64), 8, env)
            p8 = self._offset_pointer(out_p, self.bv(8, 64))
            p16 = self._offset_pointer(out_p, self.bv(16, 64))
            w1 = self.write(p8, self.bv(0x1000, 64), 8, env)
            w2 = self.write(p16, src_len, 8, env)
            slots = env.setdefault('__ptr_slots__', {})
            if p8.is_single and isinstance(p8.allocation, int):
                co = self.s.simplify(p8.offset)
                if co.isBitVectorValue():
                    slots[(p8.allocation, int(co.getBitVectorValue(10)))] = src_p
            return None, self.t(K.AND, out_ok, read_ok, self.conjunction(ascii_checks), w0, w1, w2)
        if len(call_vals) != 1 or call_tys != ['ptr']:
            return None
        gm = re.search(r'5alloc7raw_vec.*6RawVec([ahstlmxyij])E8grow_one', symbol)
        pair = not gm and '6RawVecTjjEE8grow_one' in symbol
        if pair:
            if self.active_language!='rust' or self._is_subject_symbol(symbol):
                raise Unsupported('invalid vector helper context')
            if __package__:
                from .vector_growth import recognized
            else:
                from vector_growth import recognized
            if not recognized(self.current_ir,symbol):
                raise Unsupported('unverified vector growth implementation')
            esz,eal=16,8
        elif gm:
            tc = gm.group(1)
            esz = {'a': 1, 'h': 1, 's': 2, 't': 2, 'l': 4, 'm': 4, 'x': 8, 'y': 8, 'i': 8, 'j': 8}[tc]
            eal = esz
        else:
            return None
        min_cap = 8 if esz == 1 else 4
        sp = call_vals[0]
        if not (sp.is_single and isinstance(sp.allocation, int)):
            raise Unsupported('RawVec::grow_one requires single concrete self allocation')
        so_c = self.s.simplify(sp.offset)
        if not so_c.isBitVectorValue():
            raise Unsupported('RawVec::grow_one requires constant self offset')
        soff = int(so_c.getBitVectorValue(10))
        cap_ok = self.t(K.AND, self.access(sp, 16, 8, env), self.read_safe(sp, 8, env))
        old_cap = self.read(sp, 8, env, align=8)
        oc_s = self.s.simplify(old_cap)
        slots = env.setdefault('__ptr_slots__', {})
        ptr_off = self._offset_pointer(sp, self.bv(8, 64))
        if pair:
            # grow_one supplies len=cap. At zero, max(2*cap,cap+1,4)
            # is four, so finish_grow allocates exactly 64 bytes aligned to 8.
            # No relocation, old elements, or pointer-bearing payloads here.
            if (not oc_s.isBitVectorValue() or int(oc_s.getBitVectorValue(10))!=0
                    or not env['__regions__'][sp.allocation].get('stack')):
                raise Unsupported('pair vector relocation or nonlocal owner')
            cap_ok=self.t(K.AND,cap_ok,self.read_safe(ptr_off,8,env))
        if oc_s.isBitVectorValue():
            oc = int(oc_s.getBitVectorValue(10))
            if oc == 0:
                new_cap = min_cap
                new_ptr, alloc_ok = self._heap_alloc(new_cap * esz, eal, False, env, allocator="rust")
            else:
                new_cap = max(min_cap, oc * 2)
                old_ptr = slots.get((sp.allocation, soff + 8))
                if old_ptr is None:
                    raise Unsupported('RawVec::grow_one missing tracked buffer pointer')
                new_ptr, alloc_ok = self._heap_realloc(old_ptr, new_cap * esz, eal, env, expected_old_size=oc * esz)
            w1 = self.write(sp, self.bv(new_cap, 64), 8, env)
            w2 = self.write(ptr_off, self.bv(0x1000, 64), 8, env)
            slots[(sp.allocation, soff + 8)] = new_ptr
            return None, self.t(K.AND, cap_ok, alloc_ok, w1, w2)
        # Symbolic old_cap: handle common 0 vs positive growth soundly via proved upper bound
        max_oc = self._prove_sym_upper_bound(old_cap)
        max_new_cap = max(min_cap, max_oc * 2)
        is_zero = self.t(K.EQUAL, old_cap, self.bv(0, 64))
        doubled = self.t(K.BITVECTOR_SHL, old_cap, self.bv(1, 64))
        floor = self.bv(min_cap,64)
        new_cap_bv = self.t(K.ITE,self.t(K.BITVECTOR_ULT,doubled,floor),floor,doubled)
        new_sz_bv = self.t(K.BITVECTOR_MULT,new_cap_bv,self.bv(esz,64))
        old_sz = self.t(K.BITVECTOR_MULT,old_cap,self.bv(esz,64))
        new_ptr, alloc_ok = self._heap_alloc(max_new_cap * esz,eal,False,env,sym_size=new_sz_bv,allocator="rust")
        old_ptr = slots.get((sp.allocation,soff+8))
        valid_owners = [is_zero]
        if old_ptr is not None:
            for g, oaid, ooff in old_ptr.branches:
                if not isinstance(oaid,int):
                    continue
                reg=env['__regions__'][oaid]
                if not reg.get('heap') or reg.get('allocator')!='rust' or reg.get('alignment')!=eal:
                    continue
                old_bytes=reg.get('sym_size',self.bv(reg['bytes'],64))
                chosen=self.t(K.AND,self.t(K.NOT,is_zero),self.true if g is None else g)
                owner=self.t(K.AND,chosen,env['__live__'][oaid],self.t(K.EQUAL,ooff,self.bv(0)),
                             self.t(K.EQUAL,old_bytes,old_sz))
                valid_owners.append(owner)
                for k in range(min(reg['bytes'],max_new_cap*esz)):
                    copied=self.t(K.AND,owner,self.t(K.BITVECTOR_ULT,self.bv(k,64),old_sz))
                    for region in ('__memory__','__initialized__'):
                        dst=env[region][new_ptr.allocation]
                        dst[k]=self.t(K.ITE,copied,env[region][oaid][k],dst[k])
                env['__live__'][oaid]=self.t(K.AND,env['__live__'][oaid],self.t(K.NOT,owner))
        copy_ok=self._record_safety('heap_layout_mismatch','RawVec growth requires a live owned buffer at its base',
                     self.t(K.OR,*valid_owners) if len(valid_owners)>1 else is_zero)
        w1 = self.write(sp, new_cap_bv, 8, env)
        w2 = self.write(ptr_off, self.bv(0x1000, 64), 8, env)
        slots[(sp.allocation, soff + 8)] = new_ptr
        return None, self.t(K.AND, cap_ok, alloc_ok, copy_ok, w1, w2)
    def _invoke_callee_summary(self, ret_ty, symbol, args_str, env):
        if self._is_diverging_panic_or_assert(symbol):
            vkind = 'assertion_failure' if symbol.lstrip('\x01_') in {'__assert_rtn', '__assert_fail', 'abort'} else 'rust_panic_reachable'
            self._record_safety(vkind, f'diverging call @{symbol} is reachable', self.t(K.NOT, self._current_path))
            if ret_ty == 'void':
                return None, self.false
            if ret_ty == 'ptr':
                return Pointer(None, self.bv(0)), self.false
            return (self.fp(self.bv(0, 64)) if ret_ty == 'double' else self.bv(0, int(ret_ty[1:]))), self.false
        raw_args = split_args(args_str) if args_str.strip() else []
        call_vals = []
        call_tys = []
        has_ptr_arg = False
        for arg in raw_args:
            if arg.startswith('ptr '):
                pm = re.fullmatch(r'ptr\s+(?:(?:noundef|nocapture|readonly|writeonly|readnone|noalias|nonnull|nofree|writable|dead_on_unwind|dead_on_return|returned|inreg|sret\([^)]*\)|byval\([^)]*\)|captures\([^)]*\)|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|initializes\((?:\(\d+, \d+\)(?:, )?)+\))\s+)*(' + _PTR_OPERAND_RE + r')', arg)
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
        rb = self._rust_stdlib_builtin(ret_ty, symbol, call_vals, call_tys, env)
        if rb is not None:
            return rb
        if self._is_subject_symbol(symbol):
            return self._execute_memory_callee(ret_ty, symbol, call_vals, call_tys, env)
        summary = self._match_callee_summary(symbol)
        if summary is None:
            # Sound interprocedural execution for locally defined Rust/internal helpers in the
            # same compiled LLVM IR module (equivalent to compiler inlining; all safety, bounds,
            # aliasing, overflow, and loop/recursion cutoffs remain enforced!).
            if self.advanced_memory:
                local_def = re.search(r'^define\s+([^\n]*)@' + re.escape(symbol) + r'\(', self.current_ir, re.M)
                if local_def and not re.search(r'\b(?:weak|extern_weak|available_externally|linkonce|weak_odr|linkonce_odr)\b',local_def.group(1)) and (
                        self.active_language == 'rust' or re.search(r'\b(?:internal|private|hidden|dso_local)\b',local_def.group(1))):
                    return self._execute_memory_callee(ret_ty, symbol, call_vals, call_tys, env)
            raise Unsupported(f'unverified callee dependency: @{symbol}')
        pre = summary.get('preconditions', {})
        rel_kind = summary.get('relation_kind', 'scalar')
        if has_ptr_arg or ret_ty in {'void', 'ptr'} or rel_kind not in {'scalar', 'plain_char_bits', 'finite_interface'}:
            pre_guards = []
            ptr_vals = [v for v, t in zip(call_vals, call_tys) if t == 'ptr']
            ptr_params = pre.get('pointer_params') or []
            # 1. Per-parameter nullability precondition check
            if ptr_params and len(ptr_params) == len(ptr_vals):
                for pspec, pv in zip(ptr_params, ptr_vals):
                    if not pspec.get('nullable', False):
                        for g, aid, _ in pv.branches:
                            if not isinstance(aid, int) and not (isinstance(aid, tuple) and aid[0] == 'fn'):
                                guard = self.false if g is None else self.t(K.NOT, g)
                                pre_guards.append(self._record_safety(
                                    'callee_nullability_precondition_violation',
                                    f'nullable/dangling pointer passed to non-null parameter {pspec.get("c_arg")} of @{symbol}',
                                    guard,
                                ))
            elif pre.get('nonnull_pointers'):
                for pv in ptr_vals:
                    for g, aid, _ in pv.branches:
                        if not isinstance(aid, int) and not (isinstance(aid, tuple) and aid[0] == 'fn'):
                            guard = self.false if g is None else self.t(K.NOT, g)
                            pre_guards.append(self._record_safety(
                                'callee_nullability_precondition_violation',
                                f'null/dangling pointer passed to non-null callee @{symbol}',
                                guard,
                            ))
            # 2. Aliasing contract precondition check: reject aliasing if callee only proved disjoint_only
            alias_contract = pre.get('aliasing_contract') or {}
            for pair in alias_contract.get('disjoint_required_pairs', []):
                i, j = pair[0], pair[1]
                if i < len(ptr_vals) and j < len(ptr_vals):
                    overlap = self._pointer_overlap_cond(ptr_vals[i], ptr_vals[j])
                    if overlap != self.false:
                        pre_guards.append(self._record_safety(
                            'callee_aliasing_precondition_violation',
                            f'aliased pointers passed to disjoint-only parameters ({i}, {j}) of @{symbol}',
                            self.t(K.NOT, overlap),
                        ))
            # 3. Liveness precondition check for heap-consuming/reading callees
            mem_effects = summary.get('postconditions', {}).get('memory_effects_summary') or {}
            touched_ptrs = set(mem_effects.get('reads', [])) | set(mem_effects.get('writes', [])) | set(mem_effects.get('deallocates', []))
            dealloc_ptrs = set(mem_effects.get('deallocates', []))
            for pidx in sorted(touched_ptrs):
                if pidx < len(ptr_vals):
                    for g, aid, _ in ptr_vals[pidx].branches:
                        if isinstance(aid, int):
                            live_guard = env['__live__'][aid] if g is None else self.t(K.IMPLIES, g, env['__live__'][aid])
                            vkind = 'double_free' if pidx in dealloc_ptrs else 'use_after_free'
                            pre_guards.append(self._record_safety(
                                vkind,
                                f'freed region {aid} passed to parameter {pidx} of @{symbol}',
                                live_guard,
                            ))
            # 4. Attempt cached SMT memory-summary template reuse (O(1) CFG paths!)
            templated = self._try_apply_memory_summary_template(summary, ret_ty, symbol, call_vals, call_tys, env)
            if templated is not None:
                out_val, out_def = templated
                return out_val, self.t(K.AND, self.conjunction(pre_guards), out_def)
            # 5. Fallback to checked interprocedural execution with enforced preconditions & provenance
            out_val, out_def = self._execute_memory_callee(ret_ty, symbol, call_vals, call_tys, env)
            self.summary_reuses.append({
                'summary_id': summary['summary_id'],
                'c_name': summary.get('c_name'),
                'rust_name': summary.get('rust_name'),
                'language': self.active_language,
                'symbol': symbol,
                'reuse_mode': 'checked_interprocedural_execution',
                'memory_effects': mem_effects,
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
            pre_guards.append(self._record_safety('callee_range_precondition_violation', f'arg {idx} of @{symbol} below min {clause["min"]}', self.t(K.BITVECTOR_SGE if signed else K.BITVECTOR_UGE, v, lo)))
            pre_guards.append(self._record_safety('callee_range_precondition_violation', f'arg {idx} of @{symbol} above max {clause["max"]}', self.t(K.BITVECTOR_SLE if signed else K.BITVECTOR_ULE, v, hi)))
        for ed in pre.get('enum_domains', []):
            idx = ed['arg_index']
            v = c_ordered[idx]
            w = v.getSort().getBitVectorSize() if v.getSort().isBitVector() else 32
            v_bv = self._coerce_term(v, f'i{w}', False)
            pre_guards.append(self._record_safety('callee_range_precondition_violation', f'arg {idx} of @{symbol} outside enum domain', self.disjunction([self.t(K.EQUAL, v_bv, self.bv(val, w)) for val in ed['values']])))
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
        lines=[];pending=None;pending_kind=None
        for raw in body.splitlines():
            line=raw.split(';')[0].strip()
            if pending is not None:
                pending+=' '+line
                if pending_kind=='switch' and ']' in line:
                    lines.append(pending);pending=None;pending_kind=None
                elif pending_kind=='invoke' and 'unwind label %' in line:
                    lines.append(pending);pending=None;pending_kind=None
            elif line.startswith('switch ') and '[' in line and ']' not in line:
                pending=line;pending_kind='switch'
            elif ('= invoke ' in line or line.startswith('invoke ')) and 'unwind label %' not in line:
                pending=line;pending_kind='invoke'
            else:lines.append(line)
        if pending is not None:raise Unsupported('unterminated multi-line instruction')
        return lines
    def terminator(self,line,env):
        if '= invoke ' in line or line.startswith('invoke '):
            if not self.advanced_memory:
                return None
            cleaned=self.clean(line)
            im=re.fullmatch(r'(?:(%[-\w.$]+)\s*=\s*)?invoke\s+(?:(?:fastcc|coldcc|cc\d+)\s+)?(?:(?:noundef|signext|zeroext|inreg|returned|noalias|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\))\s+)*(void|i\d+|double|ptr)\s+@([-\w.$\x01]+)\((.*)\)(?:\s+#\d+)?\s+to label %([-\w.$]+)\s+unwind label %([-\w.$]+)',cleaned)
            if not im:
                raise Unsupported('unsupported invoke syntax: '+line)
            dest_sym,ret_ty,callee_sym,call_args,normal_lbl,_unwind_lbl=im.groups()
            val,ok=self._invoke_callee_summary(ret_ty,callee_sym,call_args,env)
            if dest_sym is not None and ret_ty!='void':
                env[dest_sym]=val
            # Safety obligation from callee (including any reachable panic/unreachable) is propagated via edge condition;
            # if callee is not guaranteed safe/non-unwinding, ok is false on that path -> memory-safety.smt2 is SAT -> UNKNOWN!
            self._last_invoke_ok=ok
            return [(normal_lbl, self.true)]
        if not line.startswith('switch '):return None
        # Every integer value follows exactly one edge; use the original source
        # block as predecessor, preserving phi semantics in destination blocks.
        line=re.sub(r',\s*!(?:prof|unpredictable|dbg|llvm\.loop)\s*!\d+','',line)
        m=re.fullmatch(r'switch (i(?:8|16|32|64|128)) ([^,]+), label %([-\w.$]+)\s*\[(.*)\]',line)
        if not m:raise Unsupported('unsupported switch syntax: '+line)
        ty,operand,default,cases=m.groups();value=self.const(ty,operand,env)
        by_target={};target_order=[];seen=set();rest=cases;case_count=0
        while rest.strip():
            case=re.match(r'\s*(i\d+) (-?\d+), label %([-\w.$]+)(?=\s|$)',rest)
            if not case or case.group(1)!=ty:raise Unsupported('unsupported switch case list')
            _,number,target=case.groups();bits=int(number)%(1<<int(ty[1:]))
            if bits in seen:raise Unsupported('duplicate switch case value')
            seen.add(bits)
            if target not in by_target:
                by_target[target]=[];target_order.append(target)
            by_target[target].append(bits);rest=rest[case.end():]
            case_count+=1
            if case_count>256:raise Unsupported('switch case budget exceeded')
        # Coalesce only consecutive unsigned bit patterns with the same target.
        # Explicit default cases already belong to the complement of all other edges.
        width=int(ty[1:])
        def membership(numbers):
            runs=[]
            for number in sorted(numbers):
                if runs and runs[-1][1]+1==number:runs[-1][1]=number
                else:runs.append([number,number])
            return self.disjunction([
                self.t(K.EQUAL,value,self.bv(lo,width)) if lo==hi else
                self.t(K.AND,self.t(K.BITVECTOR_UGE,value,self.bv(lo,width)),
                        self.t(K.BITVECTOR_ULE,value,self.bv(hi,width)))
                for lo,hi in runs])
        guards={t:membership(by_target[t]) for t in target_order if t!=default}
        guards[default]=self.t(K.NOT,self.disjunction(list(guards.values())))
        if default not in by_target:target_order.append(default)
        return [(tgt,guards[tgt]) for tgt in target_order]
    def parse_parameter(self,arg):
        if not arg.startswith('ptr '):return super().parse_parameter(arg)
        m=re.fullmatch(r'ptr\s+((?:(?:noundef|nocapture|readonly|writeonly|readnone|noalias|nonnull|nofree|writable|dead_on_unwind|dead_on_return|captures\([^)]*\)|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|initializes\(\(\d+, \d+\)(?:, \(\d+, \d+\))*\))\s+)*)(%[-\w.$]+)',arg)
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
                '__regions__':[{**x,'alignment':16,'attrs':self.active_attrs[i],'stack':False,'heap':bool(x.get('heap',False))} for i,x in enumerate(self.allocations)],
                '__live__':[self.true for x in self.allocations],'__ptr_slots__':{},'__ptr_int_syms__':{}}
        if self.heap_graph:
            for node in self.heap_graph.get('nodes', []):
                aid = node['aid']
                if aid < len(state['__regions__']):
                    if node.get('heap'):
                        state['__regions__'][aid]['heap'] = True
                    for pf in node.get('ptr_fields', []):
                        off = int(pf['offset'])
                        target = pf.get('target_aid')
                        ptr_val = Pointer(None, self.bv(0)) if target is None else Pointer(int(target), self.bv(0))
                        state['__ptr_slots__'][(aid, off)] = ptr_val
                        sent = 0 if target is None else (0x1000 + int(target) * 0x100)
                        for k in range(8):
                            if off + k < len(state['__memory__'][aid]):
                                state['__memory__'][aid][off + k] = self.bv((sent >> (8 * k)) & 0xFF, 8)
                                state['__initialized__'][aid][off + k] = self.true
        self._bind_context_frame(state)
        for symbol,data,alignment in self.constant_regions:
            aid=len(state['__regions__']);state[symbol]=Pointer(aid,self.bv(0))
            state['__regions__'].append({'bytes':len(data),'mutable':False,'alignment':alignment,'attrs':'readonly','stack':False,'heap':False,'const_bytes':data})
            state['__memory__'].append([self.bv(x,8) for x in data])
            state['__initialized__'].append([self.true]*len(data));state['__live__'].append(self.true)
        for symbol,ptr_targets,alignment in getattr(self,'constant_ptr_tables',[]):
            sz=len(ptr_targets)*8
            aid=len(state['__regions__']);state[symbol]=Pointer(aid,self.bv(0))
            state['__regions__'].append({'bytes':sz,'mutable':False,'alignment':alignment,'attrs':'readonly','stack':False,'heap':False})
            mem_bytes=[];slots=state.setdefault('__ptr_slots__',{})
            for idx_t,tgt in enumerate(ptr_targets):
                if tgt is None:
                    slots[(aid,idx_t*8)]=Pointer(None,self.bv(0))
                    mem_bytes.extend([self.bv(0,8)]*8)
                elif tgt in state and isinstance(state[tgt],Pointer):
                    slots[(aid,idx_t*8)]=state[tgt]
                    mem_bytes.extend([self.bv(0,8),self.bv(0x10,8)]+[self.bv(0,8)]*6)
                else:
                    slots[(aid,idx_t*8)]=Pointer(('const_opaque',tgt),self.bv(0))
                    mem_bytes.extend([self.bv(0,8),self.bv(0x10,8)]+[self.bv(0,8)]*6)
            state['__memory__'].append(mem_bytes)
            state['__initialized__'].append([self.true]*sz);state['__live__'].append(self.true)
        return state
    def _bind_context_frame(self,state):
        """One private i32 mode per explicit enum specialization, C side only.

        Input bytes are fixed by the case, never by the initializer in the IR.
        The source bridge observes the mode immediately after the target call.
        An additional proof obligation checks its restoration at bridge exit.
        """
        frame=self.subject.get('context_frame')
        if frame is None or self.active_language!='c':return
        raw=frame.get('symbol');v=frame.get('value')
        if (not isinstance(raw,str) or not re.fullmatch(r'[A-Za-z_]\w*',raw)
            or type(v)!=int or not -(2**31)<=v<2**31 or self.heap_graph):
            raise Unsupported('invalid scalar context')
        symbol='@'+raw
        decls=[s for s in self.current_ir.splitlines() if s.startswith(symbol+' = ')]
        if not decls:return  # eliminated by constant propagation, no address bound
        if len(decls)!=1 or not re.fullmatch(re.escape(symbol)+
            r' = internal (?:(?:local_)?unnamed_addr )?global i32 -?\d+, align 4',decls[0]):
            raise Unsupported('context requires a translation-unit-local 32-bit scalar')
        for line in self.current_ir.splitlines():
            if line==decls[0] or symbol not in re.findall(r'@[-\w.$]+',line):continue
            if not re.fullmatch(r'\s*(?:%[-\w.$]+ = load i32|store i32 (?:%[-\w.$]+|-?\d+)), ptr '+
                                re.escape(symbol)+r', align 4(?:, ![-\w.]+ !\d+)*',line):
                raise Unsupported('context address escapes or has an unsupported access')
        aid=len(state['__regions__'])
        data=[self.bv((v>>shift)&255,8) for shift in range(0,32,8)]
        state[symbol]=Pointer(aid,self.bv(0))
        state['__context_frame__']=(aid,data)
        state['__regions__'].append(dict(bytes=4,mutable=True,alignment=4,attrs='',stack=False,heap=False))
        state['__memory__'].append(list(data))
        state['__initialized__'].append([self.true]*4)
        state['__live__'].append(self.true)

    @staticmethod
    def _readonly_sentinels(ir,body):
        """A hidden pointer variable is not a constant just because it has an initializer.

        Only the isolated single-translation-unit duplicate bridge can request this.
        Require a fresh image, a literal target, no indirect stores/aliases/escapes
        of the slot, and only direct comparisons with fresh dynamic addresses.
        """
        if re.search(r'\basm\b|@llvm\.global_ctors|@llvm\.global_dtors',ir):return []
        result=[]
        for m in re.finditer(r'^(@[-\w.$]+) = (?:hidden|internal) (?:local_unnamed_addr )?global ptr (@[-\w.$]+), align 8$',ir,re.M):
            slot,target=m.groups()
            if slot not in re.findall(r'@[-\w.$]+',body):continue
            if not re.search(r'^'+re.escape(target)+r' = private (?:unnamed_addr )?constant \[\d+ x i8\] c"[^"]*", align \d+$',ir,re.M):continue
            uses=[line.strip() for line in ir.splitlines() if slot in re.findall(r'@[-\w.$]+',line) and line!=m[0]]
            if not uses or not all(re.fullmatch(r'%[-\w.$]+ = load ptr, ptr '+re.escape(slot)+r', align 8(?:, ![-\w.]+ !\d+)*',line) for line in uses):
                continue
            # Prove the other operand is derived from malloc/calloc, never
            # another literal (unnamed_addr permits literal coalescing).
            aliases=set()
            for line in body.splitlines():
                alloc=re.match(r'\s*(%[-\w.$]+) = (?:tail )?call [^@]*\bptr @(?:malloc|calloc)\(',line)
                gep=re.match(r'\s*(%[-\w.$]+) = getelementptr (?:inbounds )?(?:nuw )?i8, ptr (%[-\w.$]+), i64 \d+',line)
                if alloc:aliases.add(alloc[1])
                elif gep and gep[2] in aliases:aliases.add(gep[1])
            loaded=set(re.findall(r'(%[-\w.$]+) = load ptr, ptr '+re.escape(slot)+r', align 8',body))
            if not loaded:continue
            for line in body.splitlines():
                if not loaded.intersection(re.findall(r'%[-\w.$]+',line)):continue
                if ' = load ptr, ptr '+slot+', align 8' in line:continue
                cmp=re.fullmatch(r'\s*%[-\w.$]+ = icmp (?:eq|ne) ptr (%[-\w.$]+), (%[-\w.$]+)',line)
                if not cmp or not ({cmp[1],cmp[2]} & aliases):break
            else:
                result.append((slot,[target],8))
        return result

    def parse_constants(self,ir,body):
        """Immutable private/libc constant integer and pointer tables only; no mutable global state."""
        used=set(re.findall(r'@[-\w.$]+',ir if self.advanced_memory else body));values=[];ptr_tables=[];total=0
        # Collect targets referenced by immutable [N x ptr] constant tables too
        for line in ir.splitlines():
            if not line.startswith('@') or line.split(' ',1)[0] not in used:continue
            mp=re.fullmatch(r'(@[-\w.$]+) = (?:private|internal|linkonce_odr) (?:(?:dso_local|unnamed_addr|local_unnamed_addr) )*constant \[(\d+) x ptr\] \[(.*)\], align (\d+)',line)
            if mp:
                sym_t,cnt_t,elems_s,al_t=mp.groups();cnt_t=int(cnt_t);al_t=int(al_t)
                if 0<cnt_t<=64 and al_t in [1,2,4,8,16]:
                    lanes=split_args(elems_s)
                    if len(lanes)==cnt_t:
                        targets=[]
                        ok_pt=True
                        for ln in lanes:
                            ln=ln.strip()
                            if ln=='ptr null':
                                targets.append(None)
                            else:
                                lm=re.fullmatch(r'ptr (@[-\w.$]+)',ln)
                                if not lm:ok_pt=False;break
                                targets.append(lm.group(1));used.add(lm.group(1))
                        if ok_pt:
                            ptr_tables.append((sym_t,targets,al_t))
        if self.active_language=='c' and self.subject.get('isolated_duplicate'):
            for table in self._readonly_sentinels(ir,body):
                ptr_tables.append(table)
                used.update(table[1])
        self.constant_ptr_tables=ptr_tables
        if '@_DefaultRuneLocale' in used:
            rune_bytes = _load_default_rune_locale()
            if rune_bytes:
                values.append(('@_DefaultRuneLocale', rune_bytes, 8))
        for line in ir.splitlines():
            if not line.startswith('@') or line.split(' ',1)[0] not in used:continue
            # Unwrap Rust packed 1-field constant array literals: `<{ [N x i8] }> <{ [N x i8] c"..." }>`
            m_pack=re.fullmatch(r'(@[-\w.$]+) = (?:private|internal|linkonce_odr) (?:(?:dso_local|unnamed_addr|local_unnamed_addr) )*constant <\{\s*(\[\d+ x i(?:8|16|32|64)\])\s*\}> <\{\s*\2\s+(.+?)\s*\}>, align (\d+)',line)
            if m_pack:
                symbol,ty,literal,align=m_pack.groups();align=int(align)
            else:
                m=re.fullmatch(r'(@[-\w.$]+) = (?:private|internal|linkonce_odr) (?:(?:dso_local|unnamed_addr|local_unnamed_addr) )*constant (i(?:8|16|32|64)|\[\d+ x i(?:8|16|32|64)\]) (.+), align (\d+)',line)
                if not m:continue # Unsupported globals remain inaccessible.
                symbol,ty,literal,align=m.groups();align=int(align)
            array=re.fullmatch(r'\[(\d+) x (i\d+)\]',ty)
            count,element=(int(array[1]),array[2]) if array else (1,ty)
            width=int(element[1:])//8;size=count*width
            if not 0<size<=8192 or total+size>16384 or align not in [1,2,4,8,16,32]:continue
            if literal=='zeroinitializer':data=bytes(size)
            elif array and element=='i8' and re.fullmatch(r'c"(?:[^"\\]|\\\\|\\[0-9A-Fa-f]{2})*"',literal):
                parts=re.findall(r'\\(\\|[0-9A-Fa-f]{2})|([^\\])',literal[2:-1])
                if any(b and ord(b)>127 for a,b in parts):continue
                data=bytes(0x5C if a=='\\' else int(a,16) if a else ord(b) for a,b in parts)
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
                '__regions__':list(state['__regions__']),'__live__':list(state['__live__']),'__ptr_slots__':dict(state.get('__ptr_slots__',{})),
                '__ptr_int_syms__':dict(state.get('__ptr_int_syms__',{})),'__np__':dict(state.get('__np__',{}))}
    def _encode_pointer_edge(self, ptr):
        if ptr is None or ptr.is_null_const:
            return self.bv(0, 8)
        base_n = len(self.allocations)
        def tag_for(aid):
            if aid is None:
                return self.bv(0, 8)
            if isinstance(aid, tuple):
                return self.bv(0xFD, 8)
            if isinstance(aid, int) and aid < base_n:
                return self.bv((aid + 1) & 0xFF, 8)
            return self.bv(0xFE, 8)
        if ptr.is_single:
            return tag_for(ptr.allocation)
        acc = self.bv(0, 8)
        for g, aid, _ in reversed(ptr.branches):
            tg = tag_for(aid)
            acc = tg if g is None else self.t(K.ITE, g, tg, acc)
        return acc
    def return_obligation(self,state):
        # Only live caller-visible bytes must be initialized on return. Unread stack
        # padding is allowed; every load checks its own shadow initializedness.
        if self.heap_graph:
            obs = self.heap_graph.get('observable_nodes', list(range(len(self.allocations))))
            checks = []
            for aid in obs:
                if aid < len(state['__initialized__']):
                    live = state['__live__'][aid]
                    for x in state['__initialized__'][aid]:
                        checks.append(self._record_safety('uninitialized_read', f'observable heap node {aid} returned with uninitialized byte', self.t(K.IMPLIES, live, x)))
            if self.check_no_heap_leak:
                for aid,reg in enumerate(state['__regions__']):
                    if reg.get('heap') and aid>=len(self.allocations):
                        checks.append(self._record_safety('memory_leak',f'unreleased graph allocation {aid}',self.t(K.NOT,state['__live__'][aid])))
            return self.conjunction(checks)
        checks = [x for group in state['__initialized__'][:len(self.allocations)] for x in group]
        if '__context_frame__' in state:
            aid,original=state['__context_frame__']
            frame=[state['__live__'][aid],*state['__initialized__'][aid]]
            frame.extend(self.t(K.EQUAL,x,y) for x,y in zip(original,state['__memory__'][aid]))
            checks.append(self._record_safety('context_frame','global context not restored',self.conjunction(frame)))
        if self.check_no_heap_leak:
            for aid, reg in enumerate(state['__regions__']):
                if reg.get('heap', False):
                    checks.append(self._record_safety('memory_leak', f'heap allocation {aid} ({reg["bytes"]} bytes) leaked on return', self.t(K.NOT, state['__live__'][aid])))
        return self.conjunction(checks)
    def returned(self,value,state):
        if value.getSort().isBoolean():value=self.t(K.ITE,value,self.bv(1,8),self.bv(0,8))
        if self.heap_graph:
            terms = [value]
            obs = self.heap_graph.get('observable_nodes', list(range(len(self.allocations))))
            node_map = {n['aid']: n for n in self.heap_graph.get('nodes', [])}
            observe_live = bool(self.heap_graph.get('observe_liveness', False))
            for aid in obs:
                if aid >= len(state['__memory__']):
                    continue
                live = state['__live__'][aid]
                if observe_live:
                    terms.append(self.t(K.ITE, live, self.bv(1, 8), self.bv(0, 8)))
                pf_list = node_map.get(aid, {}).get('ptr_fields', [])
                ptr_byte_set = set()
                for pf in pf_list:
                    off = int(pf['offset'])
                    for k in range(8):
                        ptr_byte_set.add(off + k)
                for j, byte_term in enumerate(state['__memory__'][aid]):
                    if j not in ptr_byte_set:
                        terms.append(self.t(K.ITE, live, byte_term, self.bv(0, 8)) if observe_live else byte_term)
                for pf in pf_list:
                    off = int(pf['offset'])
                    slot_ptr = state.get('__ptr_slots__', {}).get((aid, off))
                    edge_bv = self._encode_pointer_edge(slot_ptr)
                    terms.append(self.t(K.ITE, live, edge_bv, self.bv(0, 8)) if observe_live else edge_bv)
            return terms[0] if len(terms) == 1 else self.t(K.BITVECTOR_CONCAT, *terms)
        terms=[value]+[x for data in state['__memory__'][:len(self.allocations)] for x in data]
        return terms[0] if len(terms)==1 else self.t(K.BITVECTOR_CONCAT,*terms)
    def _undef_pointer(self, tok='undef'):
        return Pointer(('undef', tok), self.bv(0))
    def pointer(self,p,env):
        p=p.strip()
        if p=='null':return Pointer(None,self.bv(0))
        dm=re.fullmatch(r'inttoptr \(i64 (\d+) to ptr\)',p)
        if dm:
            addr=int(dm.group(1))
            return Pointer(None,self.bv(0)) if addr==0 else Pointer(('dangling',addr),self.bv(0))
        gm=re.fullmatch(r'getelementptr(?: (?:inbounds|nuw|nusw))* \(([^,]+),\s*ptr\s+([%@][-\w.$]+),\s*(.+)\)',p)
        if gm:
            gty,gsym,gidxs=gm.groups()
            base_ptr=self.pointer(gsym,env)
            gty=gty.strip()
            items=split_args(gidxs)
            delta_bytes=0
            arr_m=re.fullmatch(r'\[(\d+) x (i\d+|double|ptr)\]',gty)
            if arr_m:
                cnt,ety=int(arr_m.group(1)),arr_m.group(2)
                ew=8 if ety in {'double','ptr'} else int(ety[1:])//8
                if len(items)==1:
                    im=re.fullmatch(r'i(?:32|64) (-?\d+)',items[0])
                    if not im:raise Unsupported('non-constant inline GEP index: '+p)
                    delta_bytes=int(im.group(1))*cnt*ew
                elif len(items)==2:
                    i0=re.fullmatch(r'i(?:32|64) (-?\d+)',items[0]);i1=re.fullmatch(r'i(?:32|64) (-?\d+)',items[1])
                    if not (i0 and i1):raise Unsupported('non-constant inline GEP index: '+p)
                    delta_bytes=int(i0.group(1))*cnt*ew+int(i1.group(1))*ew
                else:
                    raise Unsupported('unsupported inline array GEP: '+p)
            elif gty in {'i8','i16','i32','i64','i128','double','ptr'} and len(items)==1:
                ew=8 if gty in {'double','ptr'} else int(gty[1:])//8
                im=re.fullmatch(r'i(?:32|64) (-?\d+)',items[0])
                if not im:raise Unsupported('non-constant inline GEP index: '+p)
                delta_bytes=int(im.group(1))*ew
            else:
                raise Unsupported('unsupported inline constant GEP: '+p)
            return self._offset_pointer(base_ptr,self.bv(delta_bytes,64))
        value=env.get(p)
        if not isinstance(value,Pointer):
            if p.startswith('@') and getattr(self,'current_ir',None):
                sym_fn=p[1:]
                if re.search(r'^define [^\n]*@'+re.escape(sym_fn)+r'\(',self.current_ir,re.M):
                    return Pointer(('fn',sym_fn),self.bv(0))
                if re.search(r'^'+re.escape(p)+r' = (?:private|internal) [^\n]*constant ',self.current_ir,re.M):
                    return Pointer(('const_opaque',sym_fn),self.bv(0))
            raise Unsupported('access outside declared allocations: '+p)
        return value
    def _invoke_indirect_call(self, ret_ty, fp_sym, call_args, env):
        p=self.pointer(fp_sym,env)
        if p.is_single:
            if isinstance(p.allocation,tuple) and p.allocation[0]=='fn':
                return self._invoke_callee_summary(ret_ty,p.allocation[1],call_args,env)
            ok=self._record_safety('null_dereference' if p.allocation is None else 'dangling_dereference',f'indirect call through non-function pointer {fp_sym}',self.false)
            return (None if ret_ty=='void' else (Pointer(None,self.bv(0)) if ret_ty=='ptr' else self.bv(0,int(ret_ty[1:])))),ok
        # Multi-branch function pointer: dispatch each reachable ('fn', sym) branch
        live_fn=[]
        bad_guards=[]
        for g,aid,off in p.branches:
            gt=self.true if g is None else g
            if isinstance(aid,tuple) and aid[0]=='fn':
                live_fn.append((gt,aid[1]))
            else:
                if self._is_path_smt_unsat(self.t(K.AND,self._current_path,gt)):
                    bad_guards.append(self.t(K.NOT,gt))
                else:
                    bad_guards.append(self._record_safety('null_dereference' if aid is None else 'dangling_dereference',f'indirect call through invalid pointer branch in {fp_sym}',self.t(K.NOT,gt)))
        if len(live_fn)==1:
            gt,fn_name=live_fn[0]
            val,ok=self._invoke_callee_summary(ret_ty,fn_name,call_args,env)
            return val,self.conjunction([ok]+bad_guards)
        raise Unsupported(f'indirect call with {len(live_fn)} distinct target functions: {fp_sym}')
    def const(self,ty,value,env):
        if ty=='ptr':return self.pointer(value,env)
        return super().const(ty,value,env)
    def _single_access(self,aid,offset,width,align,env=None,branch_guard=None):
        def guard_check(kind, detail, cond):
            gcond = cond if branch_guard is None else self.t(K.IMPLIES, branch_guard, cond)
            self._record_safety(kind, detail, gcond)
            return cond
        if aid is None:
            return guard_check('null_dereference', f'dereference of NULL pointer (width={width})', self.false)
        if not isinstance(aid,int):
            if isinstance(aid,tuple) and aid[0]=='inttoptr' and branch_guard is None and width>0:
                raise Unsupported('unsupported instruction: forged inttoptr pointer dereference')
            if width==0 and isinstance(aid,tuple) and aid[0]=='dangling' and isinstance(aid[1],int) and aid[1]>0:
                al_ok = self.true if (align in [1,2,4,8,16,32,64,128] and (aid[1] % align == 0)) else self.false
                return guard_check('alignment_violation', f'misaligned zero-size dangling pointer {aid} (align={align})', al_ok)
            return guard_check('dangling_dereference', f'dereference of dangling pointer {aid} (width={width})', self.false)
        region=(env['__regions__'] if env is not None else self.allocations)[aid]
        size=region['bytes']
        if align not in [1,2,4,8,16,32,64,128]:raise Unsupported('unsupported memory alignment')
        if width>size:
            return guard_check('out_of_bounds', f'access width {width} exceeds allocation {aid} size {size}', self.false)
        if align>region.get('alignment',16):
            return guard_check('alignment_violation', f'access alignment {align} exceeds allocation {aid} alignment {region.get("alignment",16)}', self.false)
        live=env['__live__'][aid] if env is not None else self.true
        live_ok=guard_check('use_after_free', f'access to freed/dead allocation {aid}', live)
        oob_ok=guard_check('out_of_bounds', f'access offset out of bounds on allocation {aid} (size={size}, width={width})', self.t(K.BITVECTOR_ULE,offset,self.bv(size-width)))
        sym_sz=region.get('sym_size')
        if sym_sz is not None:
            sym_oob=self.t(K.AND,self.t(K.BITVECTOR_UGE,sym_sz,self.bv(width)),self.t(K.BITVECTOR_ULE,offset,self.t(K.BITVECTOR_SUB,sym_sz,self.bv(width))))
            oob_ok=self.t(K.AND,oob_ok,guard_check('out_of_bounds', f'access offset exceeds symbolic heap allocation {aid} size (width={width})', sym_oob))
        if align==1:
            align_ok=self.true
        else:
            k_bits=align.bit_length()-1
            low_bits=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,k_bits-1,0),offset)
            align_ok=guard_check('alignment_violation', f'misaligned access (align={align}) on allocation {aid}', self.t(K.EQUAL,low_bits,self.bv(0,k_bits)))
        return self.t(K.AND,live_ok,oob_ok,align_ok)
    def access(self,p,width,align,env=None):
        if p.is_single:return self._single_access(p.allocation,p.offset,width,align,env)
        if align not in [1,2,4,8,16,32,64,128]:raise Unsupported('unsupported memory alignment')
        guards=[]
        for g,aid,off in p.branches:
            gt=self.true if g is None else g
            if aid is None:
                guards.append(self._record_safety('null_dereference', f'nullable pointer dereference (width={width})', self.t(K.NOT,gt)))
            elif not isinstance(aid,int):
                if width==0 and isinstance(aid,tuple) and aid[0]=='dangling' and isinstance(aid[1],int) and aid[1]>0 and (aid[1] % align == 0):
                    continue
                guards.append(self._record_safety('dangling_dereference', f'dangling pointer {aid} dereference (width={width})', self.t(K.NOT,gt)))
            else:
                guards.append(self.t(K.IMPLIES,gt,self._single_access(aid,off,width,align,env,branch_guard=gt)))
        return self.conjunction(guards)
    def _single_read_safe(self,aid,offset,width,env,branch_guard=None):
        def guard_check(kind, detail, cond):
            gcond = cond if branch_guard is None else self.t(K.IMPLIES, branch_guard, cond)
            self._record_safety(kind, detail, gcond)
            return cond
        if not isinstance(aid,int):return self.false
        if 'readnone' in env['__regions__'][aid]['attrs']:
            return guard_check('readonly_or_readnone_violation', f'read from readnone allocation {aid}', self.false)
        if env['__regions__'][aid].get('const_bytes') is not None:
            return self.true
        constant=self.s.simplify(offset)
        if constant.isBitVectorValue():
            start=int(constant.getBitVectorValue(10))
            if start+width>len(env['__initialized__'][aid]):
                return guard_check('out_of_bounds', f'read past end of allocation {aid}', self.false)
            return guard_check('uninitialized_read', f'read of uninitialized memory at allocation {aid} offset {start}..{start+width}', self.conjunction(env['__initialized__'][aid][start:start+width]))
        if all(x == self.true for x in env['__initialized__'][aid]):
            return self.true
        guards=[]
        for j,initialized in enumerate(env['__initialized__'][aid]):
            touched=self.disjunction([self.t(K.EQUAL,offset,self.bv(j-k)) for k in range(width)])
            guards.append(self.t(K.OR,self.t(K.NOT,touched),initialized))
        return guard_check('uninitialized_read', f'symbolic read of potentially uninitialized byte in allocation {aid}', self.conjunction(guards))
    def read_safe(self,p,width,env):
        if p.is_single:return self._single_read_safe(p.allocation,p.offset,width,env)
        guards=[]
        for g,aid,off in p.branches:
            if not isinstance(aid,int):continue
            gt=self.true if g is None else g
            guards.append(self.t(K.IMPLIES,gt,self._single_read_safe(aid,off,width,env,branch_guard=gt)))
        return self.conjunction(guards)
    def _const_table_lookup(self, aid, const_bytes, offset, width, align, slice_bounds=None):
        """Exact standard SMT-LIB 2.6 QF_ABV / QF_BV lookup into an immutable constant table."""
        step = align if (align > 1 and len(const_bytes) > 512) else 1
        lo_b, hi_b = slice_bounds if slice_bounds is not None else (0, len(const_bytes))
        lo_b = max(0, lo_b); hi_b = min(len(const_bytes), hi_b)
        if width == 1 and step == 1 and slice_bounds is None and 64 < len(const_bytes) <= 512:
            # Standard SMT-LIB 2.6 QF_ABV axiomatized array keyed by exact immutable byte content:
            # 1 AST node per lookup (instead of 256-deep nested ITEs), exact for every index 0..len-1,
            # zero cross-table collision across C vs Rust, and independently replayable in cvc5.
            tbl = self._const_abv_arrays.get(const_bytes)
            if tbl is None:
                h = hashlib.sha256(const_bytes).hexdigest()[:12]
                arr_sort = self.s.mkArraySort(self.s.mkBitVectorSort(64), self.s.mkBitVectorSort(8))
                tbl = self.s.mkConst(arr_sort, f'const_tbl_{h}')
                self._const_abv_arrays[const_bytes] = tbl
                self._const_table_decls.append((tbl, const_bytes))
                for j, bv_val in enumerate(const_bytes):
                    self._const_table_axioms.append(
                        self.t(K.EQUAL, self.t(K.SELECT, tbl, self.bv(j, 64)), self.bv(bv_val, 8))
                    )
            return self.t(K.SELECT, tbl, offset)
        key = ('tbl', const_bytes, width, step, lo_b, hi_b)
        grouped = self._const_array_cache.get(key)
        if grouped is None:
            by_val = {}
            start_j = lo_b if (step == 1 or lo_b % step == 0) else (lo_b + (step - (lo_b % step)))
            for j in range(start_j, hi_b - width + 1, step):
                val = int.from_bytes(const_bytes[j:j + width], 'little')
                if val != 0:
                    by_val.setdefault(val, []).append(j)
            grouped = []
            for val, offs in sorted(by_val.items()):
                runs = []
                r_start = offs[0]; r_end = offs[0]
                for x in offs[1:]:
                    if x == r_end + step:
                        r_end = x
                    else:
                        runs.append((r_start, r_end))
                        r_start = r_end = x
                runs.append((r_start, r_end))
                grouped.append((val, runs))
            self._const_array_cache[key] = grouped
        acc = self.bv(0, width * 8)
        for val, runs in grouped:
            parts = []
            for lo, hi in runs:
                if lo == hi:
                    parts.append(self.t(K.EQUAL, offset, self.bv(lo, 64)))
                else:
                    rng_c = self.t(K.AND, self.t(K.BITVECTOR_UGE, offset, self.bv(lo, 64)), self.t(K.BITVECTOR_ULE, offset, self.bv(hi, 64)))
                    if step > 1 and (step & (step - 1)) == 0:
                        k_bits = step.bit_length() - 1
                        low_b = self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT, k_bits - 1, 0), offset)
                        rem_c = self.t(K.EQUAL, low_b, self.bv(lo & (step - 1), k_bits))
                        rng_c = self.t(K.AND, rng_c, rem_c)
                    elif step > 1:
                        rem_c = self.t(K.EQUAL, self.t(K.BITVECTOR_UREM, offset, self.bv(step, 64)), self.bv(lo % step, 64))
                        rng_c = self.t(K.AND, rng_c, rem_c)
                    parts.append(rng_c)
            acc = self.t(K.ITE, self.disjunction(parts), self.bv(val, width * 8), acc)
        return acc

    def _single_read(self,aid,offset,width,env,align=1,slice_bounds=None):
        data=env['__memory__'][aid];value=self.bv(0,width*8)
        constant=self.s.simplify(offset)
        if constant.isBitVectorValue():
            start=int(constant.getBitVectorValue(10));chunk=data[start:start+width]
            if len(chunk)!=width:return value
            return chunk[0] if width==1 else self.t(K.BITVECTOR_CONCAT,*reversed(chunk))
        region=env['__regions__'][aid]
        const_bytes=region.get('const_bytes')
        if const_bytes is not None and len(const_bytes) > 64:
            # A base literal in an offset expression is not a proof of
            # range. Keep the entire table unless the caller proved a bound.
            return self._const_table_lookup(aid,const_bytes,offset,width,align,slice_bounds=slice_bounds)
        init_arr=env['__initialized__'][aid]
        for j in reversed(range(len(data)-width+1)):
            # Skip provably uninitialized byte positions: any reachable read of an
            # uninitialized byte is caught by read_safe / _last_load_np, so skipping
            # dead uninitialized tail slots of large stack arrays (e.g. char line[200])
            # is 100% sound and dramatically shrinks SMT formulas.
            if any(init_arr[j+k]==self.false for k in range(width)):
                continue
            chunk=data[j] if width==1 else self.t(K.BITVECTOR_CONCAT,*reversed(data[j:j+width]))
            value=self.t(K.ITE,self.t(K.EQUAL,offset,self.bv(j)),chunk,value)
        return value
    def read(self,p,width,env,align=1):
        if p.is_single:return self._single_read(p.allocation,p.offset,width,env,align=align)
        value=self.bv(0,width*8)
        for g,aid,off in reversed(p.branches):
            if not isinstance(aid,int):continue
            branch_val=self._single_read(aid,off,width,env,align=align)
            value=branch_val if g is None else self.t(K.ITE,g,branch_val,value)
        return value
    def _finite_heap_read(self,p,width,env):
        # CEGAR for a scalar load with a large backing array but few live
        # offsets. Each SAT witness refutes the current offset set. Only use
        # the reduced mux after UNSAT. The exported safety query must also
        # prove that every reachable offset selected one of these cases.
        # Keep access, alignment, initializedness and alias checks on the
        # original pointer. Never carry data or models across heap states.
        if not p.is_single or p.branches[0][0] is not None or not self._smt_pruning_enabled:
            return None
        aid=p.allocation
        reg=env['__regions__'][aid]
        if (not reg.get('heap') or reg['bytes']<64 or
                self.s.simplify(p.offset).isBitVectorValue() or
                any(k==aid for k,_ in env.get('__ptr_slots__',{}))):
            return None
        offsets=set()
        more=self._current_path
        try:
            self.s.setOption('tlimit-per',str(self._smt_prune_tlimit_ms))
            for _ in range(5):
                if self._side_smt_prune_queries>=self._smt_prune_limit:
                    return None
                self._side_smt_prune_queries+=1
                self._solver_stats['smt_prune_queries']+=1
                reply=self.s.checkSatAssuming(more)
                if reply.isUnsat() and offsets:
                    values=[]
                    for index in sorted(offsets):
                        off=self.bv(index)
                        values.append((self.t(K.EQUAL,p.offset,off),self._single_read(aid,off,width,env)))
                    data=values[-1][1]
                    for hit,chunk in reversed(values[:-1]):
                        data=self.t(K.ITE,hit,chunk,data)
                    guard=self.disjunction([hit for hit,_ in values])
                    return data,self._record_safety('offset_coverage',
                            'every load must select an enumerated heap offset',guard)
                if not reply.isSat() or len(offsets)==4:
                    return None
                model=self.s.getValue(p.offset)
                if not model.isBitVectorValue():
                    return None
                index=int(model.getBitVectorValue(10))
                if index+width>reg['bytes'] or index in offsets:
                    return None
                offsets.add(index)
                more=self.t(K.AND,more,self.t(K.DISTINCT,p.offset,model))
        finally:
            self.s.setOption('tlimit-per',str(self._timeout_ms))
        return None
    def _single_read_init(self,aid,offset,env):
        if not isinstance(aid,int):return self.false
        init_arr=env['__initialized__'][aid]
        constant=self.s.simplify(offset)
        if constant.isBitVectorValue():
            start=int(constant.getBitVectorValue(10))
            return init_arr[start] if 0<=start<len(init_arr) else self.false
        value=self.false
        for j in reversed(range(len(init_arr))):
            value=self.t(K.ITE,self.t(K.EQUAL,offset,self.bv(j)),init_arr[j],value)
        return value
    def read_init(self,p,env):
        if p.is_single:return self._single_read_init(p.allocation,p.offset,env)
        value=self.false
        for g,aid,off in reversed(p.branches):
            if not isinstance(aid,int):continue
            branch_val=self._single_read_init(aid,off,env)
            value=branch_val if g is None else self.t(K.ITE,g,branch_val,value)
        return value
    def _fill_range(self,dest,length,byte,env,attrs):
        """One ITE per destination byte. Bounds are mathematical, not a scan budget."""
        aid=dest.allocation
        region=env['__regions__'][aid]
        if any(slot==aid for slot,_ in env.get('__ptr_slots__',{})):
            raise Unsupported('symbolic fill intersects a pointer-bearing allocation')
        begin=dest.offset
        limit=self.bv(region['bytes'])
        guards=[self.access(dest,0,1,env)]
        for extent in re.findall(r'dereferenceable(?:_or_null)?\((\d+)\)',attrs):
            guards.append(self.access(dest,int(extent),1,env))
        for align in re.findall(r'align (\d+)',attrs):
            guards.append(self.access(dest,0,int(align),env))
        # begin <= limit and length <= limit - begin exclude unsigned wrap.
        for bound in [limit]+([region['sym_size']] if region.get('sym_size') is not None else []):
            valid=self.t(K.AND,self.t(K.BITVECTOR_ULE,begin,bound),
                         self.t(K.BITVECTOR_ULE,length,self.t(K.BITVECTOR_SUB,bound,begin)))
            guards.append(self._record_safety('out_of_bounds','fill extends beyond destination',valid))
        if not region['mutable'] or any(a in region['attrs'] for a in ('readonly','readnone')):
            guards.append(self._record_safety('readonly_write','symbolic fill of immutable region',
                                                self.t(K.EQUAL,length,self.bv(0))))
        cells,initialized=env['__memory__'][aid],env['__initialized__'][aid]
        end=self.t(K.BITVECTOR_ADD,begin,length)
        for j,old in enumerate(cells):
            active=self.t(K.AND,self.t(K.BITVECTOR_ULE,begin,self.bv(j)),
                          self.t(K.BITVECTOR_ULT,self.bv(j),end))
            cells[j]=self.t(K.ITE,active,byte,old)
            initialized[j]=self.t(K.OR,active,initialized[j])
        return self.conjunction(guards)

    def _single_write(self,aid,offset,value,width,env,init_flag=None):
        data=env['__memory__'][aid]
        init_val=self.true if init_flag is None else init_flag
        constant=self.s.simplify(offset)
        if constant.isBitVectorValue():
            start=int(constant.getBitVectorValue(10))
            if start+width>len(data):return self.false
            for k in range(width):
                data[start+k]=value if width==1 else self.extract(8*k+7,8*k,value)
                env['__initialized__'][aid][start+k]=init_val
            region=env['__regions__'][aid]
            ok_w=self.true if region['mutable'] and not any(x in region['attrs'] for x in ['readonly','readnone']) else self.false
            return self._record_safety('readonly_write', f'write to readonly/immutable allocation {aid}', ok_w)
        for j in range(len(data)):
            term=data[j]
            for k in range(width):
                byte=value if width==1 else self.extract(8*k+7,8*k,value)
                term=self.t(K.ITE,self.t(K.EQUAL,offset,self.bv(j-k)),byte,term)
            data[j]=term
            touched=self.disjunction([self.t(K.EQUAL,offset,self.bv(j-k)) for k in range(width)])
            env['__initialized__'][aid][j]=self.t(K.OR,env['__initialized__'][aid][j],touched) if init_flag is None else self.t(K.ITE,touched,init_val,env['__initialized__'][aid][j])
        region=env['__regions__'][aid]
        ok_w=self.true if region['mutable'] and not any(x in region['attrs'] for x in ['readonly','readnone']) else self.false
        return self._record_safety('readonly_write', f'write to readonly/immutable allocation {aid}', ok_w)
    def write(self,p,value,width,env,init_flag=None):
        if p.is_single:return self._single_write(p.allocation,p.offset,value,width,env,init_flag=init_flag)
        guards=[]
        for g,aid,off in p.branches:
            gt=self.true if g is None else g
            if not isinstance(aid,int):
                guards.append(self.t(K.NOT,gt))
                continue
            if g is None:
                guards.append(self._single_write(aid,off,value,width,env,init_flag=init_flag))
            else:
                old_mem=list(env['__memory__'][aid])
                old_init=list(env['__initialized__'][aid])
                ok_b=self._single_write(aid,off,value,width,env,init_flag=init_flag)
                env['__memory__'][aid]=[self.t(K.ITE,gt,nb,ob) for nb,ob in zip(env['__memory__'][aid],old_mem)]
                env['__initialized__'][aid]=[self.t(K.ITE,gt,ni,oi) for ni,oi in zip(env['__initialized__'][aid],old_init)]
                guards.append(self.t(K.IMPLIES,gt,ok_b))
        return self.conjunction(guards)
    def _heap_alloc(self, size, align, zeroed, env, sym_size=None, allocator="c"):
        if not self.advanced_memory:
            raise Unsupported('bounded heap allocation requires advanced memory mode')
        if align not in [1,2,4,8,16,32,64,128] or not 0<size<=2048:
            raise Unsupported('bounded heap allocation requires 1..2048 constant bytes and bounded power-of-two alignment')
        if sum(x['bytes'] for x in env['__regions__'] if x.get('heap'))+size>8192:
            raise Unsupported('bounded heap memory budget exceeded')
        aid=len(env['__regions__'])
        reg={'bytes':size,'mutable':True,'alignment':align,'attrs':'','stack':False,'heap':True,'allocator':allocator,'origin':f'heap_{aid}'}
        if sym_size is not None:
            reg['sym_size']=sym_size
        env['__regions__'].append(reg)
        env['__memory__'].append([self.bv(0,8) for _ in range(size)])
        env['__initialized__'].append([self.true if zeroed else self.false for _ in range(size)])
        env['__live__'].append(self.true)
        ok=self.true
        if sym_size is not None:
            ok=self.t(K.AND,self.t(K.BITVECTOR_UGE,sym_size,self.bv(1,64)),self.t(K.BITVECTOR_ULE,sym_size,self.bv(size,64)))
        return Pointer(aid,self.bv(0)),ok
    def _prove_sym_upper_bound(self, sym_sz, hint_max=None):
        sv=self.s.simplify(sym_sz)
        if sv.isBitVectorValue():
            return int(sv.getBitVectorValue(10))
        cands=[]
        if hint_max is not None and 1<=hint_max<=2048:
            cands.append(hint_max)
        for b in (4,8,16,32,64,128,256,512,1024):
            if b not in cands:
                cands.append(b)
        cands.sort()
        cur_p=self._current_path
        # Dedicated SMT check (never throttled by branch-pruning budget)
        pre_f=self.precondition('all')
        for b in cands:
            q=self.t(K.AND,pre_f,cur_p,self.t(K.BITVECTOR_UGT,sym_sz,self.bv(b,64)))
            sq=self.s.simplify(q)
            if sq==self.false:
                return b
            self.s.push()
            try:
                self.s.assertFormula(sq)
                r=self.s.checkSat()
                if r.isUnsat():
                    return b
            finally:
                self.s.pop()
        raise Unsupported('unbounded symbolic heap allocation size')
    def _heap_free(self, p, env, expected_size=None, expected_align=None, expected_sym_size=None):
        guards=[]
        for g,aid,off in p.branches:
            gt=self.true if g is None else g
            if aid is None:
                # C free(NULL) is a valid no-op; Rust __rust_dealloc requires nonnull.
                if expected_size is not None or expected_sym_size is not None:
                    guards.append(self._record_safety('null_dereference', 'Rust __rust_dealloc called with NULL pointer', self.t(K.NOT,gt)))
                continue
            if not isinstance(aid,int):
                guards.append(self._record_safety('dangling_dereference', f'free/dealloc called with dangling pointer {aid}', self.t(K.NOT,gt)))
                continue
            reg=env['__regions__'][aid]
            if not reg.get('heap',False):
                guards.append(self._record_safety('invalid_free', f'free/dealloc of non-heap allocation {aid}', self.t(K.NOT,gt)))
                continue
            family = 'rust' if expected_size is not None or expected_sym_size is not None else 'c'
            if reg.get('allocator',family)!=family:
                guards.append(self._record_safety('invalid_free','allocator/deallocator family mismatch',self.t(K.NOT,gt)))
                continue
            reg_sz_term=reg.get('sym_size')
            if expected_sym_size is not None:
                actual_sz=reg_sz_term if reg_sz_term is not None else self.bv(reg['bytes'],64)
                sz_ok=self.t(K.EQUAL,expected_sym_size,actual_sz)
                self._record_safety('heap_layout_mismatch', f'__rust_dealloc symbolic size mismatch on allocation {aid}', sz_ok if g is None else self.t(K.IMPLIES,gt,sz_ok))
                guards.append(sz_ok if g is None else self.t(K.IMPLIES,gt,sz_ok))
            elif expected_size is not None:
                if reg_sz_term is not None:
                    sz_ok=self.t(K.EQUAL,self.bv(expected_size,64),reg_sz_term)
                    self._record_safety('heap_layout_mismatch', f'__rust_dealloc size {expected_size} != symbolic allocated size on {aid}', sz_ok if g is None else self.t(K.IMPLIES,gt,sz_ok))
                    guards.append(sz_ok if g is None else self.t(K.IMPLIES,gt,sz_ok))
                elif reg['bytes']!=expected_size:
                    guards.append(self._record_safety('heap_layout_mismatch', f'__rust_dealloc size {expected_size} != allocated size {reg["bytes"]}', self.t(K.NOT,gt)))
                    continue
            if expected_align is not None:
                reg_al_sym=reg.get('sym_align')
                if reg_al_sym is not None:
                    al_ok=self.t(K.EQUAL,self.bv(expected_align,64),reg_al_sym)
                    self._record_safety('heap_layout_mismatch', f'__rust_dealloc align {expected_align} != symbolic allocated align on {aid}', al_ok if g is None else self.t(K.IMPLIES,gt,al_ok))
                    guards.append(al_ok if g is None else self.t(K.IMPLIES,gt,al_ok))
                elif reg.get('alignment')!=expected_align:
                    guards.append(self._record_safety('heap_layout_mismatch', f'__rust_dealloc align {expected_align} != allocated align {reg.get("alignment")}', self.t(K.NOT,gt)))
                    continue
            live_ok=env['__live__'][aid]
            off_ok=self.t(K.EQUAL,off,self.bv(0))
            self._record_safety('double_free', f'double-free of heap allocation {aid}', live_ok if g is None else self.t(K.IMPLIES,gt,live_ok))
            self._record_safety('invalid_free', f'free of interior pointer into heap allocation {aid}', off_ok if g is None else self.t(K.IMPLIES,gt,off_ok))
            ok_b=self.t(K.AND,live_ok,off_ok)
            guards.append(ok_b if g is None else self.t(K.IMPLIES,gt,ok_b))
            env['__live__'][aid]=self.false if g is None else self.t(K.AND,env['__live__'][aid],self.t(K.NOT,gt))
        return self.conjunction(guards)
    def _heap_realloc(self, p, new_size, align, env, expected_old_size=None, expected_old_sym_size=None, sym_new_size=None):
        if not self.advanced_memory:
            raise Unsupported('bounded heap realloc requires advanced memory mode')
        if align not in [1,2,4,8,16,32,64,128] or not 0<new_size<=2048:
            raise Unsupported('bounded heap realloc requires 1..2048 constant bytes and power-of-two alignment')
        if sum(x['bytes'] for x in env['__regions__'] if x.get('heap'))+new_size>8192:
            raise Unsupported('bounded heap memory budget exceeded')
        new_aid=len(env['__regions__'])
        new_reg={'bytes':new_size,'mutable':True,'alignment':align,'attrs':'','stack':False,'heap':True,'origin':f'heap_realloc_{new_aid}'}
        if sym_new_size is not None:
            new_reg['sym_size']=sym_new_size
        env['__regions__'].append(new_reg)
        new_mem=[self.bv(0,8) for _ in range(new_size)]
        new_init=[self.false for _ in range(new_size)]
        guards=[]
        if sym_new_size is not None:
            guards.append(self.t(K.AND,self.t(K.BITVECTOR_UGE,sym_new_size,self.bv(1,64)),self.t(K.BITVECTOR_ULE,sym_new_size,self.bv(new_size,64))))
        slots=env.setdefault('__ptr_slots__',{})
        is_rust=(expected_old_size is not None or expected_old_sym_size is not None)
        new_reg['allocator']='rust' if is_rust else 'c'
        for g,aid,off in p.branches:
            gt=self.true if g is None else g
            if aid is None:
                if is_rust:
                    guards.append(self._record_safety('null_dereference', 'Rust __rust_realloc called with NULL pointer', self.t(K.NOT,gt)))
                continue
            if not isinstance(aid,int):
                guards.append(self._record_safety('dangling_dereference', f'realloc called with dangling pointer {aid}', self.t(K.NOT,gt)))
                continue
            reg=env['__regions__'][aid]
            if not reg.get('heap',False):
                guards.append(self._record_safety('invalid_free', f'realloc of non-heap allocation {aid}', self.t(K.NOT,gt)))
                continue
            if reg.get('allocator',new_reg['allocator'])!=new_reg['allocator']:
                guards.append(self._record_safety('invalid_free','realloc allocator mismatch',self.t(K.NOT,gt)))
                continue
            reg_sz_term=reg.get('sym_size')
            if expected_old_sym_size is not None:
                actual_sz=reg_sz_term if reg_sz_term is not None else self.bv(reg['bytes'],64)
                sz_ok=self.t(K.EQUAL,expected_old_sym_size,actual_sz)
                self._record_safety('heap_layout_mismatch', f'__rust_realloc symbolic old_size mismatch on allocation {aid}', sz_ok if g is None else self.t(K.IMPLIES,gt,sz_ok))
                guards.append(sz_ok if g is None else self.t(K.IMPLIES,gt,sz_ok))
            elif expected_old_size is not None:
                if reg_sz_term is not None:
                    sz_ok=self.t(K.EQUAL,self.bv(expected_old_size,64),reg_sz_term)
                    self._record_safety('heap_layout_mismatch', f'__rust_realloc old_size {expected_old_size} != symbolic allocated size on {aid}', sz_ok if g is None else self.t(K.IMPLIES,gt,sz_ok))
                    guards.append(sz_ok if g is None else self.t(K.IMPLIES,gt,sz_ok))
                elif reg['bytes']!=expected_old_size:
                    guards.append(self._record_safety('heap_layout_mismatch', f'__rust_realloc old_size {expected_old_size} != allocated size {reg["bytes"]}', self.t(K.NOT,gt)))
                    continue
            if is_rust:
                reg_al_sym=reg.get('sym_align')
                if reg_al_sym is not None:
                    al_ok=self.t(K.EQUAL,self.bv(align,64),reg_al_sym)
                    self._record_safety('heap_layout_mismatch', f'__rust_realloc align {align} != symbolic allocated align on {aid}', al_ok if g is None else self.t(K.IMPLIES,gt,al_ok))
                    guards.append(al_ok if g is None else self.t(K.IMPLIES,gt,al_ok))
                elif reg.get('alignment')!=align:
                    guards.append(self._record_safety('heap_layout_mismatch', f'__rust_realloc align {align} != allocated align {reg.get("alignment")}', self.t(K.NOT,gt)))
                    continue
            live_ok=env['__live__'][aid]
            off_ok=self.t(K.EQUAL,off,self.bv(0))
            self._record_safety('use_after_free', f'realloc of already-freed heap allocation {aid}', live_ok if g is None else self.t(K.IMPLIES,gt,live_ok))
            self._record_safety('invalid_free', f'realloc of interior pointer into heap allocation {aid}', off_ok if g is None else self.t(K.IMPLIES,gt,off_ok))
            ok_b=self.t(K.AND,live_ok,off_ok)
            guards.append(ok_b if g is None else self.t(K.IMPLIES,gt,ok_b))
            copy_n=min(reg['bytes'],new_size)
            for k in range(copy_n):
                old_b=env['__memory__'][aid][k]
                old_i=env['__initialized__'][aid][k]
                in_old=self.true if reg_sz_term is None else self.t(K.BITVECTOR_ULT,self.bv(k,64),reg_sz_term)
                in_new=self.true if sym_new_size is None else self.t(K.BITVECTOR_ULT,self.bv(k,64),sym_new_size)
                copy_k=self.t(K.AND,gt,in_old,in_new)
                if copy_k==self.true:
                    new_mem[k]=old_b
                    new_init[k]=old_i
                elif copy_k!=self.false:
                    new_mem[k]=self.t(K.ITE,copy_k,old_b,new_mem[k])
                    new_init[k]=self.t(K.ITE,copy_k,old_i,new_init[k])
            for (s_aid,s_off),s_ptr in list(slots.items()):
                if s_aid==aid and s_off+8<=copy_n:
                    # Provenance survives only a complete copy of the pointer slot.
                    copied=gt
                    for bound in (reg_sz_term,sym_new_size):
                        if bound is not None:
                            copied=self.t(K.AND,copied,self.t(K.BITVECTOR_ULE,self.bv(s_off+8,64),bound))
                    prev=slots.get((new_aid,s_off),self._undef_pointer())
                    slots[(new_aid,s_off)]=s_ptr if copied==self.true else self._merge_pointers(copied,s_ptr,prev)
            # Invalidate old allocation so any subsequent access via stale pointer triggers UAF
            env['__live__'][aid]=self.false if g is None else self.t(K.AND,env['__live__'][aid],self.t(K.NOT,gt))
        env['__memory__'].append(new_mem)
        env['__initialized__'].append(new_init)
        env['__live__'].append(self.true)
        return Pointer(new_aid,self.bv(0)),self.conjunction(guards)
    def _gep_apply(self, p, delta_128, flags, env, extra_ok=None):
        inb = 'inbounds' in flags
        if p.is_single:
            if not isinstance(p.allocation,int):
                ok=self.t(K.EQUAL,delta_128,self.bv(0,128)) if (p.allocation is None and inb) else (self.false if inb else self.true)
                return p,ok
            reg=env['__regions__'][p.allocation]
            start=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),p.offset)
            total=self.t(K.BITVECTOR_ADD,start,delta_128)
            if inb:
                ok=self.t(K.BITVECTOR_ULE,total,self.bv(reg['bytes'],128))
                if reg.get('sym_size') is not None:
                    ssz128=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),reg['sym_size'])
                    ok=self.t(K.AND,ok,self.t(K.BITVECTOR_ULE,total,ssz128))
            else:
                ok=self.true
            if extra_ok is not None:ok=self.t(K.AND,ok,extra_ok)
            return Pointer(p.allocation,self.extract(63,0,total)),ok
        new_branches=[];guards=[]
        for g,aid,off in p.branches:
            gt=self.true if g is None else g
            if aid is None:
                ok_b=self.t(K.EQUAL,delta_128,self.bv(0,128)) if inb else self.true
                new_branches.append((g,None,off))
                guards.append(self.t(K.IMPLIES,gt,ok_b))
            elif not isinstance(aid,int):
                ok_b=self.false if inb else self.true
                new_branches.append((g,aid,off))
                guards.append(self.t(K.IMPLIES,gt,ok_b))
            else:
                reg=env['__regions__'][aid]
                start=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),off)
                total=self.t(K.BITVECTOR_ADD,start,delta_128)
                if inb:
                    ok_b=self.t(K.BITVECTOR_ULE,total,self.bv(reg['bytes'],128))
                    if reg.get('sym_size') is not None:
                        ssz128=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),reg['sym_size'])
                        ok_b=self.t(K.AND,ok_b,self.t(K.BITVECTOR_ULE,total,ssz128))
                else:
                    ok_b=self.true
                if extra_ok is not None:ok_b=self.t(K.AND,ok_b,extra_ok)
                new_branches.append((g,aid,self.extract(63,0,total)))
                guards.append(self.t(K.IMPLIES,gt,ok_b))
        return Pointer(None,self.bv(0),branches=new_branches),self.conjunction(guards)
    def _compare_pointers(self, pred, pa, pb):
        if pa.is_single and pb.is_single and pa.allocation==pb.allocation:
            if not isinstance(pa.allocation,int):
                if isinstance(pa.allocation,tuple) and pa.allocation[0]=='inttoptr':
                    kind={'eq':K.EQUAL,'ne':K.DISTINCT,'ult':K.BITVECTOR_ULT,'ule':K.BITVECTOR_ULE,'ugt':K.BITVECTOR_UGT,'uge':K.BITVECTOR_UGE}[pred]
                    return self.t(kind,self.t(K.BITVECTOR_ADD,pa.allocation[1],pa.offset),self.t(K.BITVECTOR_ADD,pb.allocation[1],pb.offset))
                return self.true if pred in {'eq','ule','uge'} else self.false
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
                elif isinstance(aida,tuple) and aida[0]=='inttoptr' and aidb is None and pred in {'eq','ne'}:
                    bres=self.t(K.EQUAL if pred=='eq' else K.DISTINCT,aida[1],self.bv(0,64))
                elif isinstance(aidb,tuple) and aidb[0]=='inttoptr' and aida is None and pred in {'eq','ne'}:
                    bres=self.t(K.EQUAL if pred=='eq' else K.DISTINCT,aidb[1],self.bv(0,64))
                else:
                    if pred=='eq':bres=self.false
                    elif pred=='ne':bres=self.true
                    elif aida is None:bres=self.true if pred in {'ult','ule'} else self.false
                    elif aidb is None:bres=self.true if pred in {'ugt','uge'} else self.false
                    else:raise Unsupported('cross-allocation relational pointer comparison requires address order')
                terms.append(self.t(K.AND,gp,bres))
        return self.disjunction(terms)
    def clean(self,line):
        line=re.sub(r',\s*!(?:tbaa|alias\.scope|noalias|nontemporal|llvm\.access\.group|dbg|noundef|nonnull|align|dereferenceable|llvm\.loop|prof|unpredictable|invariant\.load|nosanitize|captures)\s*!\d+','',line).strip()
        # LLVM 19+ call-argument range(...) attribute is an optimizer hint; strip it cleanly without assuming any input restriction.
        line=re.sub(r'\brange\(i\d+\s+-?\d+,\s*-?\d+\)\s*','',line)
        if '!' in line:raise Unsupported('unsupported memory metadata: '+line)
        return line
    def statement(self,line,env):
        if re.match(r'%[-\w.$]+ = load ',line) and ', !range !' in line:return None
        # This marker only declares an optimization alias scope. No alias facts
        # are imported: all accesses still use the explicit allocation model.
        if re.fullmatch(r'(?:tail )?call void @llvm\.experimental\.noalias\.scope\.decl\(metadata !\d+\)(?: #\d+)?(?:,\s*![\w.]+\s*!\d+)*',line):return self.true
        line=self.clean(line)
        m=re.fullmatch(r'(%[-\w.$]+) = alloca (i8|i16|i32|i64|i128|double|ptr|%(?:"[^"]+"|[-\w.$]+)|\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}|\[\d+ x (?:i(?:8|16|32|64|128)|double|ptr|%(?:"[^"]+"|[-\w.$]+)|\{[^{}]*\})\]|\[\d+ x \[\d+ x i(?:8|16|32|64|128)\]\])(?:, i(?:32|64) (\d+))?, align (\d+)',line)
        if m:
            symbol,ty,count,alignment=m.groups();alignment=int(alignment)
            arr2=re.fullmatch(r'\[(\d+) x \[(\d+) x i(\d+)\]\]',ty)
            array=re.fullmatch(r'\[(\d+) x (i(?:8|16|32|64|128)|double|ptr|%(?:"[^"]+"|[-\w.$]+)|\{[^{}]*\})\]',ty)
            if arr2:
                base_size=int(arr2.group(1))*int(arr2.group(2))*int(arr2.group(3))//8
            elif array:
                acnt,aet=int(array.group(1)),array.group(2)
                esz=8 if aet in {'double','ptr'} else (self.layout.supported(aet)['size'] if (aet.startswith('%') or aet.startswith('{')) else int(aet[1:])//8)
                base_size=acnt*esz
            else:
                base_size=8 if ty in {'double','ptr'} else (self.layout.supported(ty)['size'] if (ty.startswith('%') or ty.startswith('{')) else int(ty[1:])//8)
            size=base_size*int(count or 1)
            if alignment not in [1,2,4,8,16,32,64,128] or not 0<size<=2048:raise Unsupported('stack allocation requires 1..2048 constant bytes and bounded power-of-two alignment')
            if sum(x['bytes'] for x in env['__regions__'] if x.get('stack'))+size>4096:raise Unsupported('bounded stack memory budget exceeded')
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
        m=re.fullmatch(r'store ptr (undef|poison|null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+), ptr ([%@][-\w.$]+), align (\d+)',line)
        if m:
            val_sym,dest_sym,alignment=m.groups()
            dest_ptr=self.pointer(dest_sym,env)
            dst_np=env.get('__np__',{}).get(dest_sym,self.true)
            if val_sym in ('undef','poison'):
                val_ptr=self._undef_pointer(val_sym)
                val_np=self.false
            else:
                val_ptr=self.pointer(val_sym,env)
                val_np=env.get('__np__',{}).get(val_sym,self.true)
            def _aid_sentinel(aid):
                if aid is None:return self.bv(0,64)
                if isinstance(aid,tuple):
                    if aid[0]=='inttoptr':return aid[1]
                    if isinstance(aid[1],int):return self.bv(aid[1],64)
                    return self.bv(0,64)
                return self.bv(0x1000,64)
            if val_ptr.is_null_const:sentinel=self.bv(0,64)
            elif len(val_ptr.branches)==1:sentinel=_aid_sentinel(val_ptr.branches[0][1])
            else:
                s_acc=self.bv(0x1000,64)
                for g,aid,_ in reversed(val_ptr.branches):
                    sb=_aid_sentinel(aid)
                    s_acc=sb if g is None else self.t(K.ITE,g,sb,s_acc)
                sentinel=s_acc
            self._statement_handled_np=True
            ok=self.t(K.AND,dst_np,self.access(dest_ptr,8,int(alignment),env),self.write(dest_ptr,sentinel,8,env,init_flag=val_np))
            slots=env.setdefault('__ptr_slots__',{})
            def _store_ptr_slot(aid, off, br_guard):
                if not isinstance(aid,int):return
                co=self.s.simplify(off)
                if co.isBitVectorValue():
                    key=(aid,int(co.getBitVectorValue(10)))
                    old_slot=slots.get(key,Pointer(None,self.bv(0)))
                    slots[key]=val_ptr if br_guard is None else self._merge_pointers(br_guard,val_ptr,old_slot)
                else:
                    reg_sz=env['__regions__'][aid]['bytes']
                    if reg_sz<=256:
                        for s_off in range(0,reg_sz-7,8):
                            hit=self.t(K.EQUAL,off,self.bv(s_off,64))
                            g_eff=hit if br_guard is None else self.t(K.AND,br_guard,hit)
                            key=(aid,s_off)
                            old_slot=slots.get(key,Pointer(None,self.bv(0)))
                            slots[key]=self._merge_pointers(g_eff,val_ptr,old_slot)
            if dest_ptr.is_single:
                _store_ptr_slot(dest_ptr.allocation,dest_ptr.offset,None)
            else:
                for g,aid,off in dest_ptr.branches:
                    _store_ptr_slot(aid,off,g)
            return ok
        m=re.fullmatch(r'store (i8|i16|i24|i32|i40|i48|i56|i64|i72|i80|i88|i96|i104|i112|i120|i128) ([^,]+), ptr ([%@][-\w.$]+), align (\d+)',line)
        if m:
            ty,value,p_sym,alignment=m.groups();width=int(ty[1:])//8;p=self.pointer(p_sym,env)
            val_tok=value.strip()
            dst_np=env.get('__np__',{}).get(p_sym,self.true)
            if val_tok in ('undef','poison'):
                val_bv=self.bv(0,width*8)
                val_np=self.false
            else:
                val_bv=self.const(ty,value,env)
                val_np=env.get('__np__',{}).get(val_tok,self.true)
            if ty=='i64' and val_tok in env.get('__ptr_int_syms__',{}):
                # Propagate exact unmodified pointer provenance (e.g., Rust core::mem::swap / slice::reverse on Vec<T>, Option<Box<T>>)
                val_ptr=env['__ptr_int_syms__'][val_tok]
                slots=env.setdefault('__ptr_slots__',{})
                def _store_i64_ptr_slot(aid, off, br_guard):
                    if not isinstance(aid,int):return
                    co=self.s.simplify(off)
                    if co.isBitVectorValue():
                        key=(aid,int(co.getBitVectorValue(10)))
                        old_slot=slots.get(key,Pointer(None,self.bv(0)))
                        slots[key]=val_ptr if br_guard is None else self._merge_pointers(br_guard,val_ptr,old_slot)
                    else:
                        reg_sz=env['__regions__'][aid]['bytes']
                        if reg_sz<=256:
                            pre_f=self.precondition('all')
                            for s_off in range(0,reg_sz-7,8):
                                hit=self.t(K.EQUAL,off,self.bv(s_off,64))
                                g_eff=hit if br_guard is None else self.t(K.AND,br_guard,hit)
                                q_h=self.s.simplify(self.t(K.AND,pre_f,self._current_path,g_eff))
                                if q_h==self.false:continue
                                self.s.push()
                                try:
                                    self.s.assertFormula(q_h)
                                    is_u=self.s.checkSat().isUnsat()
                                finally:
                                    self.s.pop()
                                if is_u:continue
                                key=(aid,s_off)
                                old_slot=slots.get(key,Pointer(None,self.bv(0)))
                                slots[key]=self._merge_pointers(g_eff,val_ptr,old_slot)
                if p.is_single:
                    _store_i64_ptr_slot(p.allocation,p.offset,None)
                else:
                    for g,aid,off in p.branches:
                        _store_i64_ptr_slot(aid,off,g)
            elif ty=='i64' and val_tok not in ('undef','poison'):
                sv_i64=self.s.simplify(val_bv)
                if sv_i64.isBitVectorValue() and int(sv_i64.getBitVectorValue(10))==0:
                    slots=env.setdefault('__ptr_slots__',{})
                    if p.is_single:
                        co=self.s.simplify(p.offset)
                        if co.isBitVectorValue() and (p.allocation,int(co.getBitVectorValue(10))) in slots:
                            slots[(p.allocation,int(co.getBitVectorValue(10)))]=Pointer(None,self.bv(0))
                    else:
                        for g,aid,off in p.branches:
                            if not isinstance(aid,int):continue
                            co=self.s.simplify(off)
                            if co.isBitVectorValue() and (aid,int(co.getBitVectorValue(10))) in slots:
                                key=(aid,int(co.getBitVectorValue(10)))
                                slots[key]=Pointer(None,self.bv(0)) if g is None else self._merge_pointers(g,Pointer(None,self.bv(0)),slots[key])
            self._statement_handled_np=True
            return self.t(K.AND,dst_np,self.access(p,width,int(alignment),env),self.write(p,val_bv,width,env,init_flag=val_np))
        m=re.fullmatch(r'(?:tail )?call void @llvm\.assume\(i1 ([^)]+)\)(?: #\d+)?',line)
        if m:return self.const('i1',m.group(1),env)
        if re.fullmatch(r'(?:tail )?call void @[-\w.$\x01]*__rust_no_alloc_shim_is_unstable(?:_v\d+)?\(\)(?: #\d+)?',line):
            if not self.advanced_memory:
                raise Unsupported('heap allocation shim requires advanced memory mode')
            return self.true
        m=re.fullmatch(r'(?:tail )?call void @free\(ptr (?:(?:noundef|nonnull|nocapture|noalias|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|captures\([^)]*\))\s+)*(null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+)\)(?: #\d+)?',line)
        if m:return self._heap_free(self.pointer(m.group(1),env),env)
        m=re.fullmatch(r'(?:tail )?call void @[-\w.$\x01]*__rust_dealloc\(ptr (?:(?:noundef|nonnull|nocapture|noalias|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)|captures\([^)]*\))\s+)*(null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+), i64 (?:noundef )?(\d+|%[-\w.$]+), i64 (?:noundef )?(\d+)\)(?: #\d+)?',line)
        if m:
            sz_tok=m.group(2)
            if sz_tok.isdigit():
                return self._heap_free(self.pointer(m.group(1),env),env,expected_size=int(sz_tok),expected_align=int(m.group(3)))
            return self._heap_free(self.pointer(m.group(1),env),env,expected_sym_size=self.const('i64',sz_tok,env),expected_align=int(m.group(3)))
        m=re.fullmatch(r'(?:tail )?call void @llvm\.(memcpy|memmove|memset)\.[\w.]+\((.*)\)(?: #\d+)?',line)
        if m:
            name,args=m.groups();args=split_args(args)
            if len(args)!=4 or args[3] not in {'i1 false','i1 noundef false'}:raise Unsupported('unsupported/volatile memory intrinsic')
            count=re.fullmatch(r'i(?:32|64) (?:noundef )?(\d+)',args[2])
            if not count:
                # Bounded symbolic-length memcpy/memmove/memset (e.g., slice::copy_from_slice, strncpy)
                sm=re.fullmatch(r'(i(?:32|64)) (?:noundef )?(.+)',args[2])
                if not sm or not self.advanced_memory:
                    raise Unsupported('memory intrinsic requires bounded constant length')
                len_ty,len_tok=sm.groups()
                len_term=self.const(len_ty,len_tok,env)
                len64=len_term if len_ty=='i64' else self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,32),len_term)
                len_const=self.s.simplify(len64)
                if len_const.isBitVectorValue() and int(len_const.getBitVectorValue(10))<=2048:
                    n=int(len_const.getBitVectorValue(10))
                else:
                    def ptr_sym_arg(arg):
                        am=re.fullmatch(r'ptr (?:(?:noundef|nonnull|noalias|nofree|readonly|writeonly|writable|captures\([^)]*\)|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*(' + _PTR_OPERAND_RE + r')',arg)
                        if not am:raise Unsupported('memory intrinsic pointer syntax')
                        return self.pointer(am.group(1),env)
                    dest=ptr_sym_arg(args[0])
                    if name=='memset' and dest.is_single and isinstance(dest.allocation,int):
                        am=re.fullmatch(r'i8 (?:noundef )?(.+)',args[1])
                        if not am:raise Unsupported('memory fill value syntax')
                        return self._fill_range(dest,len64,self.const('i8',am[1],env),env,args[0])
                    dest_max=self._remaining_bytes(dest,env,cap=64)
                    len_ub=self._term_const_upper_bound(len64,cap=64)
                    if name=='memset':
                        has_dangling_dest=any(isinstance(a,tuple) and a[0]=='dangling' for _,a,_ in dest.branches)
                        if dest_max<=0 and not has_dangling_dest:
                            raise Unsupported('symbolic memory intrinsic requires bounded destination allocation')
                        max_n=min(dest_max,len_ub)
                        ok=self._record_safety('out_of_bounds',f'symbolic {name} length exceeds bounded destination size {max_n}',self.t(K.BITVECTOR_ULE,len64,self.bv(max_n,64)))
                        am=re.fullmatch(r'i8 (?:noundef )?(.+)',args[1])
                        if not am:raise Unsupported('memory fill value syntax')
                        fill_val=self.const('i8',am.group(1),env)
                        vals=[fill_val]*max_n;inits=None
                    else:
                        src=ptr_sym_arg(args[1])
                        src_max=self._remaining_bytes(src,env,cap=64)
                        has_dangling_dest=any(isinstance(a,tuple) and a[0]=='dangling' for _,a,_ in dest.branches)
                        if dest_max<=0 and not has_dangling_dest:
                            raise Unsupported('symbolic memory intrinsic requires bounded destination allocation')
                        max_n=min(dest_max,src_max,len_ub)
                        ok=self._record_safety('out_of_bounds',f'symbolic {name} length exceeds bounded size {max_n}',self.t(K.BITVECTOR_ULE,len64,self.bv(max_n,64)))
                        rn_checks=[]
                        for br_g,said,_ in src.branches:
                            if isinstance(said,int) and 'readnone' in env['__regions__'][said]['attrs']:
                                rn_checks.append(self._record_safety('readonly_or_readnone_violation',f'memcpy/memmove read from readnone allocation {said}',self.false if br_g is None else self.t(K.NOT,br_g)))
                        ok=self.t(K.AND,ok,self.conjunction(rn_checks))
                        if name=='memcpy':
                            for gs,sa,so in src.branches:
                                for gd,da,do in dest.branches:
                                    if sa is not None and sa==da:
                                        non_ov=self.t(K.OR,self.t(K.EQUAL,len64,self.bv(0,64)),self.t(K.BITVECTOR_ULE,self.t(K.BITVECTOR_ADD,so,len64),do),self.t(K.BITVECTOR_ULE,self.t(K.BITVECTOR_ADD,do,len64),so))
                                        cond=self.true if (gs is None and gd is None) else (gd if gs is None else (gs if gd is None else self.t(K.AND,gs,gd)))
                                        ok=self.t(K.AND,ok,self.t(K.IMPLIES,cond,non_ov))
                        vals=[];inits=[]
                        for j in range(max_n):
                            in_l=self.t(K.BITVECTOR_ULT,self.bv(j,64),len64)
                            if self.s.simplify(in_l)==self.false:
                                vals.append(self.bv(0,8));inits.append(self.true);continue
                            sp=self._offset_pointer(src,self.bv(j,64))
                            ok=self.t(K.AND,ok,self.t(K.IMPLIES,in_l,self.access(sp,1,1,env)))
                            vals.append(self.read(sp,1,env))
                            inits.append(self.read_init(sp,env))
                    for j in range(max_n):
                        in_l=self.t(K.BITVECTOR_ULT,self.bv(j,64),len64)
                        if self.s.simplify(in_l)==self.false:
                            continue
                        dp=self._offset_pointer(dest,self.bv(j,64))
                        ok=self.t(K.AND,ok,self.t(K.IMPLIES,in_l,self.access(dp,1,1,env)))
                        old_v=self.read(dp,1,env);old_i=self.read_init(dp,env)
                        new_v=self.t(K.ITE,in_l,vals[j],old_v)
                        new_i=self.t(K.ITE,in_l,self.true if inits is None else inits[j],old_i)
                        ok=self.t(K.AND,ok,self.t(K.IMPLIES,in_l,self.write(dp,new_v,1,env,init_flag=new_i)))
                    return ok
            else:
                if int(count.group(1))>2048:raise Unsupported('memory intrinsic requires bounded constant length')
                n=int(count.group(1))
            def ptr_arg(arg):
                am=re.fullmatch(r'ptr (?:(?:noundef|nonnull|noalias|nofree|readonly|writeonly|writable|captures\([^)]*\)|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*(' + _PTR_OPERAND_RE + r')',arg)
                if not am:raise Unsupported('memory intrinsic pointer syntax')
                p=self.pointer(am.group(1),env);ok=self.access(p,n,1,env)
                for alignment in re.findall(r'align (\d+)',arg):ok=self.t(K.AND,ok,self.access(p,0,int(alignment),env))
                for extent in re.findall(r'dereferenceable\((\d+)\)',arg):ok=self.t(K.AND,ok,self.access(p,int(extent),1,env))
                return p,ok
            dest,ok=ptr_arg(args[0])
            copied_slots={}
            inits=None
            if name=='memset':
                am=re.fullmatch(r'i8 (?:noundef )?(.+)',args[1])
                if not am:raise Unsupported('memory fill value syntax')
                fill_val=self.const('i8',am.group(1),env)
                vals=[fill_val]*n
                fill_const=self.s.simplify(fill_val)
                if dest.is_single:
                    do_c=self.s.simplify(dest.offset)
                    if do_c.isBitVectorValue():
                        dstart=int(do_c.getBitVectorValue(10))
                        slots=env.setdefault('__ptr_slots__',{})
                        for k in list(slots):
                            if k[0]==dest.allocation and dstart<=k[1]<dstart+n:
                                if fill_const.isBitVectorValue() and int(fill_const.getBitVectorValue(10))==0 and k[1]+8<=dstart+n:
                                    slots[k]=Pointer(None,self.bv(0))
                                else:
                                    slots.pop(k,None)
            else:
                src,valid=ptr_arg(args[1])
                # LLVM memcpy/memmove copies raw bytes including padding/niche undef bytes without UB;
                # initializedness is propagated byte-for-byte so any typed load or observable return of
                # an uninitialized byte is still caught soundly as uninitialized_read.
                rn_checks=[]
                for br_g,said,_ in src.branches:
                    if isinstance(said,int) and 'readnone' in env['__regions__'][said]['attrs']:
                        rn_checks.append(self._record_safety('readonly_or_readnone_violation', f'memcpy/memmove read from readnone allocation {said}', self.false if br_g is None else self.t(K.NOT,br_g)))
                ok=self.t(K.AND,ok,valid,self.conjunction(rn_checks))
                if name=='memcpy' and n:
                    for gs,sa,so in src.branches:
                        for gd,da,do in dest.branches:
                            if sa is not None and sa==da:
                                non_ov=self.t(K.OR,self.t(K.BITVECTOR_ULE,self.t(K.BITVECTOR_ADD,so,self.bv(n)),do),self.t(K.BITVECTOR_ULE,self.t(K.BITVECTOR_ADD,do,self.bv(n)),so))
                                cond=self.true if (gs is None and gd is None) else (gd if gs is None else (gs if gd is None else self.t(K.AND,gs,gd)))
                                ok=self.t(K.AND,ok,self.t(K.IMPLIES,cond,non_ov))
                # Snapshot before writes implements memmove overlap correctly.
                vals=[self.read(self._offset_pointer(src,self.bv(j)),1,env) for j in range(n)]
                inits=[self.read_init(self._offset_pointer(src,self.bv(j)),env) for j in range(n)]
                # Propagate tracked pointer slots across memcpy/memmove (constant AND symbolic offsets!).
                slots=env.setdefault('__ptr_slots__',{})
                if slots and n>=8:
                    dest_aids={da for _,da,_ in dest.branches if isinstance(da,int)}
                    src_aids={sa for _,sa,_ in src.branches if isinstance(sa,int)}
                    has_rel_slots=any(k[0] in src_aids or k[0] in dest_aids for k in slots)
                    if has_rel_slots:
                        do_c=self.s.simplify(dest.offset) if dest.is_single else None
                        so_c=self.s.simplify(src.offset) if src.is_single else None
                        if dest.is_single and do_c.isBitVectorValue() and src.is_single and so_c.isBitVectorValue():
                            dstart=int(do_c.getBitVectorValue(10))
                            sstart=int(so_c.getBitVectorValue(10))
                            for (said,soff),sptr in list(slots.items()):
                                if said==src.allocation and sstart<=soff and soff+8<=sstart+n:
                                    copied_slots[(dest.allocation,dstart+(soff-sstart))]=sptr
                            for k in list(slots):
                                if k[0]==dest.allocation and dstart<=k[1]<dstart+n:
                                    slots.pop(k,None)
                        else:
                            # General symbolic-offset slot propagation (e.g., slice::reverse / ptr::swap of Vec<Vec<u8>>)
                            src_slot={}
                            pre_f=self.precondition('all')
                            cur_p=self._current_path
                            def _cond_sat(c_term):
                                sc=self.s.simplify(c_term)
                                if sc==self.false:return False
                                if sc==self.true:return True
                                q=self.s.simplify(self.t(K.AND,pre_f,cur_p,sc))
                                if q==self.false:return False
                                self.s.push()
                                try:
                                    self.s.assertFormula(q)
                                    return not self.s.checkSat().isUnsat()
                                finally:
                                    self.s.pop()
                            for rel_off in range(0,n-7,8):
                                merged=None
                                for gs,sa,so in src.branches:
                                    if not isinstance(sa,int):continue
                                    gt=self.true if gs is None else gs
                                    so_rel=self.t(K.BITVECTOR_ADD,so,self.bv(rel_off))
                                    for (said,soff),sptr in list(slots.items()):
                                        if said!=sa:continue
                                        hit=self.t(K.AND,gt,self.t(K.EQUAL,so_rel,self.bv(soff)))
                                        if not _cond_sat(hit):continue
                                        merged=sptr if merged is None else self._merge_pointers(hit,sptr,merged)
                                if merged is not None:
                                    src_slot[rel_off]=merged
                            new_updates={}
                            for gd,da,do in dest.branches:
                                if not isinstance(da,int):continue
                                gdt=self.true if gd is None else gd
                                dsize=env['__regions__'][da]['bytes']
                                do_bc=self.s.simplify(do)
                                if do_bc.isBitVectorValue():
                                    dstart=int(do_bc.getBitVectorValue(10))
                                    for k in list(slots):
                                        if k[0]==da and dstart<=k[1]<dstart+n:
                                            if gd is None:slots.pop(k,None)
                                            else:new_updates[k]=self._merge_pointers(gdt,Pointer(None,self.bv(0)),slots[k])
                                    for rel_off,sptr in src_slot.items():
                                        tk=(da,dstart+rel_off)
                                        if gd is None:new_updates[tk]=sptr
                                        else:new_updates[tk]=self._merge_pointers(gdt,sptr,slots.get(tk,Pointer(None,self.bv(0))))
                                else:
                                    for rel_off in range(0,n-7,8):
                                        for cand_off in range(rel_off,dsize-7,8):
                                            tk=(da,cand_off)
                                            if tk not in slots and rel_off not in src_slot:continue
                                            hit=self.t(K.AND,gdt,self.t(K.EQUAL,self.t(K.BITVECTOR_ADD,do,self.bv(rel_off)),self.bv(cand_off)))
                                            if not _cond_sat(hit):continue
                                            old_p=new_updates.get(tk,slots.get(tk,Pointer(None,self.bv(0))))
                                            if rel_off in src_slot:
                                                new_updates[tk]=self._merge_pointers(hit,src_slot[rel_off],old_p)
                                            else:
                                                new_updates[tk]=self._merge_pointers(hit,Pointer(None,self.bv(0)),old_p)
                            copied_slots.update(new_updates)
            for j,value in enumerate(vals):ok=self.t(K.AND,ok,self.write(self._offset_pointer(dest,self.bv(j)),value,1,env,init_flag=None if inits is None else inits[j]))
            if copied_slots:
                env.setdefault('__ptr_slots__',{}).update(copied_slots)
            return ok
        m=re.fullmatch(r'(?:tail )?call void @llvm\.experimental\.memset\.pattern\.p0\.(i(?:8|16|32|64))\.i(?:32|64)\((.*)\)(?: #\d+)?',line)
        if m:
            pat_ty,raw_args=m.groups();args=split_args(raw_args)
            if len(args)!=4 or args[3]!='i1 false':raise Unsupported('memset.pattern requires non-volatile 4-argument form')
            am_p=re.fullmatch(r'ptr (?:(?:noundef|nonnull|noalias|nofree|readonly|writeonly|writable|captures\([^)]*\)|align \d+|dereferenceable\(\d+\)) )*([%@][-\w.$]+)',args[0])
            am_v=re.fullmatch(re.escape(pat_ty)+r' (?:noundef )?(.+)',args[1])
            am_n=re.fullmatch(r'i(?:32|64) (?:noundef )?(\d+)',args[2])
            if not (am_p and am_v and am_n):raise Unsupported('memset.pattern requires constant bounded element count')
            ew=int(pat_ty[1:])//8;cnt=int(am_n.group(1));total_bytes=cnt*ew
            if total_bytes>2048:raise Unsupported('memset.pattern exceeds bounded byte limit')
            dest=self.pointer(am_p.group(1),env);pat_val=self.const(pat_ty,am_v.group(1),env)
            ok=self.access(dest,total_bytes,1,env)
            for alignment in re.findall(r'align (\d+)',args[0]):ok=self.t(K.AND,ok,self.access(dest,0,int(alignment),env))
            for extent in re.findall(r'dereferenceable\((\d+)\)',args[0]):ok=self.t(K.AND,ok,self.access(dest,int(extent),1,env))
            if dest.is_single:
                do_c=self.s.simplify(dest.offset)
                if do_c.isBitVectorValue():
                    dstart=int(do_c.getBitVectorValue(10))
                    slots=env.setdefault('__ptr_slots__',{})
                    pat_c=self.s.simplify(pat_val)
                    for k in list(slots):
                        if k[0]==dest.allocation and dstart<=k[1]<dstart+total_bytes:
                            if pat_c.isBitVectorValue() and int(pat_c.getBitVectorValue(10))==0 and k[1]+8<=dstart+total_bytes:
                                slots[k]=Pointer(None,self.bv(0))
                            else:
                                slots.pop(k,None)
            for k in range(cnt):
                ok=self.t(K.AND,ok,self.write(self._offset_pointer(dest,self.bv(k*ew)),pat_val,ew,env))
            return ok
        m=re.fullmatch(r'(?:tail )?call (?:(?:fastcc|coldcc|cc\d+) )?void @([-\w.$\x01]+)\((.*)\)(?: #\d+)?',line)
        if m and not m.group(1).startswith('llvm.'):
            _,ok=self._invoke_callee_summary('void',m.group(1),m.group(2),env)
            return ok
        m=re.fullmatch(r'(?:tail )?call (?:(?:fastcc|coldcc|cc\d+) )?void (%[-\w.$]+)\((.*)\)(?: #\d+)?',line)
        if m:
            _,ok=self._invoke_indirect_call('void',m.group(1),m.group(2),env)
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
        raw_range_hint=None
        rm_hint=re.search(r'\brange\(i64\s+(-?\d+),\s*(-?\d+)\)',op)
        if rm_hint:
            hi_h=int(rm_hint.group(2))
            if hi_h>1:raw_range_hint=hi_h-1
        op=self.clean(op)
        try:
            from .aggregate_ir import operation
        except ImportError:
            from aggregate_ir import operation
        aggregate=operation(self,op,env)
        if aggregate is not None:return aggregate
        m=re.fullmatch(r'(?:tail )?call (?:(?:noalias|noundef|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*ptr @malloc\(i64 (?:noundef )?(\d+|%[-\w.$]+)\)(?: #\d+)?',op)
        if m:
            sz_tok=m.group(1)
            if sz_tok.isdigit():return self._heap_alloc(int(sz_tok),16,False,env)
            sym_sz=self.const('i64',sz_tok,env)
            max_sz=self._prove_sym_upper_bound(sym_sz,hint_max=raw_range_hint)
            return self._heap_alloc(max_sz,16,False,env,sym_size=sym_sz)
        m=re.fullmatch(r'(?:tail )?call (?:(?:noalias|noundef|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*ptr @calloc\(i64 (?:noundef )?(\d+|%[-\w.$]+), i64 (?:noundef )?(\d+|%[-\w.$]+)\)(?: #\d+)?',op)
        if m:
            a_tok,b_tok=m.group(1),m.group(2)
            if a_tok.isdigit() and b_tok.isdigit():return self._heap_alloc(int(a_tok)*int(b_tok),16,True,env)
            a_bv=self.const('i64',a_tok,env);b_bv=self.const('i64',b_tok,env)
            sym_sz=self.t(K.BITVECTOR_MULT,a_bv,b_bv)
            # Check no 64-bit multiplication overflow
            a128=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),a_bv)
            b128=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_ZERO_EXTEND,64),b_bv)
            prod128=self.t(K.BITVECTOR_MULT,a128,b128)
            no_ovf=self.t(K.BITVECTOR_ULE,prod128,self.bv(2048,128))
            max_sz=self._prove_sym_upper_bound(sym_sz,hint_max=raw_range_hint)
            p_res,ok_res=self._heap_alloc(max_sz,16,True,env,sym_size=sym_sz)
            return p_res,self.t(K.AND,ok_res,no_ovf)
        m=re.fullmatch(r'(?:tail )?call (?:(?:noalias|noundef|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*ptr @[-\w.$\x01]*(__rust_alloc(?:_zeroed)?)\(i64 (?:noundef )?(\d+|%[-\w.$]+), i64 (?:noundef )?(\d+)\)(?: #\d+)?',op)
        if m:
            sz_tok=m.group(2);al=int(m.group(3));z=m.group(1).endswith('_zeroed')
            if sz_tok.isdigit():return self._heap_alloc(int(sz_tok),al,z,env,allocator="rust")
            sym_sz=self.const('i64',sz_tok,env)
            max_sz=self._prove_sym_upper_bound(sym_sz,hint_max=raw_range_hint)
            p_res,ok_res=self._heap_alloc(max_sz,al,z,env,sym_size=sym_sz,allocator="rust")
            return p_res,self.t(K.AND,ok_res,self.t(K.BITVECTOR_UGE,sym_sz,self.bv(1,64)))
        m=re.fullmatch(r'(?:tail )?call (?:(?:noalias|noundef|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*ptr @realloc\(ptr (?:(?:noundef|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*(null|[%@][-\w.$]+), i64 (?:noundef )?(\d+|%[-\w.$]+)\)(?: #\d+)?',op)
        if m:
            nsz_tok=m.group(2)
            if nsz_tok.isdigit():
                nsz=int(nsz_tok)
                if nsz==0:raise Unsupported('realloc with zero size is implementation-defined in C')
                return self._heap_realloc(self.pointer(m.group(1),env),nsz,16,env,expected_old_size=None)
            sym_nsz=self.const('i64',nsz_tok,env)
            max_nsz=self._prove_sym_upper_bound(sym_nsz,hint_max=raw_range_hint)
            return self._heap_realloc(self.pointer(m.group(1),env),max_nsz,16,env,expected_old_size=None,sym_new_size=sym_nsz)
        m=re.fullmatch(r'(?:tail )?call (?:(?:noalias|noundef|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*ptr @[-\w.$\x01]*__rust_realloc\(ptr (?:(?:noundef|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*(null|[%@][-\w.$]+), i64 (?:noundef )?(\d+|%[-\w.$]+), i64 (?:noundef )?(\d+), i64 (?:noundef )?(\d+|%[-\w.$]+)\)(?: #\d+)?',op)
        if m:
            ptr_tok,old_tok,al_tok,new_tok=m.groups()
            al=int(al_tok)
            exp_old=int(old_tok) if old_tok.isdigit() else None
            exp_old_sym=None if old_tok.isdigit() else self.const('i64',old_tok,env)
            if new_tok.isdigit():
                return self._heap_realloc(self.pointer(ptr_tok,env),int(new_tok),al,env,expected_old_size=exp_old,expected_old_sym_size=exp_old_sym)
            sym_nsz=self.const('i64',new_tok,env)
            max_nsz=self._prove_sym_upper_bound(sym_nsz,hint_max=raw_range_hint)
            return self._heap_realloc(self.pointer(ptr_tok,env),max_nsz,al,env,expected_old_size=exp_old,expected_old_sym_size=exp_old_sym,sym_new_size=sym_nsz)
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) (%(?:"[^"]+"|[-\w.$]+)|\{[^{}]*(?:\{[^{}]*\}[^{}]*)*\}), ptr (' + _PTR_OPERAND_RE + r'), (.+)',op)
        if m:
            flags,ty,symbol,indices=m.groups();p=self.pointer(symbol,env);desc=self.layout.supported(ty)
            items=split_args(indices)
            if not items:raise Unsupported('record GEP requires outer index')
            outer_m=re.fullmatch(r'(i(?:32|64)) (.+)',items[0])
            if not outer_m:raise Unsupported('record GEP invalid outer index')
            ot,ov=outer_m.groups()
            outer_term=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,128-int(ot[1:])),self.const(ot,ov,env))
            delta_outer=self.t(K.BITVECTOR_MULT,outer_term,self.bv(desc['size'],128))
            offset=0
            for item in items[1:]:
                idx=re.fullmatch(r'i(?:32|64) (\d+)',item)
                if not idx:raise Unsupported('record GEP requires constant member indices')
                index=int(idx[1])
                if desc['kind']=='struct' and index<len(desc['fields']):delta,desc=desc['fields'][index]
                elif desc['kind']=='array' and index<desc['count']:delta=index*desc['element']['size'];desc=desc['element']
                else:raise Unsupported('record GEP index outside aggregate')
                offset+=delta
            total_delta=self.t(K.BITVECTOR_ADD,delta_outer,self.bv(offset,128)) if offset else delta_outer
            extra=self.true
            if 'nuw' in flags:extra=self.t(K.AND,extra,self.t(K.BITVECTOR_SGE,outer_term,self.bv(0,128)),self.t(K.BITVECTOR_ULE,total_delta,self.bv((1<<64)-1,128)))
            return self._gep_apply(p,total_delta,flags,env,extra_ok=extra)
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
        # 2D homogeneous array GEP: [R x [C x T]], ptr %p, i64 0, i64 %i [, i64 %j]
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) \[(\d+) x \[(\d+) x (i8|i16|i32|i64|i128|double|ptr)\]\], ptr (' + _PTR_OPERAND_RE + r'), (i32|i64) ([^,]+), (i32|i64) ([^,]+)(?:, (i32|i64) (.+))?',op)
        if m:
            flags,rows,cols,ty,p,it,outer,jt,row_i,kt,col_j=m.groups();p=self.pointer(p,env)
            if not 0<int(rows)*int(cols)<=512 or outer.strip()!='0':raise Unsupported('2D array GEP requires bounded array and zero outer index')
            def index(ty_i,value):return self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,128-int(ty_i[1:])),self.const(ty_i,value,env))
            size=8 if ty in {'double','ptr'} else int(ty[1:])//8
            ri=index(jt,row_i)
            delta=self.t(K.BITVECTOR_MULT,ri,self.bv(int(cols)*size,128))
            if kt is not None and col_j is not None:
                cj=index(kt,col_j)
                delta=self.t(K.BITVECTOR_ADD,delta,self.t(K.BITVECTOR_MULT,cj,self.bv(size,128)))
            extra=self.true
            if 'nuw' in flags:extra=self.t(K.AND,extra,self.t(K.BITVECTOR_SGE,ri,self.bv(0,128)),self.t(K.BITVECTOR_ULE,delta,self.bv((1<<64)-1,128)))
            if 'nusw' in flags:
                low=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),delta)
                extra=self.t(K.AND,extra,self.t(K.EQUAL,delta,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,64),low)))
            return self._gep_apply(p,delta,flags,env,extra_ok=extra)
        # For a homogeneous array GEP the first index scales the whole array,
        # and the second scales an element. Re-express it as a byte GEP only
        # after computing both offsets at double pointer width.
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) \[(\d+) x (i8|i16|i32|i64|i128|double|ptr)\], ptr (' + _PTR_OPERAND_RE + r'), (i32|i64) ([^,]+), (i32|i64) (.+)',op)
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
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) \[(\d+) x (i8|i16|i32|i64|i128|double|ptr)\], ptr (' + _PTR_OPERAND_RE + r'), (i32|i64) ([^,]+)',op)
        if m:
            flags,count,ty,p,it,outer=m.groups();p=self.pointer(p,env)
            if not 0<int(count)<=256:raise Unsupported('array GEP requires bounded array')
            oi=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,128-int(it[1:])),self.const(it,outer,env))
            size=8 if ty in {'double','ptr'} else int(ty[1:])//8
            delta=self.t(K.BITVECTOR_MULT,oi,self.bv(int(count)*size,128))
            extra=self.true
            if 'nuw' in flags:extra=self.t(K.AND,extra,self.t(K.BITVECTOR_SGE,oi,self.bv(0,128)),self.t(K.BITVECTOR_ULE,delta,self.bv((1<<64)-1,128)))
            if 'nusw' in flags:
                low=self.s.mkTerm(self.s.mkOp(K.BITVECTOR_EXTRACT,63,0),delta)
                extra=self.t(K.AND,extra,self.t(K.EQUAL,delta,self.s.mkTerm(self.s.mkOp(K.BITVECTOR_SIGN_EXTEND,64),low)))
            return self._gep_apply(p,delta,flags,env,extra_ok=extra)
        m=re.fullmatch(r'getelementptr((?: (?:inbounds|nuw|nusw))*) (i8|i16|i32|i64|i128|double|ptr), ptr (' + _PTR_OPERAND_RE + r'), (i32|i64) (.+)',op)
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
            slots=env.get('__ptr_slots__',{})
            def load_slot(aid, off, guard):
                nonlocal ok
                co=self.s.simplify(off)
                if co.isBitVectorValue():
                    key=(aid,int(co.getBitVectorValue(10)))
                    if key in slots:
                        return slots[key]
                    raw_val=self.s.simplify(self._single_read(aid,off,8,env))
                    if raw_val.isBitVectorValue() and int(raw_val.getBitVectorValue(10))==0:
                        return Pointer(None,self.bv(0))
                    raise Unsupported('loading symbolic pointer value requires tracked pointer slot or null-initialized memory')
                # A child-array GEP may share a record with unrelated scalar
                # and payload-pointer fields. Build the mux over *reachable*
                # slots only. Never default an unaligned or untracked offset
                # to the last pointer. Discharge exact mux coverage in the
                # exported safety query, including the active source branch.
                reg_sz=env['__regions__'][aid]['bytes']
                if reg_sz<=256:
                    covered=[]
                    for s_off in range(0,reg_sz-7,8):
                        hit=self.s.simplify(self.t(K.EQUAL,co,self.bv(s_off)))
                        if hit==self.false:
                            continue
                        key=(aid,s_off)
                        if key in slots:
                            covered.append((hit,slots[key]))
                        else:
                            raw_val=self.s.simplify(self._single_read(aid,self.bv(s_off),8,env))
                            if raw_val.isBitVectorValue() and int(raw_val.getBitVectorValue(10))==0:
                                covered.append((hit,Pointer(None,self.bv(0))))
                    if len(covered)>1 and any(not ptr.is_null_const for _,ptr in covered):
                        # Simplification alone may retain an unrelated payload
                        # at e.g. offset 24 even though this GEP can only
                        # address 8 or 16. Pruning must be justified by UNSAT.
                        # SAT/UNKNOWN alternatives stay in the mux. Coverage
                        # below is still checked by the independent replay.
                        if len(covered)<=8:
                            live=self.t(K.AND,self._current_path,guard)
                            covered=[(hit,ptr) for hit,ptr in covered if ptr.is_null_const or
                                     not self.s.checkSatAssuming(self.t(K.AND,live,hit)).isUnsat()]
                    if covered:
                        valid=self.t(K.IMPLIES, guard, self.disjunction([hit for hit,_ in covered]))
                        ok=self.t(K.AND,ok,self._record_safety('pointer_slot_coverage',
                                  'symbolic pointer load must select an exact tracked or null slot',valid))
                        acc_p=covered[-1][1]
                        for hit,s_ptr in reversed(covered[:-1]):
                            acc_p=self._merge_pointers(hit,s_ptr,acc_p)
                        return acc_p
                raise Unsupported('loading symbolic pointer value requires tracked pointer slot or null-initialized memory')
            if p.is_single:
                return load_slot(p.allocation, p.offset,self.true), ok
            valid_branches=[(g,aid,off) for g,aid,off in p.branches if isinstance(aid,int)]
            if not valid_branches:
                # Only NULL/dangling branches: access() already recorded null/dangling_dereference -> false
                return Pointer(None,self.bv(0)),ok
            acc=None
            for g,aid,off in valid_branches:
                loaded=load_slot(aid,off,self.true if g is None else g)
                if acc is None:
                    acc=loaded
                else:
                    acc=self._merge_pointers(self.true if g is None else g, loaded, acc)
            return acc,ok
        m=re.fullmatch(r'load (double|i8|i16|i24|i32|i40|i48|i56|i64|i72|i80|i88|i96|i104|i112|i120|i128), ptr (' + _PTR_OPERAND_RE + r'), align (\d+)',op)
        if m:
            ty,p_sym,alignment=m.groups();p=self.pointer(p_sym,env);width=8 if ty=='double' else int(ty[1:])//8
            finite=self._finite_heap_read(p,width,env)
            value,cover=finite if finite is not None else (self.read(p,width,env,align=int(alignment)),self.true)
            if ty=='i64':
                slots=env.get('__ptr_slots__',{})
                def _load_i64_ptr_prov(aid, off):
                    if not isinstance(aid,int):return None
                    co=self.s.simplify(off)
                    if co.isBitVectorValue():
                        return slots.get((aid,int(co.getBitVectorValue(10))))
                    reg_sz=env['__regions__'][aid]['bytes']
                    if reg_sz<=256:
                        aid_slots=[(so,slots[(aid,so)]) for so in range(0,reg_sz-7,8) if (aid,so) in slots]
                        if aid_slots:
                            pre_f=self.precondition('all')
                            cov_set={so for so,_ in aid_slots}
                            # Check whether any non-slot aligned offset is reachable
                            for uo in range(0,reg_sz-7,8):
                                if uo in cov_set:continue
                                q_u=self.s.simplify(self.t(K.AND,pre_f,self._current_path,self.t(K.EQUAL,off,self.bv(uo,64))))
                                if q_u==self.false:continue
                                self.s.push()
                                try:
                                    self.s.assertFormula(q_u)
                                    is_u=self.s.checkSat().isUnsat()
                                finally:
                                    self.s.pop()
                                if not is_u:return None
                            # Filter to reachable tracked slots
                            reach=[]
                            for so,sp_val in aid_slots:
                                q_r=self.s.simplify(self.t(K.AND,pre_f,self._current_path,self.t(K.EQUAL,off,self.bv(so,64))))
                                if q_r==self.false:continue
                                self.s.push()
                                try:
                                    self.s.assertFormula(q_r)
                                    is_u=self.s.checkSat().isUnsat()
                                finally:
                                    self.s.pop()
                                if not is_u:
                                    reach.append((so,sp_val))
                            if reach:
                                acc_p=reach[-1][1]
                                for so,sp_val in reversed(reach[:-1]):
                                    acc_p=self._merge_pointers(self.t(K.EQUAL,off,self.bv(so,64)),sp_val,acc_p)
                                return acc_p
                    return None
                if p.is_single:
                    lp=_load_i64_ptr_prov(p.allocation,p.offset)
                    if lp is not None:
                        self._last_ptr_provenance=lp
                else:
                    valid_br=[(g,aid,off) for g,aid,off in p.branches if isinstance(aid,int)]
                    if valid_br:
                        prov_acc=None;all_tracked=True
                        for g,aid,off in valid_br:
                            lp=_load_i64_ptr_prov(aid,off)
                            if lp is not None:
                                prov_acc=lp if prov_acc is None else self._merge_pointers(self.true if g is None else g, lp, prov_acc)
                            else:
                                all_tracked=False;break
                        if all_tracked and prov_acc is not None:
                            self._last_ptr_provenance=prov_acc
            acc_ok=self.t(K.AND,cover,self.access(p,width,int(alignment),env))
            # Per LLVM LangRef: speculatively loading an uninitialized byte from a live in-bounds
            # local stack alloca produces undef/poison (deferred via __np__), which is UB only if
            # used in a branch, address, call, or observable return/store (e.g., clang -O2 SimplifyCFG
            # branchless short-circuit `select i1 false, load_byte == c, false`).
            if (p.is_single and isinstance(p.allocation,int) and env['__regions__'][p.allocation].get('stack')
                    and 'readnone' not in env['__regions__'][p.allocation].get('attrs','')):
                # Compute pure initializedness predicate without eagerly failing dead speculated loads
                init_arr=env['__initialized__'][p.allocation]
                c_off=self.s.simplify(p.offset)
                if c_off.isBitVectorValue():
                    st=int(c_off.getBitVectorValue(10))
                    init_ok=self.conjunction(init_arr[st:st+width]) if st+width<=len(init_arr) else self.false
                elif all(x==self.true for x in init_arr):
                    init_ok=self.true
                else:
                    ig=[]
                    for j,ix in enumerate(init_arr):
                        if ix==self.true:continue
                        touched=self.disjunction([self.t(K.EQUAL,p.offset,self.bv(j-k)) for k in range(width)])
                        ig.append(self.t(K.OR,self.t(K.NOT,touched),ix))
                    init_ok=self.conjunction(ig)
                self._last_load_np=init_ok
                return (self.fp(value) if ty=='double' else value),acc_ok
            return (self.fp(value) if ty=='double' else value),self.t(K.AND,acc_ok,self.read_safe(p,width,env))
        m=re.fullmatch(r'ptrtoint ptr (null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+) to i64',op)
        if m:
            p=self.pointer(m.group(1),env)
            self._last_ptr_provenance=p
            if p.is_null_const:return self.bv(0,64),self.true
            def _ptr_to_bv64(aid, off):
                if aid is None:return self.bv(0,64)
                if isinstance(aid,int):return self.t(K.BITVECTOR_ADD,self.bv((aid+1)*0x10000,64),off)
                if isinstance(aid,tuple) and aid[0]=='inttoptr':return self.t(K.BITVECTOR_ADD,aid[1],off)
                if isinstance(aid,tuple) and isinstance(aid[1],int):return self.t(K.BITVECTOR_ADD,self.bv(aid[1],64),off)
                return self.bv(0x1000,64)
            if p.is_single:
                return _ptr_to_bv64(p.allocation,p.offset),self.true
            s_acc=self.bv(0,64)
            for g,aid,off in reversed(p.branches):
                sb=_ptr_to_bv64(aid,off)
                s_acc=sb if g is None else self.t(K.ITE,g,sb,s_acc)
            return s_acc,self.true
        m=re.fullmatch(r'sub((?: (?:nsw|nuw))*) i64 (%[-\w.$]+), (%[-\w.$]+)',op)
        if m:
            flags_s,sa,sb=m.groups()
            ptr_syms=env.get('__ptr_int_syms__',{})
            if sa in ptr_syms or sb in ptr_syms:
                if sa not in ptr_syms or sb not in ptr_syms:
                    raise Unsupported('pointer-integer subtraction requires two pointers from the same allocation')
                pa=ptr_syms[sa];pb=ptr_syms[sb]
                if pa.is_single and pb.is_single and isinstance(pa.allocation,int) and pa.allocation==pb.allocation:
                    diff=self.t(K.BITVECTOR_SUB,pa.offset,pb.offset)
                    ok=self.true
                    if 'nuw' in flags_s:
                        ok=self.t(K.AND,ok,self.t(K.BITVECTOR_UGE,pa.offset,pb.offset))
                    return diff,ok
                # Multi-branch pointer subtraction: allow when every reachable branch pair shares one allocation;
                # enforce safety NOT(gp) on any NULL/unreachable branch pair and fail closed on reachable cross-allocation pairs.
                valid_pairs=[];bad_guards=[]
                for ga,aida,offa in pa.branches:
                    for gb,aidb,offb in pb.branches:
                        if ga is None and gb is None:gp=self.true
                        elif ga is None:gp=gb
                        elif gb is None:gp=ga
                        else:gp=self.t(K.AND,ga,gb)
                        if isinstance(aida,int) and aida==aidb:
                            d_ij=self.t(K.BITVECTOR_SUB,offa,offb)
                            ok_ij=self.t(K.BITVECTOR_UGE,offa,offb) if 'nuw' in flags_s else self.true
                            valid_pairs.append((gp,d_ij,ok_ij))
                        else:
                            pair_path=self.t(K.AND,self._current_path,gp)
                            if self._is_path_smt_unsat(pair_path):
                                bad_guards.append(self.t(K.NOT,gp))
                            elif aida is None or aidb is None or not isinstance(aida,int) or not isinstance(aidb,int):
                                bad_guards.append(self._record_safety('null_dereference','pointer subtraction involving NULL/invalid pointer',self.t(K.NOT,gp)))
                            else:
                                raise Unsupported('cross-allocation pointer difference requires address layout')
                if not valid_pairs:
                    return self.bv(0,64),self.conjunction(bad_guards) if bad_guards else self.false
                diff_acc=valid_pairs[-1][1]
                for gp,d_ij,_ in reversed(valid_pairs[:-1]):
                    diff_acc=self.t(K.ITE,gp,d_ij,diff_acc)
                ok_guards=list(bad_guards)+[self.t(K.IMPLIES,gp,ok_ij) for gp,_,ok_ij in valid_pairs if ok_ij!=self.true]
                return diff_acc,self.conjunction(ok_guards)
        m=re.fullmatch(r'inttoptr i64 (%[-\w.$]+|\d+) to ptr',op)
        if m:
            tok=m.group(1).strip()
            if tok=='0':return Pointer(None,self.bv(0)),self.true
            if tok in env.get('__ptr_int_syms__',{}):
                return env['__ptr_int_syms__'][tok],self.true
            val_bv=self.const('i64',tok,env)
            sv=self.s.simplify(val_bv)
            if sv.isBitVectorValue() and int(sv.getBitVectorValue(10))==0:
                return Pointer(None,self.bv(0)),self.true
            if self.active_language != 'rust':
                raise Unsupported('unsupported instruction: ' + op)
            # Non-dereferenceable integer-cast pointer (e.g. Rust alloc::raw_vec OOM sentinel);
            # any dereference/free/inbounds-GEP fails closed with dangling_dereference.
            return Pointer(('inttoptr',val_bv),self.bv(0)),self.true
        m=re.fullmatch(r'icmp (eq|ne|ult|ule|ugt|uge) ptr (null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+), (null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+)',op)
        if m:
            pred,a,b=m.groups()
            return self._compare_pointers(pred,self.pointer(a,env),self.pointer(b,env)),self.true
        m=re.fullmatch(r'select i1 ([^,]+), ptr (undef|poison|null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+), ptr (undef|poison|null|inttoptr \(i64 \d+ to ptr\)|[%@][-\w.$]+)',op)
        if m:
            cond,a,b=m.groups()
            pa=self._undef_pointer(a) if a in ('undef','poison') else self.pointer(a,env)
            pb=self._undef_pointer(b) if b in ('undef','poison') else self.pointer(b,env)
            if not self.advanced_memory and not (pa.is_single and pb.is_single and pa.allocation==pb.allocation):
                raise Unsupported('cross-allocation pointer select')
            return self._merge_pointers(self.const('i1',cond,env),pa,pb),self.true
        m=re.fullmatch(r'(?:tail )?call (?:(?:fastcc|coldcc|cc\d+) )?(?:(?:noundef|signext|zeroext|inreg|returned|noalias|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*(i\d+|double|ptr)\s+@([-\w.$\x01]+)\((.*)\)(?: #\d+)?',op)
        if m and not m.group(2).startswith('llvm.'):
            ret_ty,callee_sym,call_args=m.groups()
            builtin=self._c_string_builtin(ret_ty,callee_sym,call_args,env)
            if builtin is not None:
                return builtin
            return self._invoke_callee_summary(ret_ty,callee_sym,call_args,env)
        m=re.fullmatch(r'(?:tail )?call (?:(?:fastcc|coldcc|cc\d+) )?(?:(?:noundef|signext|zeroext|inreg|returned|noalias|nonnull|align \d+|dereferenceable\(\d+\)|dereferenceable_or_null\(\d+\)) )*(i\d+|double|ptr)\s+(%[-\w.$]+)\((.*)\)(?: #\d+)?',op)
        if m:
            return self._invoke_indirect_call(m.group(1),m.group(2),m.group(3),env)
        return super().instruction(op,env)

def verify_memory(c_ir,r_ir,name,allocations,timeout,out,loop_bound=16,domain='all',callee_summaries=None,subject=None,pointer_map=None,advanced_memory=True,heap_graph=None,check_no_heap_leak=False,byte_constraints=None,pbt_callback=None,_live_out=None):
    import time
    started=time.monotonic()
    e=MemoryEngine(allocations,timeout,loop_bound,callee_summaries=callee_summaries,subject=subject,pointer_map=pointer_map,advanced_memory=advanced_memory,heap_graph=heap_graph,check_no_heap_leak=check_no_heap_leak,byte_constraints=byte_constraints);result={'status':'UNKNOWN','allocations':allocations,'pointer_map':e.pointer_map,'loop_visit_bound':loop_bound}
    if heap_graph:
        result['heap_graph']={'kind':heap_graph.get('kind'),'topology':heap_graph.get('topology'),'node_count':len(heap_graph.get('nodes',[]))}
    if byte_constraints:
        result['byte_constraints']=byte_constraints
    try:
        c,dc,cm=e.execute(c_ir,name,initialize=True);r,dr,rm=e.execute(r_ir,name)
        result.update(c=cm,rust=rm,input_types=e.input_types,flat_types=e.flat_types,cutoff_paths=len(e.cutoffs),summary_reuses=list(e.summary_reuses),solver_stats=dict(e._solver_stats))
        pre=e.precondition(domain)
        e.dump_query(pre,out.parent/'domain.smt2')
        safety=e.t(K.AND,pre,e.t(K.NOT,e.t(K.AND,dc,dr)));e.dump_query(safety,out.parent/'memory-safety.smt2')
        # Assert immutable constant-table QF_ABV axioms at solver base level (shared by
        # feasibility, memory-safety, PBT witness, equivalence, and live formula evaluation).
        for ax in getattr(e, '_const_table_axioms', []):
            e.s.assertFormula(ax)
        # Share `pre` at the base of the incremental cvc5 solver stack across
        # feasibility, memory-safety, PBT witness, and equivalence checks while
        # writing full standalone .smt2 files for independent replay.
        e.s.push()
        e.s.assertFormula(pre)
        e._solver_stats['incremental_pre_reused']=True
        try:
            feasible=e.s.checkSat()
            if not feasible.isSat():result['reason']='input contract feasibility not established';return result
            e.s.push();e.s.assertFormula(e.t(K.NOT,e.t(K.AND,dc,dr)));safe=e.s.checkSat()
            result['memory_safety_query']=str(safe)
            if safe.isSat():
                result['unsafe_input_bits']=[int(e.s.getValue(x).getBitVectorValue(10)) if x.getSort().isBitVector() else e.s.getValue(x).getBooleanValue() for x in e.inputs]
                result['c_safe']=bool(e.s.getValue(dc).getBooleanValue())
                result['rust_safe']=bool(e.s.getValue(dr).getBooleanValue())
                violations=[]
                seen_v=set()
                for lang,vkind,vdetail,guard in e.safety_checks:
                    try:
                        val=e.s.getValue(guard)
                        if val.isBooleanValue() and not val.getBooleanValue():
                            key=(lang,vkind,vdetail)
                            if key not in seen_v:
                                seen_v.add(key)
                                violations.append({'language':lang,'kind':vkind,'detail':vdetail})
                    except Exception:
                        continue
                if violations:
                    result['safety_violations']=violations
            e.s.pop()
            if not safe.isUnsat():
                viols=result.get('safety_violations') or []
                if viols:
                    top=viols[0]
                    result['reason']=f"memory safety violation ({top['kind']} in {top['language']}): {top['detail']}"
                else:
                    result['reason']='memory/arithmetic safety or bounded termination not established for every declared input'
                return result
            if c.getSort()!=r.getSort():raise Unsupported('observation type mismatch')
            # Exact bitvector extensionality: for BITVECTOR_CONCAT outputs with identical
            # lane structure, drop syntactically identical lanes (0 soundness relaxation).
            if (c.getKind()==K.BITVECTOR_CONCAT and r.getKind()==K.BITVECTOR_CONCAT
                    and c.getNumChildren()==r.getNumChildren()
                    and all(c[j].getSort()==r[j].getSort() for j in range(c.getNumChildren()))):
                diff_lanes=[e.t(K.DISTINCT,c[j],r[j]) for j in range(c.getNumChildren()) if c[j]!=r[j]]
                neq_expr=e.disjunction(diff_lanes) if diff_lanes else e.false
            else:
                neq_expr=e.t(K.DISTINCT,c,r)
            query=e.t(K.AND,pre,neq_expr);e.dump_query(query,out)
            if pbt_callback is not None:
                pbt_hit=pbt_callback(e,c,r,pre)
                if isinstance(pbt_hit,dict):
                    result['pbt_prefilter']=pbt_hit.get('telemetry',{'enabled':True})
                    if pbt_hit.get('diverged'):
                        vec=pbt_hit['input_bits']
                        witness_eqs=[]
                        for sym,val in zip(e.inputs,vec):
                            if sym.getSort().isBoolean():
                                witness_eqs.append(e.t(K.EQUAL,sym,e.s.mkBoolean(bool(val))))
                            else:
                                witness_eqs.append(e.t(K.EQUAL,sym,e.s.mkBitVector(sym.getSort().getBitVectorSize(),int(val))))
                        wquery=e.t(K.AND,query,e.conjunction(witness_eqs)) if witness_eqs else query
                        e.dump_query(wquery,out.parent/'query-witness.smt2')
                        e.s.push()
                        e.s.assertFormula(neq_expr)
                        for weq in witness_eqs:
                            e.s.assertFormula(weq)
                        w_ans=e.s.checkSat()
                        if w_ans.isSat():
                            c_res=str(e.s.getValue(c));r_res=str(e.s.getValue(r))
                            e.s.pop()
                            result.update(status='COUNTEREXAMPLE_MODEL',solver_result='sat',discovery_tier='native_pbt_prefilter',query_replay_target='query-witness.smt2',input_bits=vec,c_result=c_res,rust_result=r_res)
                            return result
                        e.s.pop()
            e.s.push();e.s.assertFormula(neq_expr);answer=e.s.checkSat();result['solver_result']=str(answer)
            if answer.isUnsat():result['status']='PROVED_SCOPED'
            elif answer.isSat():
                result.update(status='COUNTEREXAMPLE_MODEL',discovery_tier='smt_cvc5',input_bits=[int(e.s.getValue(x).getBitVectorValue(10)) if x.getSort().isBitVector() else e.s.getValue(x).getBooleanValue() for x in e.inputs],c_result=str(e.s.getValue(c)),rust_result=str(e.s.getValue(r)))
            else:result['reason']='solver unknown'
            e.s.pop()
            if _live_out is not None and result['status'] in ('PROVED_SCOPED','COUNTEREXAMPLE_MODEL'):
                _live_out['engine']=e
                _live_out['expressions']=[c,r]
        finally:
            e.s.pop()
            result['solver_stats']=dict(e._solver_stats)
    except Unsupported as exc:result['reason']=str(exc)
    finally:result['seconds']=round(time.monotonic()-started,4)
    return result
