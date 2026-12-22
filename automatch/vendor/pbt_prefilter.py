"""Tier-1 safety-verified native differential PBT pre-filter (VERT-inspired).

Runs fast randomized + edge-case native C/Rust execution *after* memory-safety.smt2
is confirmed unsat and *before* invoking quantified cvc5 equivalence solving.
Never produces PROVED_SCOPED; any discovered mismatch must be confirmed by both
concrete SMT witness replay (query-witness.smt2 -> sat) and native ABI replay.
"""
from __future__ import annotations

import ctypes
import random
import time


def check_native_strings(vec,sizes,constraints):
    for bc in constraints or ():
        if bc['kind']!='utf8_cstring':continue
        k=int(bc['allocation'])
        n=int(bc['payload_length'])
        if not 0<=k<len(sizes) or not 0<=n<sizes[k]:
            raise ValueError("invalid native UTF-8 domain")
        start=sum(sizes[:k])
        data=bytes(vec[start:start+n])
        if len(data)!=n or 0 in data or vec[start+n]!=0:
            raise ValueError("malformed native UTF-8 input")
        data.decode("utf-8","strict")


def apply_byte_constraints(vector, sizes, byte_constraints, rng):
    """Project a flat byte+scalar vector onto the declared byte_constraints domain."""
    if not byte_constraints:
        return vector
    vec = list(vector)
    offsets = []
    pos = 0
    for sz in sizes:
        offsets.append(pos)
        pos += sz
    for bc in byte_constraints:
        aid = int(bc['allocation'])
        if aid < 0 or aid >= len(sizes):
            continue
        base = offsets[aid]
        sz = sizes[aid]
        kind = bc.get('kind')
        if kind == 'utf8_cstring':
            n=int(bc['payload_length'])
            if not 0<=n<sz:raise ValueError("invalid UTF-8 length")
            for j in range(n):
                vec[base+j]=(vec[base+j] & 127) or 1
            if n>=2 and rng.randrange(2):
                word=rng.choice(['é','Ω']+(['€','中'] if n>=3 else [])).encode()
                vec[base:base+len(word)]=word
            vec[base+n]=0
        elif kind == 'cstring':
            plen = int(bc['payload_length'])
            ascii_only = bool(bc.get('ascii_only', False))
            hi = 0x7F if ascii_only else 0xFF
            for j in range(min(plen, sz)):
                v = vec[base + j] % (hi + 1)
                if v == 0:
                    v = 1 + (rng.randrange(hi) if hi > 1 else 0)
                vec[base + j] = v
            if plen < sz:
                vec[base + plen] = 0
            if bc.get('zero_tail', False):
                for j in range(plen + 1, sz):
                    vec[base + j] = 0
        elif kind == 'ascii_bytes':
            plen = int(bc.get('payload_length', sz))
            nonzero = bool(bc.get('nonzero', False))
            for j in range(min(plen, sz)):
                v = vec[base + j] & 0x7F
                if nonzero and v == 0:
                    v = 1 + rng.randrange(0x7F)
                vec[base + j] = v
        elif kind == 'byte_range':
            start = int(bc.get('start', 0))
            end = min(int(bc.get('end', sz)), sz)
            lo = int(bc.get('min', 0))
            hi = int(bc.get('max', 255))
            span = max(1, hi - lo + 1)
            for j in range(start, end):
                vec[base + j] = lo + (vec[base + j] % span)
        elif kind == 'byte_eq':
            idx = int(bc['index'])
            val = int(bc['value']) & 0xFF
            if 0 <= idx < sz:
                vec[base + idx] = val
        elif kind == 'byte_neq':
            start = int(bc.get('start', 0))
            end = min(int(bc.get('end', sz)), sz)
            val = int(bc['value']) & 0xFF
            for j in range(start, end):
                if vec[base + j] == val:
                    vec[base + j] = (val + 1) & 0x7F or 1
        elif kind == 'signed_int_range':
            off = int(bc['offset'])
            w = int(bc['width'])
            lo = int(bc['min'])
            hi = int(bc['max'])
            if w in (1, 2, 4, 8) and 0 <= off and off + w <= sz:
                raw_b = bytes(vec[base + off:base + off + w])
                val = int.from_bytes(raw_b, 'little', signed=True)
                if val < lo or val > hi:
                    span = hi - lo + 1
                    val = lo + (abs(val) % span)
                    for k, b_val in enumerate(val.to_bytes(w, 'little', signed=True)):
                        vec[base + off + k] = b_val
    return vec


def _scalar_pbt_vectors(types, type_info, input_ranges=None, budget=96, seed=20261130):
    rng = random.Random(seed)
    patterns = [
        0, 1, 2, 3, 7, 15, 31, 48, 65, 97, 127, 128, 255,
        0xFFFFFFFFFFFFFFFF, 0x8000000000000000, 0x7FFFFFFFFFFFFFFF,
    ]
    if 'f64' in types:
        patterns += [0x7FF0000000000000, 0xFFF0000000000000, 0x3FF0000000000000, 0xBFF0000000000000]
    cases = [
        [bool(x & 1) if ty == 'bool' else x % (1 << type_info[ty][2]) for ty in types]
        for x in patterns
    ]
    cases += [
        [bool(rng.getrandbits(1)) if ty == 'bool' else rng.getrandbits(type_info[ty][2]) for ty in types]
        for _ in range(budget)
    ]
    if input_ranges:
        for vec in cases:
            for clause in input_ranges:
                i = clause['arg_index']
                width = type_info[types[i]][2]
                span = clause['max'] - clause['min'] + 1
                if span > 0:
                    vec[i] = (clause['min'] + (vec[i] % span)) % (1 << width)
    # Deduplicate preserving order
    seen = set()
    unique = []
    for v in cases:
        t = tuple(v)
        if t not in seen:
            seen.add(t)
            unique.append(v)
    return unique


def make_scalar_pbt_callback(natives, types, ret, type_info, bits_to_native, normalize_output, input_ranges=None, budget=96):
    """Build a safety-verified native PBT callback for scalar_worker."""
    def callback(_engine, _c_expr, _r_expr, _pre):
        started = time.monotonic()
        vectors = _scalar_pbt_vectors(types, type_info, input_ranges=input_ranges, budget=budget)
        tested = 0
        for vec in vectors:
            tested += 1
            try:
                args = [bits_to_native(v, ty) for v, ty in zip(vec, types)]
                obs_c = normalize_output(natives[0](*args), ret)
                obs_r = normalize_output(natives[1](*args), ret)
            except Exception:
                continue
            if obs_c != obs_r:
                return {
                    'diverged': True,
                    'input_bits': vec,
                    'telemetry': {
                        'enabled': True,
                        'vectors_tested': tested,
                        'diverged': True,
                        'elapsed_ms': round((time.monotonic() - started) * 1000, 3),
                    },
                }
        return {
            'diverged': False,
            'telemetry': {
                'enabled': True,
                'vectors_tested': tested,
                'diverged': False,
                'elapsed_ms': round((time.monotonic() - started) * 1000, 3),
            },
        }
    return callback


def make_memory_pbt_callback(
    natives,
    sizes,
    pointer_map,
    types,
    ret,
    type_info,
    bits_to_native,
    normalize_output,
    byte_constraints=None,
    budget=64,
):
    """Build a safety-verified native PBT callback for memory_worker (non-heap-graph)."""
    total = sum(sizes)
    flat = ['u8'] * total + list(types)

    def callback(_engine, _c_expr, _r_expr, _pre):
        started = time.monotonic()
        rng = random.Random(20261131)
        # Include ASCII/UTF-8 boundary patterns (e.g., 0xC2, 0x41, '0', '9', 'A', 'a', '=', '-')
        seed_bytes = [0, 1, 32, 45, 48, 57, 61, 65, 97, 127, 0xC2, 0x80, 0xBF, 0xDF, 0xE0, 0xFF]
        cases = []
        for x in seed_bytes:
            v = [x % (1 << type_info[t][2]) for t in flat]
            cases.append(apply_byte_constraints(v, sizes, byte_constraints, rng))
        # Targeted 2-byte UTF-8 invalid sequence probe (e.g. 0xC2, 0x41) when byte_constraints allow non-ASCII
        if total >= 2:
            probe = [0xC2 if i == 0 else (0x41 if i == 1 else 0) for i in range(total)] + [0 for _ in types]
            cases.append(apply_byte_constraints(probe, sizes, byte_constraints, rng))
        for _ in range(budget):
            v = [rng.getrandbits(type_info[t][2]) for t in flat]
            cases.append(apply_byte_constraints(v, sizes, byte_constraints, rng))

        tested = 0
        seen = set()
        for vec in cases:
            check_native_strings(vec,sizes,byte_constraints)
            key = tuple(vec)
            if key in seen:
                continue
            seen.add(key)
            tested += 1
            observed = []
            canary_ok = True
            for fn in natives:
                blocks = []
                addresses = []
                offset = 0
                for size in sizes:
                    block = ctypes.create_string_buffer(max(1, size) + 64)
                    address = (ctypes.addressof(block) + 31) & ~15
                    ctypes.memset(address - 16, 0xA5, size + 32)
                    for j, x in enumerate(vec[offset:offset + size]):
                        ctypes.c_uint8.from_address(address + j).value = x
                    blocks.append(block)
                    addresses.append(address)
                    offset += size
                ptr_args = [0 if pm.get('kind') == 'null' else addresses[pm['allocation']] for pm in pointer_map]
                args = [bits_to_native(v, t) for v, t in zip(vec[total:], types)]
                try:
                    value = normalize_output(fn(*ptr_args, *args), ret)
                except Exception:
                    canary_ok = False
                    break
                memory = [[ctypes.c_uint8.from_address(address + j).value for j in range(size)] for address, size in zip(addresses, sizes)]
                for address, size in zip(addresses, sizes):
                    if ctypes.string_at(address - 16, 16) != b'\xA5' * 16 or ctypes.string_at(address + size, 16) != b'\xA5' * 16:
                        canary_ok = False
                        break
                if not canary_ok:
                    break
                observed.append((value, memory))
            if canary_ok and len(observed) == 2 and observed[0] != observed[1]:
                return {
                    'diverged': True,
                    'input_bits': vec,
                    'telemetry': {
                        'enabled': True,
                        'vectors_tested': tested,
                        'diverged': True,
                        'elapsed_ms': round((time.monotonic() - started) * 1000, 3),
                    },
                }
        return {
            'diverged': False,
            'telemetry': {
                'enabled': True,
                'vectors_tested': tested,
                'diverged': False,
                'elapsed_ms': round((time.monotonic() - started) * 1000, 3),
            },
        }
    return callback
