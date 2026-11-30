import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from automatch import extract, memory, unbounded_proof, verify
from automatch.vendor.verify_ir import verify as verify_scalar_ir


class TieredPbtUnboundedV14Tests(unittest.TestCase):
    def test_tier1_pbt_prefilter_fast_different_with_witness_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            cdir, rdir, out = t / 'c', t / 'rust', t / 'out'
            cdir.mkdir(); rdir.mkdir()
            (cdir / 'm.c').write_text('#include <stdint.h>\nuint32_t f(uint32_t x, uint32_t y) { return x + y; }\n')
            (rdir / 'lib.rs').write_text('pub fn f(x: u32, y: u32) -> u32 { x.wrapping_sub(y) }\n')
            c_fns, r_fns = extract.extract_pair(cdir, rdir)
            cf = c_fns[0].to_dict()
            rf = r_fns[0].to_dict()
            mapping = [{'c_arg': 'x', 'rust_arg': 'x'}, {'c_arg': 'y', 'rust_arg': 'y'}]
            tok = verify._PBT_PREFILTER_CTX.set(True)
            try:
                res = verify.verify_pair(cf, rf, mapping, cdir, rdir, out, timeout_s=30.0)
            finally:
                verify._PBT_PREFILTER_CTX.reset(tok)
            self.assertEqual(res['status'], 'DIFFERENT', res)
            self.assertEqual(res['counterexample'].get('discovery_tier'), 'native_pbt_prefilter', res)
            self.assertTrue((res.get('pbt_prefilter') or {}).get('diverged'), res)
            self.assertTrue((out / 'query-witness.smt2').is_file())
            self.assertTrue(res.get('query_replay', {}).get('matches'), res)

    def test_tier1_pbt_never_hides_memory_or_arithmetic_ub(self):
        """CRITICAL SOUNDNESS: PBT pre-filter runs ONLY AFTER safety == unsat,
        so C UB (use-after-free, double-free, signed overflow) ALWAYS returns UNKNOWN,
        NEVER DIFFERENT."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            cdir, rdir, out = t / 'c', t / 'rust', t / 'out'
            cdir.mkdir(); rdir.mkdir()
            (cdir / 'ub.c').write_text('''
#include <stdlib.h>
#include <stdint.h>
int32_t uaf_fn(int32_t x) {
    int32_t *p = (int32_t *)malloc(sizeof(int32_t));
    if (!p) return 0;
    *p = x;
    free(p);
    return *p;
}
int32_t signed_ovf(int32_t x) {
    return x + 100;
}
''')
            (rdir / 'lib.rs').write_text('''
pub fn uaf_fn(x: i32) -> i32 { x.wrapping_add(1) }
pub fn signed_ovf(x: i32) -> i32 { x.wrapping_sub(5) }
''')
            c_list, r_list = extract.extract_pair(cdir, rdir)
            c_fns = {f.name: f.to_dict() for f in c_list}
            r_fns = {f.name: f.to_dict() for f in r_list}
            tok = verify._PBT_PREFILTER_CTX.set(True)
            try:
                r_uaf = verify.verify_pair(c_fns['uaf_fn'], r_fns['uaf_fn'], [{'c_arg': 'x', 'rust_arg': 'x'}], cdir, rdir, out / 'uaf', timeout_s=30.0)
                r_ovf = verify.verify_pair(c_fns['signed_ovf'], r_fns['signed_ovf'], [{'c_arg': 'x', 'rust_arg': 'x'}], cdir, rdir, out / 'ovf', timeout_s=30.0)
            finally:
                verify._PBT_PREFILTER_CTX.reset(tok)
            self.assertEqual(r_uaf['status'], 'UNKNOWN', r_uaf)
            self.assertFalse((r_uaf.get('pbt_prefilter') or {}).get('hit', False))
            self.assertIn('use_after_free', {v['kind'] for v in r_uaf.get('safety_violations', [])})
            self.assertEqual(r_ovf['status'], 'UNKNOWN', r_ovf)
            self.assertFalse((r_ovf.get('pbt_prefilter') or {}).get('hit', False))

    def test_unbounded_qfabv_loop_induction_proves_sorted_and_hash(self):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            cdir, rdir, out = t / 'c', t / 'rust', t / 'out'
            cdir.mkdir(); rdir.mkdir()
            (cdir / 'loops.c').write_text('''
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
bool is_sorted(const int64_t *a, size_t n) {
    for (size_t i = 1; i < n; i++) {
        if (a[i - 1] > a[i]) return false;
    }
    return true;
}
uint64_t hash_bytes(const uint8_t *k, size_t n) {
    uint64_t h = 2166136261ULL;
    for (size_t i = 0; i < n; i++) {
        h ^= (uint64_t)k[i];
        h *= 16777619ULL;
    }
    return h;
}
''')
            (rdir / 'lib.rs').write_text('''
pub fn is_sorted(a: &[i64]) -> bool {
    let mut i = 1usize;
    while i < a.len() {
        if a[i - 1] > a[i] { return false; }
        i += 1;
    }
    true
}
pub fn hash_bytes(k: &[u8]) -> u64 {
    let mut h: u64 = 2166136261;
    for &b in k {
        h ^= b as u64;
        h = h.wrapping_mul(16777619);
    }
    h
}
''')
            c_list, r_list = extract.extract_pair(cdir, rdir)
            c_fns = {f.name: f.to_dict() for f in c_list}
            r_fns = {f.name: f.to_dict() for f in r_list}
            for name in ['is_sorted', 'hash_bytes']:
                rels = memory.proposals(c_fns[name], r_fns[name], bound=3, loop_bound=16)
                self.assertTrue(rels)
                ind = unbounded_proof.verify_unbounded_array_loop(c_fns[name], r_fns[name], rels[0], cdir, rdir, out / name, timeout_s=30.0)
                self.assertIsNotNone(ind, f'induction returned None for {name}')
                self.assertEqual(ind['status'], 'PROVED_SCOPED', ind)
                meta = ind['unbounded_induction']
                self.assertTrue(meta['verified'])
                self.assertEqual(meta['logic'], 'QF_ABV')
                self.assertEqual((meta['base_query'], meta['step_query'], meta['post_query']), ('unsat', 'unsat', 'unsat'))
                self.assertTrue(meta['independent_replay'])
                self.assertGreater(meta['max_slice_elements'], 10**15)

    def test_unbounded_induction_rejects_bug_and_fails_closed_on_signed_ub(self):
        """CRITICAL SOUNDNESS: Unbounded QF_ABV induction must reject buggy loops AND
        fail closed (return None) when C has signed overflow UB (`add nsw`)."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            cdir, rdir, out = t / 'c', t / 'rust', t / 'out'
            cdir.mkdir(); rdir.mkdir()
            (cdir / 'neg.c').write_text('''
#include <stddef.h>
#include <stdint.h>
#include <stdbool.h>
bool is_sorted_bug(const int64_t *a, size_t n) {
    for (size_t i = 1; i < n; i++) {
        if (a[i - 1] > a[i]) return false;
    }
    return true;
}
int64_t sum_signed_ub(const int64_t *a, size_t n) {
    int64_t s = 0;
    for (size_t i = 0; i < n; i++) s += a[i];
    return s;
}
''')
            (rdir / 'lib.rs').write_text('''
pub fn is_sorted_bug(a: &[i64]) -> bool {
    let mut i = 1usize;
    while i < a.len() {
        if a[i - 1] >= a[i] { return false; }
        i += 1;
    }
    true
}
pub fn sum_signed_ub(a: &[i64]) -> i64 {
    let mut s: i64 = 0;
    for &x in a { s = s.wrapping_add(x); }
    s
}
''')
            c_list, r_list = extract.extract_pair(cdir, rdir)
            c_fns = {f.name: f.to_dict() for f in c_list}
            r_fns = {f.name: f.to_dict() for f in r_list}
            for name in ['is_sorted_bug', 'sum_signed_ub']:
                rels = memory.proposals(c_fns[name], r_fns[name], bound=3, loop_bound=16)
                self.assertTrue(rels)
                ind = unbounded_proof.verify_unbounded_array_loop(c_fns[name], r_fns[name], rels[0], cdir, rdir, out / name, timeout_s=30.0)
                self.assertIsNone(ind, f'induction MUST reject/fail-closed on {name}, got {ind}')

    def test_verus_obligation_scaffold_exported_on_loop_bound_cutoff(self):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            cdir, rdir, out = t / 'c', t / 'rust', t / 'out'
            cdir.mkdir(); rdir.mkdir()
            (cdir / 'cut.c').write_text('''
#include <stdint.h>
uint32_t collatz(uint32_t x) {
    uint32_t n = (x & 0xFFu) + 1u;
    uint32_t s = 0;
    while (n > 1u) {
        n = (n & 1u) == 0u ? (n >> 1u) : (3u * n + 1u);
        s++;
    }
    return s;
}
''')
            (rdir / 'lib.rs').write_text('''
pub fn collatz(x: u32) -> u32 {
    let mut n = (x & 0xFF) + 1;
    let mut s = 0u32;
    while n > 1 {
        n = if (n & 1) == 0 { n >> 1 } else { 3u32.wrapping_mul(n).wrapping_add(1) };
        s = s.wrapping_add(1);
    }
    s
}
''')
            c_fns, r_fns = extract.extract_pair(cdir, rdir)
            cf = c_fns[0].to_dict()
            rf = r_fns[0].to_dict()
            tok = verify._EXPORT_VERUS_CTX.set(True)
            try:
                res = verify.verify_pair(cf, rf, [{'c_arg': 'x', 'rust_arg': 'x'}], cdir, rdir, out, timeout_s=30.0)
            finally:
                verify._EXPORT_VERUS_CTX.reset(tok)
            self.assertEqual(res['status'], 'UNKNOWN', res)
            vo = res.get('verus_obligation')
            self.assertIsNotNone(vo, res)
            self.assertFalse(vo.get('changes_verdict', True))
            self.assertEqual(vo.get('evidence_status'), 'UNVERIFIED_PROOF_OBLIGATION_SCAFFOLD')
            rs_file = out / vo['verus_file']
            self.assertTrue(rs_file.is_file())
            txt = rs_file.read_text()
            self.assertIn('verus!', txt)
            self.assertIn('UNVERIFIED', txt)

    def test_deferred_poison_select_soundness(self):
        # Harmless compiler-speculated add nuw nsw discarded by select -> PROVED_SCOPED
        safe_ir = '''
define i32 @f(i32 %0) {
  %2 = add i32 %0, -66560
  %3 = icmp ult i32 %2, 40
  %4 = add nuw nsw i32 %0, 40
  %5 = select i1 %3, i32 %4, i32 %0
  ret i32 %5
}
'''
        r_safe = verify_scalar_ir(safe_ir, safe_ir, 'f')
        self.assertEqual(r_safe['status'], 'PROVED_SCOPED', r_safe)

        # Real poison REACHING the taken branch of select -> MUST fail closed as UNKNOWN!
        bad_select_ir = '''
define i32 @f(i32 %0) {
  %3 = icmp ugt i32 %0, 100
  %4 = add nuw nsw i32 %0, 40
  %5 = select i1 %3, i32 %4, i32 %0
  ret i32 %5
}
'''
        r_bad_sel = verify_scalar_ir(bad_select_ir, bad_select_ir, 'f')
        self.assertEqual(r_bad_sel['status'], 'UNKNOWN', r_bad_sel)

        # Poison reaching a conditional branch condition -> MUST fail closed as UNKNOWN!
        bad_br_ir = '''
define i32 @f(i32 %0) {
  %4 = add nsw i32 %0, 40
  %c = icmp sgt i32 %4, 0
  br i1 %c, label %a, label %b
a:
  ret i32 1
b:
  ret i32 0
}
'''
        r_bad_br = verify_scalar_ir(bad_br_ir, bad_br_ir, 'f')
        self.assertEqual(r_bad_br['status'], 'UNKNOWN', r_bad_br)


if __name__ == '__main__':
    unittest.main()
