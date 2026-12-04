import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from automatch import extract, string_contracts
from automatch.vendor.memory_ir import verify_memory


class StringContractsV14Tests(unittest.TestCase):
    def _verify_single(self, c_src: str, r_src: str, c_name: str, r_name: str, timeout: float = 45.0):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            cdir, rdir, out = t / 'c', t / 'rust', t / 'out'
            cdir.mkdir(); rdir.mkdir()
            (cdir / 'mod.c').write_text(c_src)
            (rdir / 'lib.rs').write_text(r_src)
            c_fns, r_fns = extract.extract_pair(cdir, rdir)
            cf = next(f.to_dict() for f in c_fns if f.name == c_name)
            rf = next(f.to_dict() for f in r_fns if f.name == r_name)
            rels = string_contracts.proposals(cf, rf, bound=3, loop_bound=16)
            self.assertTrue(rels, f'no bounded_c_string_slice proposal for {c_name} <-> {r_name}')
            return string_contracts.verify(cf, rf, rels[0], cdir, rdir, out, timeout_s=timeout)

    def test_cstr_strlen_and_suffix_proved(self):
        c_src = '''
#include <stddef.h>
#include <stdbool.h>
#include <string.h>
size_t my_len(const char *s) { return strlen(s); }
bool ends_gz(const char *s) {
    size_t n = strlen(s);
    return n >= 3 && s[n-3] == '.' && s[n-2] == 'g' && s[n-1] == 'z';
}
'''
        r_src = '''
pub fn my_len(s: &str) -> usize { s.len() }
pub fn ends_gz(s: &str) -> bool {
    let b = s.as_bytes();
    b.len() >= 3 && b[b.len() - 3] == b'.' && b[b.len() - 2] == b'g' && b[b.len() - 1] == b'z'
}
'''
        r1 = self._verify_single(c_src, r_src, 'my_len', 'my_len')
        self.assertEqual(r1['status'], 'PROVED_SCOPED', r1)
        self.assertEqual(r1['observation_contract']['kind'], 'bounded_c_string_slice')
        self.assertTrue(r1['observation_contract']['memory']['null_terminated_inputs'])
        self.assertTrue(r1['observation_contract']['memory']['ascii_utf8_restricted_inputs'])

        r2 = self._verify_single(c_src, r_src, 'ends_gz', 'ends_gz')
        self.assertEqual(r2['status'], 'PROVED_SCOPED', r2)

    def test_u8next_mixed_cstring_and_scalar_out_param(self):
        c_src = '''
#include <stdint.h>
int32_t u8next(const char *txt, int32_t *ch) {
    unsigned char b0 = (unsigned char)txt[0];
    if (b0 == 0) { *ch = 0; return 0; }
    if (b0 < 0x80u) { *ch = (int32_t)b0; return 1; }
    *ch = -1;
    return -1;
}
'''
        r_ok = '''
pub fn u8next(txt: &[u8], ch: &mut i32) -> i32 {
    if txt.is_empty() { *ch = 0; return 0; }
    let b0 = txt[0];
    if b0 < 0x80 { *ch = b0 as i32; 1 } else { *ch = -1; -1 }
}
'''
        r_bug = '''
pub fn u8next(txt: &[u8], ch: &mut i32) -> i32 {
    if txt.is_empty() { *ch = 0; return 0; }
    let b0 = txt[0];
    if b0 < 0x70 { *ch = b0 as i32; 1 } else { *ch = -1; -1 }
}
'''
        ok = self._verify_single(c_src, r_ok, 'u8next', 'u8next')
        self.assertEqual(ok['status'], 'PROVED_SCOPED', ok)
        diff = self._verify_single(c_src, r_bug, 'u8next', 'u8next')
        self.assertEqual(diff['status'], 'DIFFERENT', diff)

    def test_nullable_option_mut_slice_catches_null_bug(self):
        c_src = '''
#include <stddef.h>
#include <stdint.h>
size_t copy_or_measure(void *dest, size_t dsize, const void *src, size_t ssize) {
    unsigned char *d = (unsigned char *)dest;
    const unsigned char *s = (const unsigned char *)src;
    size_t pos = 0;
    for (size_t i = 0; i < ssize; i++) {
        if (d && pos < dsize) d[pos] = s[i];
        pos++;
    }
    return pos;
}
'''
        r_ok = '''
pub fn copy_or_measure(dest: Option<&mut [u8]>, src: &[u8]) -> usize {
    if let Some(d) = dest {
        let mut pos = 0usize;
        for &b in src {
            if pos < d.len() { d[pos] = b; }
            pos += 1;
        }
        pos
    } else {
        src.len()
    }
}
'''
        r_bug = '''
pub fn copy_or_measure(dest: Option<&mut [u8]>, src: &[u8]) -> usize {
    let Some(d) = dest else { return 0; };
    let mut pos = 0usize;
    for &b in src {
        if pos < d.len() { d[pos] = b; }
        pos += 1;
    }
    pos
}
'''
        ok = self._verify_single(c_src, r_ok, 'copy_or_measure', 'copy_or_measure')
        self.assertEqual(ok['status'], 'PROVED_SCOPED', ok)
        self.assertIn('null_byte_0', [t['topology'] for t in ok['topology_results']])

        diff = self._verify_single(c_src, r_bug, 'copy_or_measure', 'copy_or_measure')
        self.assertEqual(diff['status'], 'DIFFERENT', diff)
        self.assertEqual(diff['counterexample']['string_topology'], 'null_byte_0')

    def test_interior_ptr_offset_and_option_neg1_sentinel(self):
        c_src = '''
#include <stddef.h>
#include <stdint.h>
const char *skip_digits(const char *s) {
    while (*s >= '0' && *s <= '9') s++;
    return s;
}
int32_t parse_u(const char *s, size_t len, uint32_t hi) {
    if (len == 0 || len > 3) return -1;
    uint32_t v = 0;
    for (size_t i = 0; i < len; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c < '0' || c > '9') return -1;
        v = v * 10u + (uint32_t)(c - '0');
    }
    if (v > hi) return -1;
    return (int32_t)v;
}
'''
        r_src = '''
pub fn skip_digits(s: &str) -> &str {
    let b = s.as_bytes();
    let mut i = 0usize;
    while i < b.len() && b[i] >= b'0' && b[i] <= b'9' { i += 1; }
    &s[i..]
}
pub fn parse_u(s: &[u8], hi: u32) -> Option<u32> {
    if s.is_empty() || s.len() > 3 { return None; }
    let mut v = 0u32;
    for &c in s {
        if c < b'0' || c > b'9' { return None; }
        v = v * 10 + (c - b'0') as u32;
    }
    if v > hi { return None; }
    Some(v)
}
'''
        r1 = self._verify_single(c_src, r_src, 'skip_digits', 'skip_digits')
        self.assertEqual(r1['status'], 'PROVED_SCOPED', r1)
        r2 = self._verify_single(c_src, r_src, 'parse_u', 'parse_u')
        self.assertEqual(r2['status'], 'PROVED_SCOPED', r2)

    def test_unterminated_cstring_and_non_ascii_fail_closed(self):
        # Unterminated buffer passed to @strlen MUST fail closed as UNKNOWN (out_of_bounds)
        ir = '''
declare i64 @strlen(ptr)
define i64 @entry(ptr %p) {
  %n = call i64 @strlen(ptr %p)
  ret i64 %n
}
'''
        allocs = [{'bytes': 4, 'elements': 4, 'element': 'u8', 'mutable': False}]
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            res_unterm = verify_memory(ir, ir, 'entry', allocs, 15000, t / 'unterm.smt2', domain='all', byte_constraints=[])
            self.assertEqual(res_unterm['status'], 'UNKNOWN', res_unterm)
            kinds = {v['kind'] for v in res_unterm.get('safety_violations', [])}
            self.assertIn('out_of_bounds', kinds, res_unterm)

            # With explicit cstring constraint, the exact same @strlen proves PROVED_SCOPED!
            bcs = [{'allocation': 0, 'kind': 'cstring', 'payload_length': 3, 'ascii_only': True}]
            res_term = verify_memory(ir, ir, 'entry', allocs, 15000, t / 'term.smt2', domain='all', byte_constraints=bcs)
            self.assertEqual(res_term['status'], 'PROVED_SCOPED', res_term)

            # Non-ASCII check: unreachable panic branch when byte > 0x7F MUST fail closed without ascii_only!
            ascii_guard_ir = '''
define i64 @entry(ptr %p) {
start:
  %b = load i8, ptr %p, align 1
  %bad = icmp slt i8 %b, 0
  br i1 %bad, label %trap, label %ok
trap:
  unreachable
ok:
  ret i64 1
}
'''
            res_non_ascii = verify_memory(ascii_guard_ir, ascii_guard_ir, 'entry', allocs, 15000, t / 'non_ascii.smt2', domain='all', byte_constraints=[])
            self.assertEqual(res_non_ascii['status'], 'UNKNOWN', res_non_ascii)
            self.assertIn('unreachable_reached', {v['kind'] for v in res_non_ascii.get('safety_violations', [])})

            res_ascii_ok = verify_memory(ascii_guard_ir, ascii_guard_ir, 'entry', allocs, 15000, t / 'ascii_ok.smt2', domain='all', byte_constraints=bcs)
            self.assertEqual(res_ascii_ok['status'], 'PROVED_SCOPED', res_ascii_ok)


if __name__ == '__main__':
    unittest.main()
