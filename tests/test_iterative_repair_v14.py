import json
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from automatch import pipeline, rustc_repair


class IterativeRepairV14Tests(unittest.TestCase):
    def test_rustc_diagnostic_repair_delimiter_mut_and_type(self):
        # 1. Mismatched closing delimiter (VERT Fig. 4)
        src_delim = 'pub fn f(x: u32) -> u32 {\n    let y = (x + 1];\n    y\n}\n'
        fn1 = {'line': 1, 'column': 1, 'end_line': 4, 'end_column': 2}
        err_delim = (
            'error: mismatched closing delimiter: `]`\n'
            ' --> src/lib.rs:2:19\n'
            '  |\n'
            '2 |     let y = (x + 1];\n'
            '  |             ^ unclosed delimiter\n'
        )
        fixed, applied1 = rustc_repair.apply_rustc_repairs(fn1, src_delim, err_delim)
        self.assertTrue(applied1)
        self.assertEqual(applied1[0]['kind'], 'rustc_delimiter_fix')
        self.assertIn('(x + 1)', fixed)

        # 2. E0384 missing mut on local binding
        src_mut = 'pub fn g(x: u32) -> u32 {\n    let acc = x;\n    acc = acc + 1;\n    acc\n}\n'
        fn2 = {'line': 1, 'column': 1, 'end_line': 5, 'end_column': 2}
        err_mut = 'error[E0384]: cannot assign twice to immutable variable `acc`\n --> src/lib.rs:3:5'
        fixed2, applied2 = rustc_repair.apply_rustc_repairs(fn2, src_mut, err_mut)
        self.assertTrue(applied2)
        self.assertEqual(applied2[0]['kind'], 'rustc_mut_binding')
        self.assertIn('let mut acc', fixed2)

        # 3. E0308 trailing semicolon returning () instead of u32
        src_semi = 'pub fn h(x: u32) -> u32 {\n    x + 1;\n}\n'
        fn3 = {'line': 1, 'column': 1, 'end_line': 3, 'end_column': 2}
        err_semi = 'error[E0308]: mismatched types\n --> src/lib.rs:2:5\nexpected `u32`, found `()`\nhelp: consider removing this semicolon:\nremove this semicolon to return this value'
        fixed3, applied3 = rustc_repair.apply_rustc_repairs(fn3, src_semi, err_semi)
        self.assertTrue(applied3)
        self.assertEqual(applied3[0]['kind'], 'rustc_remove_semicolon')
        self.assertIn('    x + 1\n', fixed3)

    def test_iterative_counterexample_guided_repair_fixes_real_bugs(self):
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            cdir, rdir, out = t / 'c', t / 'rust', t / 'out'
            cdir.mkdir(); rdir.mkdir()
            (cdir / 'bugs.c').write_text('''
#include <stdint.h>
typedef struct Cfg {
    uint64_t blk_size;
    uint8_t delim;
} Cfg;
void set_blk(Cfg *p, uint64_t val) {
    p->blk_size = val;
}
uint32_t grid_bug(uint32_t m_raw, uint32_t n_raw) {
    uint32_t m = (m_raw & 3u) + 1u;
    uint32_t n = (n_raw & 3u) + 1u;
    uint32_t memo[4][4];
    for (uint32_t i = 0; i < 4; i++)
        for (uint32_t j = 0; j < 4; j++) memo[i][j] = 1u;
    for (uint32_t i = 1; i < m; i++)
        for (uint32_t j = 1; j < n; j++) memo[i][j] = memo[i-1][j] + memo[i][j-1];
    return memo[m-1][n-1];
}
''')
            (rdir / 'Cargo.toml').write_text('[package]\nname = "repair_demo"\nversion = "0.1.0"\nedition = "2021"\n')
            (rdir / 'src').mkdir()
            (rdir / 'src' / 'lib.rs').write_text('''
pub struct Cfg {
    pub blk_size: u64,
    pub delim: u8,
}
pub fn set_blk(p: &mut Cfg, val: u64) {
    if val != 0 {
        p.blk_size = val;
    }
}
pub fn grid_bug(m_raw: u32, n_raw: u32) -> u32 {
    let m = ((m_raw & 3) + 1) as usize;
    let n = ((n_raw & 3) + 1) as usize;
    let mut memo = [[1u32; 4]; 4];
    let mut i = 1usize;
    while i < m {
        let mut j = 1usize;
        while j < n {
            memo[i][j] = memo[i - 1][j].wrapping_add(memo[i][j - 1]);
            j += 1;
        }
        i += 1;
    }
    memo[m - 1][n - 1]
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn test_basic() {
        let mut c = Cfg { blk_size: 7, delim: 1 };
        set_blk(&mut c, 42);
        assert_eq!(c.blk_size, 42);
        assert_eq!(grid_bug(2, 2), 6);
    }
}
''')
            pipeline.main([
                '--project', 'repair_demo',
                '--c-root', str(cdir),
                '--rust-root', str(rdir),
                '--out', str(out),
                '--k', '2',
                '--max-functions', '10',
                '--max-checks', '20',
                '--max-agent-calls', '0',
                '--timeout', '45',
                '--repair',
                '--repair-max-functions', '4',
                '--repair-max-patches', '6',
                '--repair-rounds', '3',
            ])
            rep = json.loads((out / 'repair-summary.json').read_text())
            self.assertGreaterEqual(rep['accepted_candidate_repairs'], 1, rep)
            accepted_patches = [p['edit']['qualified_name'] for x in rep.get('results', []) if x.get('accepted') for p in x.get('patches', []) if p.get('status') == 'ACCEPTED_CANDIDATE_PATCH']
            self.assertIn('set_blk', accepted_patches, rep)
            self.assertFalse(rep['original_sources_modified'])
            # Confirm original source directory was NEVER modified in place
            self.assertIn('if val != 0', (rdir / 'src' / 'lib.rs').read_text())

    def test_iterative_repair_rejects_regressing_patch(self):
        """A candidate patch that breaks Rust unit tests MUST be rejected even if equivalent to C."""
        with tempfile.TemporaryDirectory() as tmp:
            t = Path(tmp)
            cdir, rdir, out = t / 'c', t / 'rust', t / 'out'
            cdir.mkdir(); rdir.mkdir()
            (cdir / 'neg.c').write_text('#include <stdint.h>\nuint32_t f(uint32_t x) { return x + 1u; }\n')
            (rdir / 'Cargo.toml').write_text('[package]\nname = "reg_demo"\nversion = "0.1.0"\nedition = "2021"\n')
            (rdir / 'src').mkdir()
            (rdir / 'src' / 'lib.rs').write_text('''
pub fn f(x: u32) -> u32 { x.wrapping_sub(1) }
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn enforces_sub_behavior() {
        assert_eq!(f(10), 9);
    }
}
''')
            pipeline.main([
                '--project', 'reg_demo',
                '--c-root', str(cdir),
                '--rust-root', str(rdir),
                '--out', str(out),
                '--k', '1',
                '--max-functions', '5',
                '--max-checks', '10',
                '--max-agent-calls', '0',
                '--timeout', '30',
                '--repair',
                '--repair-max-functions', '2',
                '--repair-max-patches', '4',
                '--repair-rounds', '2',
            ])
            rep = json.loads((out / 'repair-summary.json').read_text())
            self.assertEqual(rep['accepted_candidate_repairs'], 0, rep)


if __name__ == '__main__':
    unittest.main()
