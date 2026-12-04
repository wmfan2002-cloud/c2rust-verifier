pub struct AvlNode {
    pub key: i32,
    pub left: Option<Box<AvlNode>>,
    pub right: Option<Box<AvlNode>>,
}

pub struct Buffer {
    pub capacity: usize,
    pub length: usize,
}

pub struct CsvOpts {
    pub options: u8,
    pub delim: u8,
    pub status: i32,
}

/* 1. VERT Table 3: avl_minvalue (equivalent safe Rust) */
pub fn avl_minvalue_ok(root: Option<&AvlNode>) -> i32 {
    let mut cur = match root {
        None => return 0,
        Some(n) => n,
    };
    while let Some(ref l) = cur.left {
        cur = l;
    }
    cur.key
}

/* 2. VERT Table 3: avl_rotate_left (safe Rust in-place rotation using Option<Box<AvlNode>>!) */
pub fn avl_rotate_left_ok(root: &mut Option<Box<AvlNode>>) {
    if let Some(ref mut node) = root {
        if let Some(mut r) = node.right.take() {
            core::mem::swap(&mut node.key, &mut r.key);
            let orig_left = node.left.take();
            let r_left = r.left.take();
            let r_right = r.right.take();
            r.left = orig_left;
            r.right = r_left;
            node.left = Some(r);
            node.right = r_right;
        }
    }
}

/* 3. VERT Table 3 & Fig. 13: brotli_parse_int (safe Rust returning Option<u32>) */
pub fn brotli_parse_int_ok(s: &[u8], low: u32, high: u32) -> Option<u32> {
    if s.is_empty() || s.len() > 4 {
        return None;
    }
    let mut value: u32 = 0;
    for &c in s {
        if c < b'0' || c > b'9' {
            return None;
        }
        value = value * 10 + ((c - b'0') as u32);
    }
    if value < low || value > high {
        return None;
    }
    Some(value)
}

/* 4. brotli_parse_int off-by-one bug (`value >= high`) */
pub fn brotli_parse_int_bug(s: &[u8], low: u32, high: u32) -> Option<u32> {
    if s.is_empty() || s.len() > 4 {
        return None;
    }
    let mut value: u32 = 0;
    for &c in s {
        if c < b'0' || c > b'9' {
            return None;
        }
        value = value * 10 + ((c - b'0') as u32);
    }
    if value < low || value >= high {
        return None;
    }
    Some(value + 10000)
}

/* 5. VERT Table 3: buffer_new (safe Rust Box<Buffer>) */
pub fn buffer_new_ok(cap: usize) -> Box<Buffer> {
    Box::new(Buffer {
        capacity: cap,
        length: 0,
    })
}

/* 6. VERT Table 3: ht_hashkey (equivalent safe Rust byte-slice hash) */
pub fn ht_hashkey_ok(key: &[u8]) -> u64 {
    let mut h: u64 = 2166136261u64;
    for &b in key {
        h ^= b as u64;
        h = h.wrapping_mul(16777619u64);
    }
    h
}

/* 7. VERT Table 3: libcsv_get_opts */
pub fn libcsv_get_opts_ok(p: &CsvOpts) -> u8 {
    p.options
}

/* 8. VERT Table 3 & Table 4: libtree_is_sorted (unbounded QF_ABV induction!) */
pub fn libtree_is_sorted_ok(arr: &[i64]) -> bool {
    for i in 1..arr.len() {
        if arr[i - 1] > arr[i] {
            return false;
        }
    }
    true
}

/* 9. libtree_is_sorted descending bug (`<=` fails on equal adjacent elements) */
pub fn libtree_is_sorted_bug(arr: &[i64]) -> bool {
    for i in 1..arr.len() {
        if arr[i - 1] <= arr[i] {
            return false;
        }
    }
    true
}

/* 10. VERT Fig. 1: unique_paths (equivalent bounded 4x4 grid DP) */
pub fn unique_paths_ok(m_raw: u32, n_raw: u32) -> u32 {
    let m = ((m_raw & 3) + 1) as usize;
    let n = ((n_raw & 3) + 1) as usize;
    let mut memo = [[1u32; 4]; 4];
    let mut i = 1usize;
    while i < m {
        let mut j = 1usize;
        while j < n {
            memo[i][j] = memo[i - 1][j] + memo[i][j - 1];
            j += 1;
        }
        i += 1;
    }
    memo[m - 1][n - 1]
}

/* 11. VERT Fig. 1 operator bug (`-` instead of `+` in recurrence) */
pub fn unique_paths_bug(m_raw: u32, n_raw: u32) -> u32 {
    let m = ((m_raw & 3) + 1) as usize;
    let n = ((n_raw & 3) + 1) as usize;
    let mut memo = [[2u32; 4]; 4];
    let mut i = 1usize;
    while i < m {
        let mut j = 1usize;
        while j < n {
            memo[i][j] = memo[i - 1][j] - memo[i][j - 1];
            j += 1;
        }
        i += 1;
    }
    memo[m - 1][n - 1]
}

/* 12. Unbounded XOR reduction */
pub fn unbounded_xor_ok(arr: &[u64]) -> u64 {
    let mut acc: u64 = 0;
    for &x in arr {
        acc ^= x;
    }
    acc
}

/* 13. Non-inductive data-dependent loop exceeding loop_bound -> UNKNOWN + Verus export */
pub fn collatz_cutoff_unknown(x: u32) -> u32 {
    let mut n = (x & 0xFF) + 1;
    let mut steps: u32 = 0;
    while n > 1 {
        if (n & 1) == 0 {
            n >>= 1;
        } else {
            n = n.wrapping_mul(3).wrapping_add(1);
        }
        steps = steps.wrapping_add(1);
    }
    steps
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn smoke_vert_functions() {
        let t = AvlNode { key: 5, left: Some(Box::new(AvlNode { key: 2, left: None, right: None })), right: None };
        assert_eq!(avl_minvalue_ok(Some(&t)), 2);
        assert_eq!(brotli_parse_int_ok(b"42", 0, 100), Some(42));
        let b = buffer_new_ok(16);
        assert_eq!(b.capacity, 16);
        assert_eq!(ht_hashkey_ok(b""), 2166136261u64);
        let opts = CsvOpts { options: 3, delim: b',', status: 0 };
        assert_eq!(libcsv_get_opts_ok(&opts), 3);
        assert!(libtree_is_sorted_ok(&[1, 2, 2, 5]));
        assert_eq!(unique_paths_ok(0, 0), 1);
        assert_eq!(unique_paths_bug(0, 0), 2);
        assert_eq!(unbounded_xor_ok(&[3, 5]), 6);
        assert_eq!(collatz_cutoff_unknown(0), 0);
    }
}
