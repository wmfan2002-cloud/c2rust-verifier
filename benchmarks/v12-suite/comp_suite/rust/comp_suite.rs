// C-to-Rust Verifier v1.2 Compositional Verification Benchmark (comp_suite)

#[inline(never)]
pub fn clamp_scalar(x: i32, lo: i32, hi: i32) -> i32 {
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

#[inline(never)]
pub fn mix_step(x: u32) -> u32 {
    let y = (x ^ (x >> 16)).wrapping_mul(0x45d9f3b);
    y ^ (y >> 16)
}

#[inline(never)]
pub fn abs_diff(a: u32, b: u32) -> u32 {
    let d = a.wrapping_sub(b);
    if a >= b {
        d
    } else {
        0u32.wrapping_sub(d)
    }
}

#[inline(never)]
pub fn normalize_pair(a: i32, b: i32, lo: i32, hi: i32) -> i32 {
    let ca = clamp_scalar(a, lo, hi);
    let cb = clamp_scalar(b, lo, hi);
    (ca ^ cb).wrapping_add(ca & cb)
}

pub fn hash_quad(a: u32, b: u32, c: u32, d: u32) -> u32 {
    let h1 = mix_step(a);
    let h2 = mix_step(b);
    let h3 = mix_step(c);
    let h4 = mix_step(d);
    (h1 ^ h2).wrapping_add(h3 ^ h4)
}

pub fn manhattan_clamped(a: i32, b: i32, lo: i32, hi: i32) -> u32 {
    let norm = normalize_pair(a, b, lo, hi) as u32;
    let diff = abs_diff(a as u32, b as u32);
    norm ^ diff
}

pub fn score_window(x: i32, y: i32, lo: i32, hi: i32) -> u32 {
    let cx = clamp_scalar(x, lo, hi);
    let cy = clamp_scalar(y, lo, hi);
    let d = abs_diff(cx as u32, cy as u32);
    mix_step(d) ^ mix_step(cx as u32)
}

// Intentional semantic defect in caller (subtracts bias instead of adding)
pub fn caller_buggy_combine(x: i32, y: i32, lo: i32, hi: i32, bias: i32) -> i32 {
    let cx = clamp_scalar(x, lo, hi);
    let cy = clamp_scalar(y, lo, hi);
    cx.wrapping_add(cy).wrapping_sub(bias)
}

#[inline(never)]
pub fn unverified_oracle(mut x: u64) -> u64 {
    let mut steps: u64 = 0;
    while x > 1 {
        if (x & 1) != 0 {
            x = x.wrapping_mul(3).wrapping_add(1);
        } else {
            x >>= 1;
        }
        steps = steps.wrapping_add(1);
    }
    steps
}

pub fn caller_unverified_dep(x: u64, y: u64) -> u64 {
    unverified_oracle(x).wrapping_add(y)
}
