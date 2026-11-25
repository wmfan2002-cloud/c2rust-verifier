#[inline(never)]
pub unsafe fn mix_pair(a: *mut u32, b: *mut u32, k: i32) -> u32 {
    let av = *a;
    let bv = *b;
    let ku = k as u32;
    *a = av.wrapping_add(bv).wrapping_add(ku);
    *b = (*b).wrapping_add(1);
    (*a) ^ (*b)
}

#[inline(never)]
pub unsafe fn double_mix(x: *mut u32, y: *mut u32, k: i32) -> u32 {
    let r1 = mix_pair(x, y, k);
    let r2 = mix_pair(x, y, k.wrapping_add(2));
    r1.wrapping_add(r2)
}

pub unsafe fn triple_mix(x: *mut u32, y: *mut u32, k: i32) -> u32 {
    let r1 = double_mix(x, y, k);
    let r2 = mix_pair(x, y, k.wrapping_add(5));
    r1 ^ r2
}

pub unsafe fn double_mix_bug(x: *mut u32, y: *mut u32, k: i32) -> u32 {
    // Bug: omits + 1 and swaps call order on k+9
    let r1 = mix_pair(x, y, k);
    let r2 = mix_pair(x, y, k.wrapping_add(9));
    r1.wrapping_add(r2)
}

#[inline(never)]
pub fn disjoint_only_helper(a: &mut u32, b: &mut u32) -> u32 {
    *a = (*a).wrapping_add(3);
    *b = (*b).wrapping_add(5);
    (*a).wrapping_add(*b)
}

pub unsafe fn caller_aliased_violation(p: *mut u32) -> u32 {
    *p = (*p).wrapping_add(8);
    (*p).wrapping_mul(2)
}

#[inline(never)]
pub fn nonnull_read_helper(p: &u32) -> u32 {
    (*p).wrapping_add(17)
}

pub fn caller_null_violation(p: Option<&u32>) -> u32 {
    match p {
        Some(r) => nonnull_read_helper(r).wrapping_add(99),
        None => 0,
    }
}

pub fn heap_roundtrip_ok(x: u32) -> u32 {
    let b = Box::new(x ^ 0x55AA);
    let v = (*b).wrapping_add(7);
    drop(b);
    v
}

pub fn heap_uaf_bug(x: u32) -> u32 {
    x.wrapping_add(3)
}

pub fn heap_double_free_bug(x: u32) -> u32 {
    x.wrapping_add(11)
}

pub fn heap_uninit_memcpy_bug(x: u32) -> u32 {
    x
}
