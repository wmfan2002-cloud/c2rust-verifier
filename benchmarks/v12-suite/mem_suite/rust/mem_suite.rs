// C-to-Rust Verifier v1.2 Advanced Memory & Pointer Benchmark (mem_suite)

pub struct Pair {
    pub first: i32,
    pub second: i32,
}

// 1. Equivalent under both disjoint (a != b) and aliased (a == b)
pub unsafe fn update_alias_safe(a: *mut i32, b: *mut i32, k: i32) {
    *a = (*a).wrapping_add(k);
    *b = (*b).wrapping_add(*a);
}

// 2. Intentional aliasing bug: caches *a and *b before writing (diverges when a == b)
pub unsafe fn update_alias_bug(a: *mut i32, b: *mut i32) {
    let va = *a;
    let vb = *b;
    *a = va.wrapping_add(vb);
    *b = va.wrapping_add(vb).wrapping_add(vb);
}

// 3. Nullable single pointer with safe is_null guard
pub unsafe fn nullable_inc(p: *mut i32, delta: i32) -> i32 {
    if p.is_null() {
        return 0;
    }
    *p = (*p).wrapping_add(delta);
    1
}

// 4. Nullable + potentially aliased pointer pair
pub unsafe fn nullable_pair_add(dst: *mut i32, src: *const i32) -> i32 {
    if dst.is_null() || src.is_null() {
        return 0;
    }
    *dst = (*dst).wrapping_add(*src);
    *dst
}

// 5. Rust guards NULL while C dereferences unconditionally -> UNKNOWN (memory safety)
pub unsafe fn unchecked_null_deref(p: *const i16, fallback: i16) -> i16 {
    if p.is_null() {
        fallback
    } else {
        *p
    }
}

// 6. Explicit pointer equality check + value comparison
pub unsafe fn ptr_eq_branch(a: *const i32, b: *const i32) -> i32 {
    if a == b {
        return 0;
    }
    if *a < *b {
        -1
    } else if *a > *b {
        1
    } else {
        0
    }
}

// 7. Cross-allocation conditional pointer select + write
pub unsafe fn select_ptr_write(flag: i32, a: *mut i32, b: *mut i32, val: i32) {
    let target = if flag != 0 { a } else { b };
    *target = val;
}

// 8. Bounded slice sum matching pointer offset arithmetic
pub fn array_offset_sum(arr: &[i32]) -> i32 {
    let mut sum: i32 = 0;
    for &x in arr {
        sum = sum.wrapping_add(x);
    }
    sum
}

// 9. Safe Rust slice sum paired with buggy C off-by-one OOB read
pub fn array_oob_read(arr: &[i16]) -> i16 {
    let mut sum: i16 = 0;
    for &x in arr {
        sum = sum.wrapping_add(x);
    }
    sum
}

// 10. Struct pointer field swap
pub fn struct_ptr_swap(p: &mut Pair) {
    let tmp = p.first;
    p.first = p.second;
    p.second = tmp;
}

// 11. Bounded heap allocation via Box::new
pub fn heap_alloc_compute_free(a: i32, b: i32) -> i32 {
    let buf = Box::new([a, b]);
    (buf[0] ^ buf[1]).wrapping_add(1)
}

// 12. Paired with C uninitialized heap read
pub fn heap_uninit_read(a: i32) -> i32 {
    a
}
