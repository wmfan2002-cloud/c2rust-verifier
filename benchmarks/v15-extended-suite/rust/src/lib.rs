use std::io::Cursor;

/* === 1. Bounded realloc & heap lifecycle === */

pub fn realloc_grow_sum(a: i32, b: i32, c: i32) -> i32 {
    let v: Vec<i32> = vec![a, b, c];
    v[0].wrapping_add(v[1]).wrapping_add(v[2])
}

pub fn realloc_shrink_prefix(a: i32, b: i32, c: i32) -> i32 {
    let mut v: Vec<i32> = vec![a, b, c];
    v.truncate(2);
    v[0].wrapping_add(v[1])
}

pub fn realloc_null_alloc(x: i32) -> i32 {
    let b = Box::new(x);
    (*b) ^ 0x5A
}

pub fn realloc_buggy_sum(a: i32, b: i32, c: i32) -> i32 {
    let v: Vec<i32> = vec![a, b, c];
    // Intentional bug: subtracts c instead of adding c
    v[0].wrapping_add(v[1]).wrapping_sub(v[2])
}

pub fn realloc_use_after_old_ptr(a: i32, _b: i32) -> i32 {
    a
}

/* === 2. Bounded ownership (malloc/free <-> Box<T> / Option<Box<T>>) === */

pub fn box_create_doubled(x: i32) -> Box<i32> {
    Box::new(x.wrapping_mul(2))
}

pub fn box_option_positive(x: i32) -> Option<Box<i32>> {
    if x <= 0 {
        None
    } else {
        Some(Box::new(x))
    }
}

pub fn box_consume_and_free(owned: Box<i32>, delta: i32) -> i32 {
    (*owned).wrapping_add(delta)
}

pub fn box_consume_buggy_val(owned: Box<i32>, delta: i32) -> i32 {
    // Intentional semantic bug: +1 off-by-one
    (*owned).wrapping_add(delta).wrapping_add(1)
}

pub fn box_consume_memory_leak(owned: Box<i32>, delta: i32) -> i32 {
    (*owned).wrapping_add(delta)
}

/* === 3. Same-allocation pointer subtraction === */

pub fn ptr_span_diff(buf: &[u8]) -> i64 {
    let mut i = 0usize;
    while i < buf.len() && buf[i] != 0 {
        i += 1;
    }
    i as i64
}

pub fn ptr_span_diff_buggy(buf: &[u8]) -> i64 {
    let mut i = 0usize;
    while i < buf.len() && buf[i] != 0 {
        i += 1;
    }
    // Intentional bug: counts 1 extra when non-empty
    if buf.is_empty() { 0 } else { (i + 1) as i64 }
}

/* === 4. Deterministic bounded stream / cursor I/O === */

pub fn stream_read_u16_le(cursor: &mut Cursor<&[u8]>) -> Option<i32> {
    let pos = cursor.position() as usize;
    let slice = *cursor.get_ref();
    if pos + 2 > slice.len() {
        return None;
    }
    let lo = slice[pos] as u16;
    let hi = slice[pos + 1] as u16;
    cursor.set_position((pos + 2) as u64);
    Some((lo | (hi << 8)) as i32)
}

pub fn stream_skip_zeros(cursor: &mut Cursor<&[u8]>) -> i32 {
    let mut pos = cursor.position() as usize;
    let slice = *cursor.get_ref();
    let mut skipped: i32 = 0;
    while pos < slice.len() && slice[pos] == 0 {
        pos += 1;
        skipped += 1;
    }
    cursor.set_position(pos as u64);
    skipped
}

pub fn stream_copy_transform(cursor: &mut Cursor<&[u8]>, out: &mut [u8]) -> i32 {
    let mut pos = cursor.position() as usize;
    let slice = *cursor.get_ref();
    let mut written = 0usize;
    while pos < slice.len() && written < out.len() {
        out[written] = slice[pos] ^ 0x55;
        pos += 1;
        written += 1;
    }
    cursor.set_position(pos as u64);
    written as i32
}

pub fn stream_read_u16_buggy_endian(cursor: &mut Cursor<&[u8]>) -> Option<i32> {
    let pos = cursor.position() as usize;
    let slice = *cursor.get_ref();
    if pos + 2 > slice.len() {
        return None;
    }
    // Intentional bug: big-endian instead of little-endian!
    let hi = slice[pos] as u16;
    let lo = slice[pos + 1] as u16;
    cursor.set_position((pos + 2) as u64);
    Some((lo | (hi << 8)) as i32)
}

pub fn stream_copy_off_by_one_pos(cursor: &mut Cursor<&[u8]>, out: &mut [u8]) -> i32 {
    let mut pos = cursor.position() as usize;
    let slice = *cursor.get_ref();
    let mut written = 0usize;
    while pos < slice.len() && written < out.len() {
        out[written] = slice[pos];
        pos += 1;
        written += 1;
    }
    // Intentional bug: forgets to advance cursor position!
    let _ = pos;
    written as i32
}

/* === 5. SMT branch-pruning stress function === */

pub fn deep_branch_prunable(x: i32, y: i32) -> i32 {
    if x >= 0 {
        x.wrapping_add(y)
    } else {
        y.wrapping_sub(x)
    }
}
