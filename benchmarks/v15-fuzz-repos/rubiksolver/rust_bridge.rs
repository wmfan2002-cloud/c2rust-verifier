use std::panic;
use std::slice;
use rubiksolver_rs::hash::Hash as RHash;
use rubiksolver_rs::heap::Heap as RHeap;
use rubiksolver_rs::{Color, Cube, Rotation};

#[repr(C)]
pub struct DiffOutcome {
    pub status: i32,
    pub ret_code: i64,
    pub out_hash: u64,
    pub out_len: u32,
    pub preview: [u8; 64],
    pub note: [u8; 128],
}

fn fnv64_feed(mut h: u64, bytes: &[u8]) -> u64 {
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(1099511628211u64);
    }
    h
}

fn r_i32_lt(a: &i32, b: &i32) -> bool {
    a < b
}

#[no_mangle]
pub extern "C" fn diff_rust_candidate(data: *const u8, size: usize, out: *mut DiffOutcome) {
    if out.is_null() {
        return;
    }
    let out_ref = unsafe { &mut *out };
    out_ref.status = 0;
    out_ref.ret_code = 0;
    out_ref.out_hash = 0;
    out_ref.out_len = 0;
    out_ref.preview = [0u8; 64];
    out_ref.note = [0u8; 128];

    let input = if data.is_null() || size == 0 {
        &[][..]
    } else {
        unsafe { slice::from_raw_parts(data, size) }
    };

    let res = panic::catch_unwind(|| {
        let mut h: u64 = 14695981039346656037u64;
        if input.len() < 4 {
            return (0i64, h, Vec::<u8>::new());
        }

        let mut c1 = Cube::populate_initial();
        let mut n_moves = (input[0] % 16) as usize;
        if n_moves + 1 > input.len() {
            n_moves = input.len() - 1;
        }
        for i in 0..n_moves {
            let m = input[1 + i];
            let face = Color::from_u8(m % 6).unwrap();
            let dir = if ((m / 6) & 1) != 0 { Rotation::Ccw } else { Rotation::Cw };
            if i + 1 == n_moves {
                c1 = c1.rotated_face(face, dir);
            } else {
                c1.rotate_face(face, dir);
            }
        }

        let ent: i32 = c1.find_entropy();
        let chash: u32 = c1.hash();
        let init = Cube::populate_initial();
        let eq_init: u8 = if c1.compare_equal(&init) { 1 } else { 0 };

        h = fnv64_feed(h, &ent.to_ne_bytes());
        h = fnv64_feed(h, &chash.to_ne_bytes());
        h = fnv64_feed(h, &[eq_init]);

        let mut pv: Vec<u8> = Vec::with_capacity(64);
        for f in 0..6 {
            for p in 0..8 {
                let col = c1.get(f, p).unwrap().as_u8();
                h = fnv64_feed(h, &[col]);
                if pv.len() < 48 {
                    pv.push(col);
                }
            }
        }

        let mut ht: RHash<i32> = RHash::new(32, Box::new(|e: &i32| (*e as u32) & 31));
        let mut hp: RHeap<i32> = RHeap::new(4, r_i32_lt);
        let eq_fn = |a: &i32, b: &i32| a == b;
        let mut pos = 1 + n_moves;
        let mut vi = 0usize;
        let mut ops_ok: i64 = 0;
        while pos + 2 <= input.len() && vi < 32 {
            let op = input[pos] & 3;
            let v = (input[pos + 1] as i8) as i32;
            pos += 2;
            let r: u8 = match op {
                0 => if ht.insert(v) { 1 } else { 0 },
                1 => if ht.element_exists(&v, &eq_fn) { 1 } else { 0 },
                2 => if ht.delete(&v, &eq_fn) { 1 } else { 0 },
                _ => if hp.insert(v) { 1 } else { 0 },
            };
            h = fnv64_feed(h, &[r]);
            ops_ok += r as i64;
            vi += 1;
        }
        while !hp.is_empty() {
            let mv: i32 = hp.find_min().copied().unwrap_or(-999);
            let dv: i32 = hp.delete_min().unwrap_or(-999);
            h = fnv64_feed(h, &mv.to_ne_bytes());
            h = fnv64_feed(h, &dv.to_ne_bytes());
            if pv.len() < 64 {
                pv.push((dv & 0xff) as u8);
            }
        }

        (((ent as i64) << 16) | (ops_ok & 0xffff), h, pv)
    });

    match res {
        Ok((rc, h, pv)) => {
            out_ref.status = 0;
            out_ref.ret_code = rc;
            out_ref.out_hash = h;
            out_ref.out_len = pv.len() as u32;
            let n = pv.len().min(64);
            out_ref.preview[..n].copy_from_slice(&pv[..n]);
        }
        Err(e) => {
            out_ref.status = 1;
            let msg = if let Some(s) = e.downcast_ref::<&str>() {
                format!("rust_panic: {}", s)
            } else if let Some(s) = e.downcast_ref::<String>() {
                format!("rust_panic: {}", s)
            } else {
                "rust_panic".to_string()
            };
            let b = msg.as_bytes();
            let n = b.len().min(127);
            out_ref.note[..n].copy_from_slice(&b[..n]);
        }
    }
}
