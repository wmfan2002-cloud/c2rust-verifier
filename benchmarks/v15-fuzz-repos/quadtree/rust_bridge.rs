use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};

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

fn write_note(out: &mut DiffOutcome, msg: &str) {
    let bytes = msg.as_bytes();
    let n = bytes.len().min(127);
    out.note[..n].copy_from_slice(&bytes[..n]);
    out.note[n] = 0;
}

fn decode_xy(b: u8) -> f64 {
    let v = (b % 80) as i32;
    if v >= 64 {
        if v < 72 { -4.0 } else { 68.0 }
    } else {
        v as f64
    }
}

#[no_mangle]
pub unsafe extern "C" fn diff_rust_candidate(data: *const u8, size: usize, out: *mut DiffOutcome) {
    if out.is_null() {
        return;
    }
    let out_ref = &mut *out;
    let slice = if data.is_null() || size == 0 {
        &[][..]
    } else {
        std::slice::from_raw_parts(data, size)
    };

    let res = catch_unwind(AssertUnwindSafe(|| {
        let mut h: u64 = 14695981039346656037u64;
        if slice.len() < 3 {
            out_ref.status = 0;
            out_ref.ret_code = 0;
            out_ref.out_hash = h;
            out_ref.out_len = 0;
            return;
        }

        let mut b = quadtree_rs::quadtree_bounds_new();
        quadtree_rs::quadtree_bounds_extend(&mut b, 0.0, 0.0);
        quadtree_rs::quadtree_bounds_extend(&mut b, (1 + (slice[0] % 64)) as f64, (1 + (slice[1] % 64)) as f64);
        let bw = b.width as i32;
        let bh = b.height as i32;
        h = fnv64_feed(h, &bw.to_ne_bytes());
        h = fnv64_feed(h, &bh.to_ne_bytes());
        quadtree_rs::quadtree_bounds_free(b);

        let mut tree = quadtree_rs::quadtree_new(0.0, 0.0, 64.0, 64.0);
        let mut trace = [0u8; 256];
        let mut tlen: u32 = 0;
        let mut acc: i64 = 0;

        let mut pos = 2usize;
        let mut ops = 0i32;
        while pos + 2 < slice.len() && ops < 48 {
            let op = slice[pos] % 3;
            let x = decode_xy(slice[pos + 1]);
            let y = decode_xy(slice[pos + 2]);
            pos += 3;
            ops += 1;

            let r: i32 = if op != 2 {
                quadtree_rs::quadtree_insert(&mut tree, x, y, None)
            } else {
                match quadtree_rs::quadtree_search(&tree, x, y) {
                    Some(pt) => 1000 + (pt.x as i32) * 100 + (pt.y as i32),
                    None => -1,
                }
            };
            acc += r as i64;
            let rb = r.to_ne_bytes();
            h = fnv64_feed(h, &rb);
            if (tlen as usize) + 4 <= trace.len() {
                trace[tlen as usize..tlen as usize + 4].copy_from_slice(&rb);
                tlen += 4;
            }
        }

        let desc_cnt = Cell::new(0i32);
        let asc_cnt = Cell::new(0i32);
        let leaf_cnt = Cell::new(0i32);
        let ptr_cnt = Cell::new(0i32);
        let empty_cnt = Cell::new(0i32);

        quadtree_rs::quadtree_walk(
            &tree,
            |n| {
                desc_cnt.set(desc_cnt.get() + 1);
                if quadtree_rs::quadtree_node_isleaf(n) {
                    leaf_cnt.set(leaf_cnt.get() + 1);
                }
                if quadtree_rs::quadtree_node_ispointer(n) {
                    ptr_cnt.set(ptr_cnt.get() + 1);
                }
                if quadtree_rs::quadtree_node_isempty(n) {
                    empty_cnt.set(empty_cnt.get() + 1);
                }
            },
            |_n| {
                asc_cnt.set(asc_cnt.get() + 1);
            },
        );

        let summary = [
            tree.length as i32,
            desc_cnt.get(),
            asc_cnt.get(),
            leaf_cnt.get(),
            ptr_cnt.get(),
            empty_cnt.get(),
        ];
        for s in &summary {
            h = fnv64_feed(h, &s.to_ne_bytes());
        }
        acc += (tree.length as i64) * 10000 + (leaf_cnt.get() as i64);

        quadtree_rs::quadtree_free(tree);

        out_ref.status = 0;
        out_ref.ret_code = acc;
        out_ref.out_hash = h;
        out_ref.out_len = tlen;
        let plen = (tlen as usize).min(64);
        out_ref.preview[..plen].copy_from_slice(&trace[..plen]);
    }));

    if let Err(payload) = res {
        out_ref.status = 1;
        let msg = if let Some(s) = payload.downcast_ref::<&str>() {
            *s
        } else if let Some(s) = payload.downcast_ref::<String>() {
            s.as_str()
        } else {
            "rust panic"
        };
        write_note(out_ref, msg);
    }
}
