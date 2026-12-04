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

fn decode_coord(b: u8) -> f64 {
    ((b as i32) - 128) as f64 * 0.25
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
        if slice.len() < 4 {
            out_ref.status = 0;
            out_ref.ret_code = 0;
            out_ref.out_hash = h;
            out_ref.out_len = 0;
            return;
        }

        let mut n_pts = 1usize + (slice[0] % 72) as usize;
        if 3 + n_pts * 3 > slice.len() {
            n_pts = (slice.len() - 3) / 3;
        }
        if n_pts == 0 {
            out_ref.status = 0;
            out_ref.ret_code = 0;
            out_ref.out_hash = h;
            out_ref.out_len = 0;
            return;
        }

        let mut pts = Vec::with_capacity(n_pts);
        let mut pos = 1usize;
        for i in 0..n_pts {
            let x = decode_coord(slice[pos]);
            let y = decode_coord(slice[pos + 1]);
            let z = decode_coord(slice[pos + 2]);
            pos += 3;
            pts.push(kd3_rs::DataPoint::new(x, y, z, i));
        }

        let mut tree = kd3_rs::KdTree::new();
        if tree.build(pts).is_err() {
            out_ref.status = 0;
            out_ref.ret_code = -1;
            out_ref.out_hash = h;
            out_ref.out_len = 0;
            return;
        }

        let mut iter = kd3_rs::KdTreeIterator::new();
        let mut total_hits: i64 = 0;
        let mut trace = [0u8; 256];
        let mut tlen: u32 = 0;

        let mut q = 0i32;
        while pos + 5 <= slice.len() && q < 6 {
            let qtype = slice[pos] & 1;
            pos += 1;
            let ok = if qtype == 0 || pos + 6 > slice.len() {
                let cx = decode_coord(slice[pos]);
                let cy = decode_coord(slice[pos + 1]);
                let cz = decode_coord(slice[pos + 2]);
                let ap = (slice[pos + 3] as f64) * 0.25;
                pos += 4;
                tree.search(&mut iter, cx, cy, cz, ap).is_ok()
            } else {
                let mut x0 = decode_coord(slice[pos]);
                let mut x1 = decode_coord(slice[pos + 1]);
                let mut y0 = decode_coord(slice[pos + 2]);
                let mut y1 = decode_coord(slice[pos + 3]);
                let mut z0 = decode_coord(slice[pos + 4]);
                let mut z1 = decode_coord(slice[pos + 5]);
                pos += 6;
                if x0 > x1 { std::mem::swap(&mut x0, &mut x1); }
                if y0 > y1 { std::mem::swap(&mut y0, &mut y1); }
                if z0 > z1 { std::mem::swap(&mut z0, &mut z1); }
                tree.search_space(&mut iter, x0, x1, y0, y1, z0, z1).is_ok()
            };
            q += 1;

            if ok {
                iter.kdtree_iterator_sort();
                if q == 1 {
                    let _ = iter.kdtree_iterator_get_next();
                    iter.rewind();
                }
                let mut cnt: u32 = 0;
                while let Some(idx) = iter.kdtree_iterator_get_next() {
                    let v = idx as u32;
                    h = fnv64_feed(h, &v.to_ne_bytes());
                    if (tlen as usize) + 2 <= trace.len() {
                        trace[tlen as usize] = (v & 0xff) as u8;
                        trace[tlen as usize + 1] = ((v >> 8) & 0xff) as u8;
                        tlen += 2;
                    }
                    cnt += 1;
                    total_hits += 1;
                }
                h = fnv64_feed(h, &cnt.to_ne_bytes());
            }
        }

        iter.kdtree_iterator_delete();
        tree.delete();

        out_ref.status = 0;
        out_ref.ret_code = total_hits;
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
