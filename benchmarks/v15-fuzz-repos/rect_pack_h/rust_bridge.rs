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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct CanonRect {
    packed: i32,
    page: i32,
    x: i32,
    y: i32,
    w: i32,
    h: i32,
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
            let mut empty: [rect_pack_h_rs::RectR; 0] = [];
            let ok = rect_pack_h_rs::rect_pack(16, 16, false, &mut empty);
            let r: i32 = if ok { 1 } else { 0 };
            out_ref.status = 0;
            out_ref.ret_code = r as i64;
            out_ref.out_hash = fnv64_feed(h, &r.to_ne_bytes());
            out_ref.out_len = 1;
            out_ref.preview[0] = r as u8;
            return;
        }

        let max_w = 1 + (slice[0] % 64) as i32;
        let max_h = 1 + (slice[1] % 64) as i32;
        let paging = (slice[2] & 1) != 0;

        let count = ((slice.len() - 3) / 2).min(40);
        let mut rects = Vec::with_capacity(count);
        for i in 0..count {
            let w = 1 + (slice[3 + 2 * i] % 48) as i32;
            let hh = 1 + (slice[3 + 2 * i + 1] % 48) as i32;
            rects.push(rect_pack_h_rs::RectR::new(i as i32, w, hh));
        }

        let all_ok = rect_pack_h_rs::rect_pack(max_w, max_h, paging, &mut rects);

        let mut canon = Vec::with_capacity(count);
        let mut packed_cnt: i32 = 0;
        for r in &rects {
            let p = if r.info.packed { 1 } else { 0 };
            if r.info.packed {
                packed_cnt += 1;
            }
            canon.push(CanonRect {
                packed: p,
                page: if r.info.packed { r.info.page } else { -1 },
                x: if r.info.packed { r.info.x } else { 0 },
                y: if r.info.packed { r.info.y } else { 0 },
                w: r.width,
                h: r.height,
            });
        }
        canon.sort();

        h = fnv64_feed(h, &(if all_ok { 1i32 } else { 0i32 }).to_ne_bytes());
        h = fnv64_feed(h, &packed_cnt.to_ne_bytes());
        for c in &canon {
            h = fnv64_feed(h, &c.packed.to_ne_bytes());
            h = fnv64_feed(h, &c.page.to_ne_bytes());
            h = fnv64_feed(h, &c.x.to_ne_bytes());
            h = fnv64_feed(h, &c.y.to_ne_bytes());
            h = fnv64_feed(h, &c.w.to_ne_bytes());
            h = fnv64_feed(h, &c.h.to_ne_bytes());
        }

        out_ref.status = 0;
        out_ref.ret_code = ((if all_ok { 1i64 } else { 0i64 }) << 16) | (packed_cnt as i64);
        out_ref.out_hash = h;
        out_ref.out_len = (count * 4) as u32;
        for (i, c) in canon.iter().enumerate() {
            if i * 4 + 3 >= 64 {
                break;
            }
            out_ref.preview[i * 4 + 0] = c.packed as u8;
            out_ref.preview[i * 4 + 1] = (c.page & 0xff) as u8;
            out_ref.preview[i * 4 + 2] = (c.x & 0xff) as u8;
            out_ref.preview[i * 4 + 3] = (c.y & 0xff) as u8;
        }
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
