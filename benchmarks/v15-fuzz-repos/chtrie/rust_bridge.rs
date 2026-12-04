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
        let mut trace = [0u8; 256];
        let mut tlen: u32 = 0;

        if slice.len() < 3 {
            out_ref.status = 0;
            out_ref.ret_code = 0;
            out_ref.out_hash = h;
            out_ref.out_len = 0;
            return;
        }

        let mode = slice[0];
        if mode == 250 {
            let tr = chtrie_rs::chtrie_alloc(0, 0);
            let ok: i32 = if tr.is_ok() { 1 } else { 0 };
            if let Ok(t) = tr {
                chtrie_rs::chtrie_free(t);
            }
            out_ref.status = 0;
            out_ref.ret_code = ok as i64;
            out_ref.out_hash = fnv64_feed(h, &ok.to_ne_bytes());
            out_ref.out_len = 1;
            out_ref.preview[0] = ok as u8;
            return;
        }
        if mode == 251 {
            let tr = chtrie_rs::chtrie_alloc((i32::MAX as usize) + 5, 4);
            let ok: i32 = if tr.is_ok() { 1 } else { 0 };
            if let Ok(t) = tr {
                chtrie_rs::chtrie_free(t);
            }
            out_ref.status = 0;
            out_ref.ret_code = ok as i64;
            out_ref.out_hash = fnv64_feed(h, &ok.to_ne_bytes());
            out_ref.out_len = 1;
            out_ref.preview[0] = ok as u8;
            return;
        }
        if mode == 252 {
            let tr = chtrie_rs::chtrie_alloc((i32::MAX as usize) - 10, 2);
            let ok: i32 = if tr.is_ok() { 1 } else { 0 };
            if let Ok(t) = tr {
                chtrie_rs::chtrie_free(t);
            }
            out_ref.status = 0;
            out_ref.ret_code = ok as i64;
            out_ref.out_hash = fnv64_feed(h, &ok.to_ne_bytes());
            out_ref.out_len = 1;
            out_ref.preview[0] = ok as u8;
            return;
        }

        let maxn = 2usize + (slice[1] % 30) as usize;
        let alph = 1usize + (slice[2] % 16) as usize;
        let mut tr = match chtrie_rs::chtrie_alloc(maxn, alph) {
            Ok(t) => t,
            Err(_) => {
                out_ref.status = 0;
                out_ref.ret_code = -99;
                out_ref.out_hash = h;
                out_ref.out_len = 0;
                return;
            }
        };

        let mut sum: i64 = 0;
        let mut pos = 3usize;
        let mut ops = 0i32;
        while pos + 2 < slice.len() && ops < 64 {
            let op = slice[pos] % 3;
            let from = (slice[pos + 1] % (maxn as u8)) as i32;
            let sym = (slice[pos + 2] % (alph as u8)) as i32;
            pos += 3;
            ops += 1;

            let r: i32 = if op == 0 {
                chtrie_rs::chtrie_walk(&mut tr, from, sym, true).unwrap_or(-1)
            } else if op == 1 {
                chtrie_rs::chtrie_walk(&mut tr, from, sym, false).unwrap_or(-1)
            } else {
                let _ = tr.chtrie_del(from, sym);
                chtrie_rs::chtrie_walk(&mut tr, from, sym, false).unwrap_or(-1)
            };
            sum += r as i64;
            let rb = r.to_ne_bytes();
            h = fnv64_feed(h, &rb);
            if (tlen as usize) + 4 <= trace.len() {
                trace[tlen as usize..tlen as usize + 4].copy_from_slice(&rb);
                tlen += 4;
            }
        }

        let probe_n = maxn.min(8) as i32;
        let probe_m = alph.min(6) as i32;
        for f in 0..probe_n {
            for s in 0..probe_m {
                let r = chtrie_rs::chtrie_walk(&mut tr, f, s, false).unwrap_or(-1);
                sum += r as i64;
                h = fnv64_feed(h, &r.to_ne_bytes());
            }
        }

        chtrie_rs::chtrie_free(tr);

        out_ref.status = 0;
        out_ref.ret_code = sum;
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
