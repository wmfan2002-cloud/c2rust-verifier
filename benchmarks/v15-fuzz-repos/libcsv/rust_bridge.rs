use std::panic;
use std::slice;
use libcsv_rs::{csv_write, csv_write2, CsvParser, CSV_SUCCESS};

#[repr(C)]
pub struct DiffOutcome {
    pub status: i32,
    pub ret_code: i64,
    pub out_hash: u64,
    pub out_len: u32,
    pub preview: [u8; 64],
    pub note: [u8; 128],
}

struct HashCtx {
    h: u64,
    total_len: u32,
    prev_len: usize,
    preview: [u8; 64],
}

impl HashCtx {
    fn new() -> Self {
        Self {
            h: 14695981039346656037u64,
            total_len: 0,
            prev_len: 0,
            preview: [0u8; 64],
        }
    }
    fn feed(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.h ^= b as u64;
            self.h = self.h.wrapping_mul(1099511628211u64);
            if self.prev_len < 64 {
                self.preview[self.prev_len] = b;
                self.prev_len += 1;
            }
            self.total_len = self.total_len.wrapping_add(1);
        }
    }
    fn feed_u32(&mut self, v: u32) {
        self.feed(&v.to_le_bytes());
    }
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
        let mut ctx = HashCtx::new();
        if input.len() < 3 {
            return (0i64, ctx.h, ctx.total_len, ctx.preview);
        }
        let opts = input[0] & 0x1F;
        let mode = (input[0] >> 5) & 7;
        let delim = if input[1] == 0 { b',' } else { input[1] };
        let quote = if input[2] == 0 { b'"' } else { input[2] };
        let payload = &input[3..];
        let plen = payload.len();

        if mode == 7 {
            let mut dest = [0u8; 1024];
            let cap = if (plen & 1) != 0 { (plen + 4).min(dest.len()) } else { dest.len() };
            let w1 = csv_write(&mut dest[..cap], payload);
            ctx.feed_u32(w1 as u32);
            let n1 = w1.min(cap);
            ctx.feed(&dest[..n1]);
            let w2 = csv_write2(&mut dest[..cap], payload, quote);
            ctx.feed_u32(w2 as u32);
            let n2 = w2.min(cap);
            ctx.feed(&dest[..n2]);
            return ((w1 + w2) as i64, ctx.h, ctx.total_len, ctx.preview);
        }

        let mut p = CsvParser::new(opts);
        if (mode & 1) != 0 {
            p.set_delim(delim);
        }
        if (mode & 2) != 0 {
            p.set_quote(quote);
        }

        let ctx_cell = std::cell::RefCell::new(ctx);
        let mut cb1 = |field: Option<&[u8]>| {
            let mut c = ctx_cell.borrow_mut();
            match field {
                None => {
                    c.feed(&[0u8]);
                    c.feed_u32(0);
                }
                Some(b) => {
                    c.feed(&[1u8]);
                    c.feed_u32(b.len() as u32);
                    if !b.is_empty() {
                        c.feed(b);
                    }
                }
            }
        };
        let mut cb2 = |ch: i32| {
            let mut c = ctx_cell.borrow_mut();
            c.feed(&[2u8]);
            c.feed_u32(ch as u32);
        };

        let mut parsed: usize = 0;
        if (mode & 4) != 0 && plen >= 2 {
            let mid = plen / 2;
            let p1 = p.parse(&payload[..mid], Some(&mut cb1), Some(&mut cb2));
            parsed += p1;
            if p.error() == CSV_SUCCESS {
                let p2 = p.parse(&payload[mid..], Some(&mut cb1), Some(&mut cb2));
                parsed += p2;
            }
        } else {
            parsed = p.parse(payload, Some(&mut cb1), Some(&mut cb2));
        }
        let err_after_parse = p.error();
        let fini_rc = p.fini(Some(&mut cb1), Some(&mut cb2));
        let err_after_fini = p.error();

        let mut c = ctx_cell.into_inner();
        c.feed_u32(parsed as u32);
        c.feed_u32(err_after_parse as u32);
        c.feed_u32(fini_rc as u32);
        c.feed_u32(err_after_fini as u32);

        let ret_code = if err_after_fini != 0 { -(err_after_fini as i64) } else { parsed as i64 };
        (ret_code, c.h, c.total_len, c.preview)
    });

    match res {
        Ok((rc, h, total_len, prev)) => {
            out_ref.status = 0;
            out_ref.ret_code = rc;
            out_ref.out_hash = h;
            out_ref.out_len = total_len;
            out_ref.preview = prev;
        }
        Err(err) => {
            out_ref.status = 1;
            let msg = if let Some(s) = err.downcast_ref::<&str>() {
                *s
            } else if let Some(s) = err.downcast_ref::<String>() {
                s.as_str()
            } else {
                "rust panic"
            };
            let b = msg.as_bytes();
            let n = b.len().min(127);
            out_ref.note[..n].copy_from_slice(&b[..n]);
        }
    }
}
