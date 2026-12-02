use std::panic;
use std::slice;
use picohttpparser_rs::{
    parse_headers, parse_request, parse_response, ChunkedDecoder, Header, ParseStatus,
};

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
    fn feed_headers(&mut self, hdrs: &[Header<'_>]) {
        self.feed_u32(hdrs.len() as u32);
        for h in hdrs {
            match h.name {
                Some(nm) => {
                    self.feed(&[1u8]);
                    self.feed_u32(nm.len() as u32);
                    if !nm.is_empty() {
                        self.feed(nm);
                    }
                }
                None => {
                    self.feed(&[0u8]);
                }
            }
            self.feed_u32(h.value.len() as u32);
            if !h.value.is_empty() {
                self.feed(h.value);
            }
        }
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
        if input.len() < 2 {
            return (0i64, ctx.h, ctx.total_len, ctx.preview);
        }
        let flags = input[0];
        let mode = flags & 3;
        let aux = input[1] as usize;
        let payload = &input[2..];
        let plen = payload.len();
        let last_len = if (flags & 4) != 0 && plen > 1 { aux % plen } else { 0 };
        let ret_code: i64;

        if mode == 0 {
            match parse_request(payload, 16, last_len) {
                ParseStatus::Complete(req) => {
                    ret_code = req.bytes_consumed as i64;
                    if req.bytes_consumed > 0 {
                        ctx.feed_u32(req.minor_version as u32);
                        ctx.feed_u32(req.method.len() as u32);
                        if !req.method.is_empty() {
                            ctx.feed(req.method);
                        }
                        ctx.feed_u32(req.path.len() as u32);
                        if !req.path.is_empty() {
                            ctx.feed(req.path);
                        }
                        ctx.feed_headers(&req.headers);
                    }
                }
                ParseStatus::Partial => ret_code = -2,
                ParseStatus::Error => ret_code = -1,
            }
        } else if mode == 1 {
            match parse_response(payload, 16, last_len) {
                ParseStatus::Complete(resp) => {
                    ret_code = resp.bytes_consumed as i64;
                    if resp.bytes_consumed > 0 {
                        ctx.feed_u32(resp.minor_version as u32);
                        ctx.feed_u32(resp.status as u32);
                        ctx.feed_u32(resp.msg.len() as u32);
                        if !resp.msg.is_empty() {
                            ctx.feed(resp.msg);
                        }
                        ctx.feed_headers(&resp.headers);
                    }
                }
                ParseStatus::Partial => ret_code = -2,
                ParseStatus::Error => ret_code = -1,
            }
        } else if mode == 2 {
            match parse_headers(payload, 16, last_len) {
                ParseStatus::Complete((hdrs, consumed)) => {
                    ret_code = consumed as i64;
                    if consumed > 0 {
                        ctx.feed_headers(&hdrs);
                    }
                }
                ParseStatus::Partial => ret_code = -2,
                ParseStatus::Error => ret_code = -1,
            }
        } else {
            let mut dec = ChunkedDecoder::new(((flags >> 3) & 1) != 0);
            let mut buf = payload.to_vec();
            if (flags & 4) != 0 && plen >= 4 {
                let split = 1 + (aux % (plen - 1));
                let mut sz1 = split;
                let r1 = match dec.decode_chunked(&mut buf, &mut sz1) {
                    Ok(v) => v,
                    Err(e) => e,
                };
                ctx.feed_u32((r1 as i32) as u32);
                ctx.feed_u32(if dec.is_in_data() { 1 } else { 0 });
                if r1 == -2 {
                    ctx.feed_u32(sz1 as u32);
                    if sz1 > 0 {
                        ctx.feed(&buf[..sz1]);
                    }
                    let mut sz2 = plen - split;
                    let mut buf2 = payload[split..].to_vec();
                    let r2 = match dec.decode_chunked(&mut buf2, &mut sz2) {
                        Ok(v) => v,
                        Err(e) => e,
                    };
                    ret_code = r2 as i64;
                    ctx.feed_u32(if dec.is_in_data() { 1 } else { 0 });
                    if r2 >= 0 || r2 == -2 {
                        ctx.feed_u32(sz2 as u32);
                        if sz2 > 0 {
                            ctx.feed(&buf2[..sz2]);
                        }
                    }
                } else {
                    ret_code = r1 as i64;
                    if r1 >= 0 {
                        ctx.feed_u32(sz1 as u32);
                        if sz1 > 0 {
                            ctx.feed(&buf[..sz1]);
                        }
                    }
                }
            } else {
                let mut sz = plen;
                let rc = match dec.decode_chunked(&mut buf, &mut sz) {
                    Ok(v) => v,
                    Err(e) => e,
                };
                ret_code = rc as i64;
                ctx.feed_u32(if dec.is_in_data() { 1 } else { 0 });
                if rc >= 0 || rc == -2 {
                    ctx.feed_u32(sz as u32);
                    if sz > 0 {
                        ctx.feed(&buf[..sz]);
                    }
                }
            }
        }

        (ret_code, ctx.h, ctx.total_len, ctx.preview)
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
