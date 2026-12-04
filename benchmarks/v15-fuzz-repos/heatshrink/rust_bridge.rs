use std::panic;
use std::slice;
use heatshrink_rs::{FinishRes, HeatshrinkDecoder, HeatshrinkEncoder, PollRes};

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
        let mode = input[0] & 3;
        let win_sz2 = 4 + (input[1] % 6);
        let la_sz2 = 3 + (input[2] % (win_sz2 - 3));
        let poll_chunk = if (input[0] & 4) != 0 { 7usize } else { 64usize };
        let payload = &input[3..];
        let plen = payload.len();

        if mode == 0 || mode == 1 {
            let mut hse = match HeatshrinkEncoder::new(win_sz2, la_sz2) {
                Some(e) => e,
                None => return (-1i64, ctx.h, 0u32, ctx.preview),
            };
            let mut comp: Vec<u8> = Vec::with_capacity(1024);
            let mut sunk_total = 0usize;
            let mut tmp = [0u8; 64];
            let mut guard = 0usize;
            while sunk_total < plen && guard < 512 {
                guard += 1;
                let step = (plen - sunk_total).min(19);
                let (_, sunk) = hse.sink(&payload[sunk_total..sunk_total + step]);
                sunk_total += sunk;
                loop {
                    let (pres, got) = hse.poll(&mut tmp[..poll_chunk]);
                    if got > 0 && comp.len() + got <= 1024 {
                        comp.extend_from_slice(&tmp[..got]);
                    }
                    if pres != PollRes::More || guard >= 512 {
                        break;
                    }
                    guard += 1;
                }
            }
            let mut fguard = 0usize;
            while hse.finish() == FinishRes::More && fguard < 256 {
                fguard += 1;
                let (_, got) = hse.poll(&mut tmp[..poll_chunk]);
                if got > 0 && comp.len() + got <= 1024 {
                    comp.extend_from_slice(&tmp[..got]);
                }
            }
            ctx.feed(&comp);

            if mode == 1 {
                let ibuf = 16u16 + (input[0] & 0x38) as u16;
                if let Some(mut hsd) = HeatshrinkDecoder::new(ibuf, win_sz2, la_sz2) {
                    let mut dsunk = 0usize;
                    let mut dguard = 0usize;
                    while dsunk < comp.len() && dguard < 512 {
                        dguard += 1;
                        let (_, s) = hsd.sink(&comp[dsunk..]);
                        dsunk += s;
                        loop {
                            let (pr, got) = hsd.poll(&mut tmp[..poll_chunk]);
                            if got > 0 {
                                ctx.feed(&tmp[..got]);
                            }
                            if pr != PollRes::More || dguard >= 512 {
                                break;
                            }
                            dguard += 1;
                        }
                    }
                    let mut dfg = 0usize;
                    while hsd.finish() == FinishRes::More && dfg < 256 {
                        dfg += 1;
                        let (_, got) = hsd.poll(&mut tmp[..poll_chunk]);
                        if got > 0 {
                            ctx.feed(&tmp[..got]);
                        }
                    }
                }
            }
            return (comp.len() as i64, ctx.h, ctx.total_len, ctx.preview);
        }

        if mode == 2 {
            let ibuf = 16u16 + (input[0] & 0x38) as u16;
            let mut hsd = match HeatshrinkDecoder::new(ibuf, win_sz2, la_sz2) {
                Some(d) => d,
                None => return (-1i64, ctx.h, 0u32, ctx.preview),
            };
            let mut tmp = [0u8; 64];
            let mut dsunk = 0usize;
            let mut dec_total = 0usize;
            let mut guard = 0usize;
            while dsunk < plen && dec_total < 2048 && guard < 512 {
                guard += 1;
                let (_, s) = hsd.sink(&payload[dsunk..]);
                dsunk += s;
                loop {
                    let (pr, got) = hsd.poll(&mut tmp[..poll_chunk]);
                    if got > 0 {
                        let take = got.min(2048 - dec_total);
                        ctx.feed(&tmp[..take]);
                        dec_total += take;
                    }
                    if pr != PollRes::More || dec_total >= 2048 || guard >= 512 {
                        break;
                    }
                    guard += 1;
                }
            }
            let mut dfg = 0usize;
            while hsd.finish() == FinishRes::More && dec_total < 2048 && dfg < 256 {
                dfg += 1;
                let (_, got) = hsd.poll(&mut tmp[..poll_chunk]);
                if got > 0 {
                    let take = got.min(2048 - dec_total);
                    ctx.feed(&tmp[..take]);
                    dec_total += take;
                }
            }
            return (dec_total as i64, ctx.h, ctx.total_len, ctx.preview);
        }

        let bad_w = input[1] & 0x1F;
        let bad_l = input[2] & 0x1F;
        let mut e = HeatshrinkEncoder::new(bad_w, bad_l);
        let mut d = HeatshrinkDecoder::new(if (input[0] & 3) != 0 { 32 } else { 0 }, bad_w, bad_l);
        let code: i64 = (if e.is_some() { 1 } else { 0 }) + (if d.is_some() { 2 } else { 0 });
        if let Some(ref mut enc) = e {
            enc.reset();
        }
        if let Some(ref mut dec) = d {
            dec.reset();
        }
        ctx.feed(&[code as u8]);
        (code, ctx.h, ctx.total_len, ctx.preview)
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
