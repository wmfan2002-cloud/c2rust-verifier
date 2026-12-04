use std::fs;
use std::panic;
use std::path::Path;
use std::slice;
use qoi_rs::{qoi_decode, qoi_encode, qoi_read, qoi_write, QoiDesc, QOI_LINEAR, QOI_SRGB};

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
        if input.len() < 4 {
            return (0i64, ctx.h, ctx.total_len, ctx.preview);
        }
        let mode = input[0] & 3;
        if mode == 0 || mode == 1 {
            let w = 1u32 + (input[1] % 9) as u32;
            let h = 1u32 + (input[2] % 9) as u32;
            let ch = if (input[3] & 1) != 0 { 4u8 } else { 3u8 };
            let cs = if (input[3] & 2) != 0 { QOI_LINEAR } else { QOI_SRGB };
            let need = (w as usize) * (h as usize) * (ch as usize);
            let src = &input[4..];
            let mut pixels = vec![0u8; need];
            for i in 0..need {
                pixels[i] = if !src.is_empty() { src[i % src.len()] } else { (i.wrapping_mul(17)) as u8 };
            }
            let desc = QoiDesc { width: w, height: h, channels: ch, colorspace: cs };
            let rc: i64;
            if let Some(enc) = qoi_encode(&pixels, &desc) {
                rc = enc.len() as i64;
                if !enc.is_empty() {
                    ctx.feed(&enc);
                    if mode == 1 {
                        let path_str = format!("/tmp/c2rust_v17_qoi_r_{}.qoi", std::process::id());
                        let path = Path::new(&path_str);
                        let written = qoi_write(path, &pixels, &desc);
                        ctx.feed_u32(written as u32);
                        let req_ch: u8 = if (input[3] & 4) != 0 { if ch == 4 { 3 } else { 4 } } else { 0 };
                        let dec = qoi_read(path, req_ch);
                        let _ = fs::remove_file(path);
                        if let Some((dpix, d2)) = dec {
                            ctx.feed_u32(d2.width);
                            ctx.feed_u32(d2.height);
                            ctx.feed(&[d2.channels, d2.colorspace]);
                            ctx.feed(&dpix);
                        }
                    }
                }
            } else {
                rc = -1;
            }
            return (rc, ctx.h, ctx.total_len, ctx.preview);
        }

        if mode == 2 {
            let blen = (input.len() - 1).min(260);
            let mut buf = input[1..1 + blen].to_vec();
            if blen >= 12 && &buf[0..4] == b"qoif" {
                let mut w = u32::from_be_bytes([buf[4], buf[5], buf[6], buf[7]]);
                let mut h = u32::from_be_bytes([buf[8], buf[9], buf[10], buf[11]]);
                if w > 32 {
                    w = (w % 32) + 1;
                    buf[4..8].copy_from_slice(&w.to_be_bytes());
                }
                if h > 32 {
                    h = (h % 32) + 1;
                    buf[8..12].copy_from_slice(&h.to_be_bytes());
                }
            }
            let req_ch: u8 = if (input[0] & 4) != 0 { 4 } else if (input[0] & 8) != 0 { 3 } else { 0 };
            let rc: i64;
            if let Some((dpix, desc)) = qoi_decode(&buf, req_ch) {
                rc = dpix.len() as i64;
                ctx.feed_u32(desc.width);
                ctx.feed_u32(desc.height);
                ctx.feed(&[desc.channels, desc.colorspace]);
                ctx.feed(&dpix);
            } else {
                rc = -1;
            }
            return (rc, ctx.h, ctx.total_len, ctx.preview);
        }

        let bad = QoiDesc {
            width: (input[1] & 3) as u32,
            height: (input[2] & 3) as u32,
            channels: input[3] & 7,
            colorspace: (input[3] >> 3) & 3,
        };
        let dummy = [0u8; 64];
        let rc: i64;
        if let Some(enc) = qoi_encode(&dummy, &bad) {
            rc = enc.len() as i64;
            ctx.feed(&enc);
        } else {
            rc = -1;
        }
        (rc, ctx.h, ctx.total_len, ctx.preview)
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
