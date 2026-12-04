use std::fs;
use std::panic;
use std::path::Path;
use std::slice;
use inih_rs::{ini_parse_bytes, ini_parse_file};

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
        if input.is_empty() {
            return (0i64, ctx.h, ctx.total_len, ctx.preview);
        }
        let mode = input[0] & 3;
        let payload = &input[1..];
        let mut handler = |section: &[u8], name: &[u8], value: &[u8]| -> bool {
            ctx.feed(section);
            ctx.feed(&[0x1F]);
            ctx.feed(name);
            ctx.feed(&[0x1F]);
            ctx.feed(value);
            ctx.feed(&[0x0A]);
            !(name == b"user" && value == b"parse_error")
        };

        let rc = if mode == 0 {
            ini_parse_bytes(payload, &mut handler)
        } else if mode == 1 {
            // C ini_parse_string stops at first NUL byte via strlen()
            let nul_pos = payload.iter().position(|&b| b == 0).unwrap_or(payload.len());
            ini_parse_bytes(&payload[..nul_pos], &mut handler)
        } else if mode == 2 {
            let path_str = format!("/tmp/c2rust_v17_inih_r_{}.ini", std::process::id());
            let _ = fs::write(&path_str, payload);
            let r = ini_parse_file(Path::new(&path_str), &mut handler);
            let _ = fs::remove_file(&path_str);
            r
        } else if payload.len() <= 1 {
            ini_parse_file(Path::new("/tmp/c2rust_v17_inih_definitely_missing_file_xyz.ini"), &mut handler)
        } else {
            ini_parse_bytes(payload, &mut handler)
        };
        (rc as i64, ctx.h, ctx.total_len, ctx.preview)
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
