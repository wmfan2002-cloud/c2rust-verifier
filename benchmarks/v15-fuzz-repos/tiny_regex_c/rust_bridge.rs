use std::panic;
use std::slice;
use tiny_regex_rs::re_match;

#[repr(C)]
pub struct DiffOutcome {
    pub status: i32,
    pub ret_code: i64,
    pub out_hash: u64,
    pub out_len: u32,
    pub preview: [u8; 64],
    pub note: [u8; 128],
}

fn fnv64_u32(mut h: u64, v: u32) -> u64 {
    for b in v.to_le_bytes() {
        h ^= b as u64;
        h = h.wrapping_mul(1099511628211u64);
    }
    h
}

fn to_safe_ascii(b: u8) -> u8 {
    let m = b & 0x7F;
    if m == 0 {
        return b'a';
    }
    if m < 0x20 && m != b'\t' && m != b'\n' && m != b'\r' {
        return 0x20 + (m & 0x1F);
    }
    if m == 0x7F {
        return b'~';
    }
    m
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
        if input.len() < 2 {
            return (0i64, h, 0u32, [0u8; 64]);
        }
        let pat_len = ((input[0] % 26) as usize).min(input.len() - 1);
        let txt_len = (input.len() - 1 - pat_len).min(64);
        let mut pat_bytes: Vec<u8> = input[1..1 + pat_len].iter().map(|&b| to_safe_ascii(b)).collect();
        let txt_bytes: Vec<u8> = input[1 + pat_len..1 + pat_len + txt_len].iter().map(|&b| to_safe_ascii(b)).collect();

        for i in 1..pat_bytes.len() {
            let prev = pat_bytes[i - 1];
            let cur = pat_bytes[i];
            if matches!(prev, b'*' | b'+' | b'?') && matches!(cur, b'*' | b'+' | b'?') {
                pat_bytes[i] = b'a';
            }
        }

        let pat_str = std::str::from_utf8(&pat_bytes).unwrap_or("");
        let txt_str = std::str::from_utf8(&txt_bytes).unwrap_or("");
        let (idx, mlen) = re_match(pat_str, txt_str);
        let eff_len = if idx >= 0 { mlen } else { -1 };
        h = fnv64_u32(h, idx as u32);
        h = fnv64_u32(h, eff_len as u32);

        let mut prev = [0u8; 64];
        prev[0..4].copy_from_slice(&idx.to_le_bytes());
        prev[4..8].copy_from_slice(&eff_len.to_le_bytes());
        (idx as i64, h, 8u32, prev)
    });

    match res {
        Ok((rc, h, out_len, prev)) => {
            out_ref.status = 0;
            out_ref.ret_code = rc;
            out_ref.out_hash = h;
            out_ref.out_len = out_len;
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
