use std::panic;
use std::slice;
use csyncmers_rs::compute_closed_syncmers;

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
        if input.len() < 4 {
            return (0i64, h, Vec::<u8>::new());
        }
        let s_val = 2usize + (input[0] % 10) as usize;
        let k_val = s_val + 1 + (input[1] % 12) as usize;
        let slen = (input.len() - 2).min(200);
        let alphabet: [char; 10] = ['A', 'C', 'G', 'T', 'a', 'c', 'g', 't', 'N', 'A'];
        let mut seq = String::with_capacity(slen);
        for i in 0..slen {
            seq.push(alphabet[(input[2 + i] % 10) as usize]);
        }

        let results = match compute_closed_syncmers(&seq, k_val, s_val) {
            Ok(v) => v,
            Err(_) => Vec::new(),
        };

        let nr = results.len() as u32;
        h = fnv64_feed(h, &nr.to_ne_bytes());
        let mut pv: Vec<u8> = Vec::new();
        for r in &results {
            let lo = r.minimizer_hash as u64;
            let hi = (r.minimizer_hash >> 64) as u64;
            let kp = r.kmer_position as u32;
            let sp = r.smer_position as u32;
            h = fnv64_feed(h, &lo.to_ne_bytes());
            h = fnv64_feed(h, &hi.to_ne_bytes());
            h = fnv64_feed(h, &kp.to_ne_bytes());
            h = fnv64_feed(h, &sp.to_ne_bytes());
            if pv.len() + 4 <= 64 {
                pv.push((kp & 0xff) as u8);
                pv.push((sp & 0xff) as u8);
                pv.push((lo & 0xff) as u8);
                pv.push(((lo >> 8) & 0xff) as u8);
            }
        }
        (results.len() as i64, h, pv)
    });

    match res {
        Ok((rc, h, pv)) => {
            out_ref.status = 0;
            out_ref.ret_code = rc;
            out_ref.out_hash = h;
            out_ref.out_len = pv.len() as u32;
            let n = pv.len().min(64);
            out_ref.preview[..n].copy_from_slice(&pv[..n]);
        }
        Err(e) => {
            out_ref.status = 1;
            let msg = if let Some(s) = e.downcast_ref::<&str>() {
                format!("rust_panic: {}", s)
            } else if let Some(s) = e.downcast_ref::<String>() {
                format!("rust_panic: {}", s)
            } else {
                "rust_panic".to_string()
            };
            let b = msg.as_bytes();
            let n = b.len().min(127);
            out_ref.note[..n].copy_from_slice(&b[..n]);
        }
    }
}
