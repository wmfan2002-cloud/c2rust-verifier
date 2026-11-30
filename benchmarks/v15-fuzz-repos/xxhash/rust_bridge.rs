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
        let mut seed64: u64 = 0;
        let mut seed32: u32 = 0;
        let mut payload = slice;
        let mut chunk_step: usize = 17;

        if slice.len() >= 9 {
            let mut sb = [0u8; 8];
            sb.copy_from_slice(&slice[0..8]);
            seed64 = u64::from_ne_bytes(sb);
            seed32 = (seed64 & 0xffff_ffff) as u32;
            chunk_step = 1usize + (slice[8] % 97) as usize;
            payload = &slice[9..];
        }

        let mut secret = [0u8; 192];
        for i in 0..secret.len() {
            let b = if !payload.is_empty() {
                payload[i % payload.len()]
            } else {
                i as u8
            };
            secret[i] = b ^ ((i.wrapping_mul(31).wrapping_add(7)) as u8);
        }

        // 1. XXH32
        let h32 = xxhash::xxh32::XXH32(payload, seed32);
        let mut c32 = xxhash::XXH32_canonical_t { digest: [0u8; 4] };
        xxhash::xxh32::XXH32_canonicalFromHash(&mut c32, h32);
        let h32_rt = xxhash::xxh32::XXH32_hashFromCanonical(&c32);

        let mut s32 = xxhash::xxh32::XXH32_createState();
        let mut s32_copy = xxhash::xxh32::XXH32_createState();
        xxhash::xxh32::XXH32_reset(&mut s32, seed32);
        let mut off = 0usize;
        while off < payload.len() {
            let take = (payload.len() - off).min(chunk_step);
            xxhash::xxh32::XXH32_update(&mut s32, &payload[off..off + take]);
            off += take;
        }
        xxhash::xxh32::XXH32_copyState(&mut s32_copy, &s32);
        let h32_st = xxhash::xxh32::XXH32_digest(&s32_copy);
        xxhash::xxh32::XXH32_freeState(s32);
        xxhash::xxh32::XXH32_freeState(s32_copy);

        // 2. XXH64
        let h64 = xxhash::xxh64::XXH64(payload, seed64);
        let mut c64 = xxhash::XXH64_canonical_t { digest: [0u8; 8] };
        xxhash::xxh64::XXH64_canonicalFromHash(&mut c64, h64);
        let h64_rt = xxhash::xxh64::XXH64_hashFromCanonical(&c64);

        let mut s64 = xxhash::xxh64::XXH64_createState();
        let mut s64_copy = xxhash::xxh64::XXH64_createState();
        xxhash::xxh64::XXH64_reset(&mut s64, seed64);
        let mut off = 0usize;
        while off < payload.len() {
            let take = (payload.len() - off).min(chunk_step);
            xxhash::xxh64::XXH64_update(&mut s64, &payload[off..off + take]);
            off += take;
        }
        xxhash::xxh64::XXH64_copyState(&mut s64_copy, &s64);
        let h64_st = xxhash::xxh64::XXH64_digest(&s64_copy);
        xxhash::xxh64::XXH64_freeState(s64);
        xxhash::xxh64::XXH64_freeState(s64_copy);

        // 3. XXH3 64-bit
        let x3_def = xxhash::xxh3_core::XXH3_64bits(payload);
        let x3_seed = xxhash::xxh3_core::XXH3_64bits_withSeed(payload, seed64);
        let x3_sec = xxhash::xxh3_core::XXH3_64bits_withSecret(payload, &secret);
        let x3_ss = xxhash::xxh3_core::XXH3_64bits_withSecretandSeed(payload, &secret, seed64);

        let mut s3 = xxhash::xxh3_stream::XXH3_createState();
        let mut s3_copy = xxhash::xxh3_stream::XXH3_createState();
        let st_mode = if !slice.is_empty() { slice[0] & 3 } else { 0 };
        match st_mode {
            0 => { xxhash::xxh3_stream::XXH3_64bits_reset(&mut s3); }
            1 => { xxhash::xxh3_stream::XXH3_64bits_reset_withSeed(&mut s3, seed64); }
            2 => { xxhash::xxh3_stream::XXH3_64bits_reset_withSecret(&mut s3, &secret); }
            _ => { xxhash::xxh3_stream::XXH3_64bits_reset_withSecretandSeed(&mut s3, &secret, seed64); }
        }
        let mut off = 0usize;
        while off < payload.len() {
            let take = (payload.len() - off).min(chunk_step);
            xxhash::xxh3_stream::XXH3_64bits_update(&mut s3, &payload[off..off + take]);
            off += take;
        }
        xxhash::xxh3_stream::XXH3_copyState(&mut s3_copy, &s3);
        let x3_st = xxhash::xxh3_stream::XXH3_64bits_digest(&s3_copy);

        // 4. XXH3 128-bit
        let x128_def = xxhash::xxh3_core::XXH3_128bits(payload);
        let x128_seed = xxhash::xxh3_core::XXH3_128bits_withSeed(payload, seed64);
        let x128_sec = xxhash::xxh3_core::XXH3_128bits_withSecret(payload, &secret);
        let x128_ss = xxhash::xxh3_core::XXH3_128bits_withSecretandSeed(payload, &secret, seed64);
        let mut c128 = xxhash::XXH128_canonical_t { digest: [0u8; 16] };
        xxhash::xxh3_core::XXH128_canonicalFromHash(&mut c128, x128_seed);
        let x128_rt = xxhash::xxh3_core::XXH128_hashFromCanonical(&c128);
        let eq128 = xxhash::xxh3_core::XXH128_isEqual(x128_seed, x128_rt);
        let cmp128 = xxhash::xxh3_core::XXH128_cmp(&x128_def, &x128_seed);

        match st_mode {
            0 => { xxhash::xxh3_stream::XXH3_128bits_reset(&mut s3); }
            1 => { xxhash::xxh3_stream::XXH3_128bits_reset_withSeed(&mut s3, seed64); }
            2 => { xxhash::xxh3_stream::XXH3_128bits_reset_withSecret(&mut s3, &secret); }
            _ => { xxhash::xxh3_stream::XXH3_128bits_reset_withSecretandSeed(&mut s3, &secret, seed64); }
        }
        let mut off = 0usize;
        while off < payload.len() {
            let take = (payload.len() - off).min(chunk_step);
            xxhash::xxh3_stream::XXH3_128bits_update(&mut s3, &payload[off..off + take]);
            off += take;
        }
        let x128_st = xxhash::xxh3_stream::XXH3_128bits_digest(&s3);
        xxhash::xxh3_stream::XXH3_freeState(s3);
        xxhash::xxh3_stream::XXH3_freeState(s3_copy);

        let results: [u64; 18] = [
            h32 as u64, h32_rt as u64, h32_st as u64,
            h64, h64_rt, h64_st,
            x3_def, x3_seed, x3_sec, x3_ss, x3_st,
            x128_def.low64, x128_def.high64,
            x128_seed.low64, x128_seed.high64,
            x128_sec.low64 ^ x128_ss.low64 ^ x128_rt.low64,
            x128_st.low64 ^ x128_st.high64,
            (eq128 as u32 as u64) ^ ((cmp128 as u32 as u64) << 32),
        ];
        for r in &results {
            h = fnv64_feed(h, &r.to_ne_bytes());
        }
        h = fnv64_feed(h, &c32.digest);
        h = fnv64_feed(h, &c64.digest);
        h = fnv64_feed(h, &c128.digest);

        out_ref.status = 0;
        out_ref.ret_code = (h32 ^ ((h64 ^ x3_def ^ x128_st.low64) as u32)) as i64;
        out_ref.out_hash = h;
        out_ref.out_len = 64;
        for i in 0..8 {
            out_ref.preview[i * 8..i * 8 + 8].copy_from_slice(&results[i].to_ne_bytes());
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
