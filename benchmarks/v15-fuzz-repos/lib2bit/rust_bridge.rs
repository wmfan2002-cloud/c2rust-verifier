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

fn put_u32_le(buf: &mut Vec<u8>, v: u32) {
    buf.extend_from_slice(&v.to_le_bytes());
}

fn build_2bit_bytes(data: &[u8]) -> Vec<u8> {
    if data.len() < 4 {
        return Vec::new();
    }
    let mode = data[0];
    let magic: u32 = if mode == 250 { 0xDEADBEEF } else { 0x1A412743 };
    let version: u32 = if mode == 251 { 1 } else { 0 };
    let n_chroms: u32 = 1 + (data[1] % 2) as u32;

    let mut out = Vec::with_capacity(512);
    put_u32_le(&mut out, magic);
    put_u32_le(&mut out, version);
    put_u32_le(&mut out, n_chroms);
    put_u32_le(&mut out, 0);

    let names = [b"chr1", b"chr2"];
    let mut offset_pos = [0usize; 2];
    for c in 0..n_chroms as usize {
        out.push(4);
        out.extend_from_slice(names[c]);
        offset_pos[c] = out.len();
        put_u32_le(&mut out, 0);
    }

    let mut pos = 4usize;
    for c in 0..n_chroms as usize {
        let coff = out.len() as u32;
        out[offset_pos[c]..offset_pos[c] + 4].copy_from_slice(&coff.to_le_bytes());

        let b_len = if pos < data.len() { let v = data[pos]; pos += 1; v } else { 24 };
        let dna_size: u32 = 4 + (b_len % 96) as u32;
        let n_blocks: u32 = if pos < data.len() { let v = data[pos]; pos += 1; (v % 3) as u32 } else { 0 };
        let m_blocks: u32 = if pos < data.len() { let v = data[pos]; pos += 1; (v % 3) as u32 } else { 0 };

        put_u32_le(&mut out, dna_size);
        put_u32_le(&mut out, n_blocks);
        let mut nb_starts = [0u32; 3];
        let mut nb_sizes = [0u32; 3];
        let mut cur = 0u32;
        for i in 0..n_blocks as usize {
            let s = if pos < data.len() { let v = data[pos]; pos += 1; v } else { (i * 5) as u8 };
            let l = if pos < data.len() { let v = data[pos]; pos += 1; v } else { 2 };
            let mut start = cur + (s % 8) as u32;
            if start >= dna_size { start = dna_size - 1; }
            let mut len = 1 + (l % 6) as u32;
            if start + len > dna_size { len = dna_size - start; }
            nb_starts[i] = start;
            nb_sizes[i] = len;
            cur = start + len;
        }
        for i in 0..n_blocks as usize { put_u32_le(&mut out, nb_starts[i]); }
        for i in 0..n_blocks as usize { put_u32_le(&mut out, nb_sizes[i]); }

        put_u32_le(&mut out, m_blocks);
        let mut mb_starts = [0u32; 3];
        let mut mb_sizes = [0u32; 3];
        cur = 0;
        for i in 0..m_blocks as usize {
            let s = if pos < data.len() { let v = data[pos]; pos += 1; v } else { (i * 7) as u8 };
            let l = if pos < data.len() { let v = data[pos]; pos += 1; v } else { 3 };
            let mut start = cur + (s % 10) as u32;
            if start >= dna_size { start = dna_size - 1; }
            let mut len = 1 + (l % 8) as u32;
            if start + len > dna_size { len = dna_size - start; }
            mb_starts[i] = start;
            mb_sizes[i] = len;
            cur = start + len;
        }
        for i in 0..m_blocks as usize { put_u32_le(&mut out, mb_starts[i]); }
        for i in 0..m_blocks as usize { put_u32_le(&mut out, mb_sizes[i]); }

        put_u32_le(&mut out, 0);
        let nbytes = (dna_size + 3) / 4;
        for i in 0..nbytes {
            let b = if pos < data.len() { let v = data[pos]; pos += 1; v } else { (i.wrapping_mul(37).wrapping_add(c as u32)) as u8 };
            out.push(b);
        }
    }
    out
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
        if slice.len() < 6 {
            out_ref.status = 0;
            out_ref.ret_code = 0;
            out_ref.out_hash = h;
            out_ref.out_len = 0;
            return;
        }

        let buf = build_2bit_bytes(slice);
        let path = format!("/tmp/c2rust_v15_rs_{}.2bit", std::process::id());
        if std::fs::write(&path, &buf).is_err() {
            out_ref.status = 1;
            write_note(out_ref, "temp file write failed");
            return;
        }

        let store_masked = (slice[2] & 1) != 0;
        let mut tb = match lib2bit_rs::open::twobit_open(&path, store_masked) {
            Ok(t) => t,
            Err(_) => {
                let _ = std::fs::remove_file(&path);
                let open_ok: i32 = 0;
                h = fnv64_feed(h, &open_ok.to_ne_bytes());
                out_ref.status = 0;
                out_ref.ret_code = -1;
                out_ref.out_hash = h;
                out_ref.out_len = 0;
                return;
            }
        };

        let open_ok: i32 = 1;
        h = fnv64_feed(h, &open_ok.to_ne_bytes());

        let len1 = tb.chrom_len("chr1").unwrap_or(0);
        let len_miss = tb.chrom_len("chrX").unwrap_or(0);
        h = fnv64_feed(h, &len1.to_ne_bytes());
        h = fnv64_feed(h, &len_miss.to_ne_bytes());

        let seq_full = tb.twobit_sequence("chr1", 0, 0).ok();
        let mut full_len: u32 = 0;
        if let Some(ref s) = seq_full {
            full_len = s.len() as u32;
            h = fnv64_feed(h, s.as_bytes());
        }

        let qstart = if len1 > 1 { (slice[3] as u32) % len1 } else { 0 };
        let qend = (qstart + 1 + (slice[2] % 20) as u32).min(len1);
        if let Ok(sub) = tb.twobit_sequence("chr1", qstart, qend) {
            h = fnv64_feed(h, sub.as_bytes());
        }

        if let Ok(cnts_f) = tb.twobit_bases("chr1", qstart, qend, false) {
            let cnts: [u32; 4] = [
                cnts_f[0] as u32,
                cnts_f[1] as u32,
                cnts_f[2] as u32,
                cnts_f[3] as u32,
            ];
            for c in &cnts {
                h = fnv64_feed(h, &c.to_ne_bytes());
            }
        }
        if let Ok(fracs) = tb.twobit_bases("chr1", 0, 0, true) {
            let qf: [i32; 4] = [
                (fracs[0] * 100000.0).round() as i32,
                (fracs[1] * 100000.0).round() as i32,
                (fracs[2] * 100000.0).round() as i32,
                (fracs[3] * 100000.0).round() as i32,
            ];
            for v in &qf {
                h = fnv64_feed(h, &v.to_ne_bytes());
            }
        }

        drop(tb);
        let _ = std::fs::remove_file(&path);

        out_ref.status = 0;
        out_ref.ret_code = (len1 as i64) * 1000 + (full_len as i64);
        out_ref.out_hash = h;
        out_ref.out_len = full_len;
        if let Some(ref s) = seq_full {
            let bytes = s.as_bytes();
            let pv = bytes.len().min(64);
            out_ref.preview[..pv].copy_from_slice(&bytes[..pv]);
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
