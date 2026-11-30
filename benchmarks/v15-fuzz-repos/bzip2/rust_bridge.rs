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
        if slice.len() < 3 {
            let ver = bzip2::bzlib::BZ2_bzlibVersion();
            h = fnv64_feed(h, ver.as_bytes());
            let mut dst = [0u8; 16];
            let mut dlen: u32 = dst.len() as u32;
            let rc1 = bzip2::bzlib::BZ2_bzBuffToBuffCompress(&mut dst, &mut dlen, b"a", 0, 0, 0);
            let rc2 = bzip2::bzlib::BZ2_bzBuffToBuffDecompress(&mut dst, &mut dlen, b"bad", 2, 0);
            h = fnv64_feed(h, &rc1.to_ne_bytes());
            h = fnv64_feed(h, &rc2.to_ne_bytes());
            out_ref.status = 0;
            out_ref.ret_code = (rc1 * 100 + rc2) as i64;
            out_ref.out_hash = h;
            out_ref.out_len = 0;
            return;
        }

        let mode = slice[0] % 3;
        let block_sz = 1 + (slice[1] % 2) as i32;
        let expand_large = (slice[1] & 4) != 0 && mode == 0;
        let work_factor = if slice[2] % 5 == 0 { 1 } else { (slice[2] % 60) as i32 };
        let plen_raw = (slice.len() - 3).min(3500);
        let raw_payload = &slice[3..3 + plen_raw];

        let mut large_buf = Vec::new();
        let payload: &[u8] = if expand_large && !raw_payload.is_empty() {
            let target = (11500usize + (slice[2] as usize) * 9).min(14000);
            large_buf.resize(target, 0u8);
            let mut mix: u32 = (slice[1] as u32).wrapping_mul(2654435761u32).wrapping_add(slice[2] as u32);
            let add_jitter = (slice[1] & 8) != 0;
            for i in 0..target {
                let mut b = raw_payload[i % raw_payload.len()];
                if add_jitter {
                    mix = mix.wrapping_mul(1664525u32).wrapping_add(1013904223u32);
                    b ^= ((mix >> 24) & 0x3f) as u8;
                }
                large_buf[i] = b;
            }
            &large_buf[..]
        } else {
            raw_payload
        };
        let plen = payload.len();

        let mut comp_buf = vec![0u8; 24576];
        let mut decomp_buf = vec![0u8; 24576];

        if mode == 0 {
            let mut clen: u32 = comp_buf.len() as u32;
            let rc_c = bzip2::bzlib::BZ2_bzBuffToBuffCompress(
                &mut comp_buf,
                &mut clen,
                payload,
                block_sz,
                0,
                work_factor,
            );
            h = fnv64_feed(h, &rc_c.to_ne_bytes());
            h = fnv64_feed(h, &clen.to_ne_bytes());
            if rc_c == bzip2::BZ_OK {
                h = fnv64_feed(h, &comp_buf[..clen as usize]);

                let mut dlen0: u32 = decomp_buf.len() as u32;
                let rc_d0 = bzip2::bzlib::BZ2_bzBuffToBuffDecompress(
                    &mut decomp_buf,
                    &mut dlen0,
                    &comp_buf[..clen as usize],
                    0,
                    0,
                );
                h = fnv64_feed(h, &rc_d0.to_ne_bytes());
                h = fnv64_feed(h, &dlen0.to_ne_bytes());
                if rc_d0 == bzip2::BZ_OK {
                    h = fnv64_feed(h, &decomp_buf[..dlen0 as usize]);
                }

                let mut dlen1: u32 = decomp_buf.len() as u32;
                let rc_d1 = bzip2::bzlib::BZ2_bzBuffToBuffDecompress(
                    &mut decomp_buf,
                    &mut dlen1,
                    &comp_buf[..clen as usize],
                    1,
                    0,
                );
                h = fnv64_feed(h, &rc_d1.to_ne_bytes());
                h = fnv64_feed(h, &dlen1.to_ne_bytes());
                if rc_d1 == bzip2::BZ_OK {
                    h = fnv64_feed(h, &decomp_buf[..dlen1 as usize]);
                }

                if plen > 0 {
                    let mut tiny: u32 = 1;
                    let mut tbuf = [0u8; 4];
                    let rc_full = bzip2::bzlib::BZ2_bzBuffToBuffDecompress(
                        &mut tbuf[..1],
                        &mut tiny,
                        &comp_buf[..clen as usize],
                        0,
                        0,
                    );
                    h = fnv64_feed(h, &rc_full.to_ne_bytes());
                }

                out_ref.status = 0;
                out_ref.ret_code = ((rc_c as i64) << 24) | ((rc_d0 as i64) << 12) | (clen as i64);
                out_ref.out_hash = h;
                out_ref.out_len = clen;
                let pv = (clen as usize).min(64);
                out_ref.preview[..pv].copy_from_slice(&comp_buf[..pv]);
                return;
            }
            out_ref.status = 0;
            out_ref.ret_code = rc_c as i64;
            out_ref.out_hash = h;
            out_ref.out_len = 0;
            return;
        } else if mode == 1 {
            let mut dlen0: u32 = decomp_buf.len() as u32;
            let rc_d0 = bzip2::bzlib::BZ2_bzBuffToBuffDecompress(
                &mut decomp_buf,
                &mut dlen0,
                payload,
                0,
                0,
            );
            h = fnv64_feed(h, &rc_d0.to_ne_bytes());
            if rc_d0 == bzip2::BZ_OK {
                h = fnv64_feed(h, &dlen0.to_ne_bytes());
                h = fnv64_feed(h, &decomp_buf[..dlen0 as usize]);
            }
            let mut dlen1: u32 = decomp_buf.len() as u32;
            let rc_d1 = bzip2::bzlib::BZ2_bzBuffToBuffDecompress(
                &mut decomp_buf,
                &mut dlen1,
                payload,
                1,
                0,
            );
            h = fnv64_feed(h, &rc_d1.to_ne_bytes());
            if rc_d1 == bzip2::BZ_OK {
                h = fnv64_feed(h, &dlen1.to_ne_bytes());
                h = fnv64_feed(h, &decomp_buf[..dlen1 as usize]);
            }
            out_ref.status = 0;
            out_ref.ret_code = (rc_d0 as i64) * 1000 + (rc_d1 as i64);
            out_ref.out_hash = h;
            out_ref.out_len = if rc_d0 == bzip2::BZ_OK { dlen0 } else { 0 };
            if rc_d0 == bzip2::BZ_OK {
                let pv = (dlen0 as usize).min(64);
                out_ref.preview[..pv].copy_from_slice(&decomp_buf[..pv]);
            }
            return;
        } else {
            let mut cs = bzip2::bzlib_private::BzStream::new();
            let rci = bzip2::bzlib::BZ2_bzCompressInit(&mut cs, block_sz, 0, work_factor);
            h = fnv64_feed(h, &rci.to_ne_bytes());
            let mut clen: usize = 0;
            if rci == bzip2::BZ_OK {
                let half = plen / 2;
                let mut in_off = 0usize;
                while in_off < half && clen < comp_buf.len() {
                    let step = (half - in_off).min(37);
                    let out_step = (comp_buf.len() - clen).min(32);
                    let (r, consumed, produced) = bzip2::bzlib::BZ2_bzCompress(
                        &mut cs,
                        bzip2::BZ_RUN,
                        &payload[in_off..in_off + step],
                        &mut comp_buf[clen..clen + out_step],
                    );
                    in_off += consumed;
                    clen += produced;
                    h = fnv64_feed(h, &r.to_ne_bytes());
                    if r != bzip2::BZ_RUN_OK {
                        break;
                    }
                }
                for _ in 0..256 {
                    if clen >= comp_buf.len() { break; }
                    let out_step = (comp_buf.len() - clen).min(24);
                    let (r, _consumed, produced) = bzip2::bzlib::BZ2_bzCompress(
                        &mut cs,
                        bzip2::BZ_FLUSH,
                        &[],
                        &mut comp_buf[clen..clen + out_step],
                    );
                    clen += produced;
                    if r == bzip2::BZ_RUN_OK || r != bzip2::BZ_FLUSH_OK {
                        break;
                    }
                }
                in_off = half;
                for _ in 0..512 {
                    if clen >= comp_buf.len() { break; }
                    let out_step = (comp_buf.len() - clen).min(29);
                    let (r, consumed, produced) = bzip2::bzlib::BZ2_bzCompress(
                        &mut cs,
                        bzip2::BZ_FINISH,
                        &payload[in_off..plen],
                        &mut comp_buf[clen..clen + out_step],
                    );
                    in_off += consumed;
                    clen += produced;
                    if r == bzip2::BZ_STREAM_END || r != bzip2::BZ_FINISH_OK {
                        break;
                    }
                }
                let rce = bzip2::bzlib::BZ2_bzCompressEnd(&mut cs);
                h = fnv64_feed(h, &rce.to_ne_bytes());
            }

            let mut ds = bzip2::bzlib_private::BzStream::new();
            let small_flag = (slice[1] & 1) as i32;
            let rdi = bzip2::bzlib::BZ2_bzDecompressInit(&mut ds, 0, small_flag);
            let mut dlen: usize = 0;
            let mut last_rd = rdi;
            if rdi == bzip2::BZ_OK {
                let mut in_off = 0usize;
                for _ in 0..1024 {
                    if dlen >= decomp_buf.len() { break; }
                    let in_step = (clen - in_off).min(19);
                    let out_step = (decomp_buf.len() - dlen).min(23);
                    let (r, consumed, produced) = bzip2::bzlib::BZ2_bzDecompress(
                        &mut ds,
                        &comp_buf[in_off..in_off + in_step],
                        &mut decomp_buf[dlen..dlen + out_step],
                    );
                    last_rd = r;
                    in_off += consumed;
                    dlen += produced;
                    if last_rd != bzip2::BZ_OK {
                        break;
                    }
                }
                let rde = bzip2::bzlib::BZ2_bzDecompressEnd(&mut ds);
                h = fnv64_feed(h, &rde.to_ne_bytes());
            }
            let dlen32 = dlen as u32;
            h = fnv64_feed(h, &last_rd.to_ne_bytes());
            h = fnv64_feed(h, &dlen32.to_ne_bytes());
            if dlen > 0 {
                h = fnv64_feed(h, &decomp_buf[..dlen]);
            }

            out_ref.status = 0;
            out_ref.ret_code = ((last_rd as i64) << 20) | (dlen as i64);
            out_ref.out_hash = h;
            out_ref.out_len = dlen32;
            let pv = dlen.min(64);
            if pv > 0 {
                out_ref.preview[..pv].copy_from_slice(&decomp_buf[..pv]);
            }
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
