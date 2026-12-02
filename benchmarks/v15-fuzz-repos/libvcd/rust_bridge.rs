use std::panic;
use std::slice;
use libvcd_rs::{Timestamp, Vcd};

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

fn build_vcd_text(data: &[u8]) -> String {
    if data.len() < 4 {
        return String::new();
    }
    let flags = data[0];
    let units = ["ps", "ns", "us", "ms"];
    let sig_names = ["clk", "data", "rst", "bus"];
    let safe_ids = ['!', '"', '%', '&'];
    let mut s = String::with_capacity(512);

    if (flags & 1) != 0 {
        s.push_str(&format!("$date\n  2026-01-{:02}\n$end\n", 1 + (data[1] % 28)));
    }
    if (flags & 2) != 0 {
        s.push_str(&format!("$version\n  vcd_sim_{}\n$end\n", data[1] & 7));
    }
    if (flags & 4) != 0 {
        let scale = if (data[2] & 1) != 0 { 10 } else { 1 };
        let unit = units[((data[2] >> 1) & 3) as usize];
        s.push_str(&format!("$timescale\n\t{}{}\n$end\n", scale, unit));
    }
    if (flags & 8) != 0 {
        s.push_str("$comment\n  fuzz_hdr\n$end\n");
    }

    s.push_str("$scope module top $end\n");
    let n_sigs = (1 + (data[2] % 3) as usize).min(3);
    for idx in 0..n_sigs {
        let width = if idx == 1 { 4 } else { 1 };
        s.push_str(&format!("$var wire {} {} {} $end\n", width, safe_ids[idx], sig_names[idx]));
    }
    if (flags & 16) != 0 {
        s.push_str("$scope module sub $end\n$var wire 1 ( inner $end\n$upscope $end\n");
    }
    s.push_str("$upscope $end\n$enddefinitions $end\n");

    if (flags & 32) != 0 {
        s.push_str("$dumpvars\n0!\n$end\n");
    }
    if (flags & 192) == 192 {
        s.push_str("$bogus\n$end\n");
        return s;
    }

    let mut ts: u32 = 0;
    let mut pos: usize = 3;
    let mut events: usize = 0;
    let sval = ['0', '1', 'x', 'z'];
    while pos + 2 <= data.len() && events < 16 && s.len() + 64 < 4096 {
        let step = data[pos];
        let valb = data[pos + 1];
        pos += 2;
        if (step & 1) != 0 {
            ts += 1 + (((step >> 1) & 15) as u32);
            s.push_str(&format!("#{}\n", ts));
        }
        let sidx = ((step >> 5) as usize) % n_sigs;
        if sidx == 1 {
            let mut bits = String::with_capacity(4);
            for b in 0..4 {
                let nib = (valb >> (b * 2)) & 3;
                bits.push(sval[nib as usize]);
            }
            s.push_str(&format!("b{} {}\n", bits, safe_ids[sidx]));
        } else {
            s.push_str(&format!("{}{}\n", sval[(valb & 3) as usize], safe_ids[sidx]));
        }
        events += 1;
    }
    s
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
        let vcd_text = build_vcd_text(input);
        let path = format!("/tmp/c2rust_v16_vcd_r_{}.vcd", std::process::id());
        if std::fs::write(&path, vcd_text.as_bytes()).is_err() {
            return (-2i64, h, Vec::new());
        }
        let parsed = Vcd::vcd_read_from_path(&path);
        let _ = std::fs::remove_file(&path);
        let vcd = match parsed {
            Ok(v) => v,
            Err(_) => {
                h = fnv64_feed(h, &0i32.to_ne_bytes());
                return (-1i64, h, Vec::new());
            }
        };

        h = fnv64_feed(h, &1i32.to_ne_bytes());
        let sc = vcd.signals_count() as u32;
        h = fnv64_feed(h, &sc.to_ne_bytes());
        h = fnv64_feed(h, vcd.date().as_bytes());
        h = fnv64_feed(h, vcd.version().as_bytes());
        let tscale = vcd.timescale().scale() as u32;
        h = fnv64_feed(h, &tscale.to_ne_bytes());
        h = fnv64_feed(h, vcd.timescale().unit().as_bytes());

        let qnames = ["clk", "data", "rst", "missing"];
        let qts = [0u32, 5u32, 20u32, 100u32];
        let mut summary: Vec<u8> = Vec::new();
        let mut hits: i64 = 0;
        for name in &qnames {
            if let Some(sig) = vcd.vcd_get_signal_by_name(name) {
                h = fnv64_feed(h, &[1u8]);
                let sz = sig.size() as u32;
                let cc = sig.changes_count() as u32;
                h = fnv64_feed(h, &sz.to_ne_bytes());
                h = fnv64_feed(h, &cc.to_ne_bytes());
                for &t in &qts {
                    if let Some(val) = Vcd::vcd_signal_get_value_at_timestamp(sig, Timestamp::new(t)) {
                        h = fnv64_feed(h, &[1u8]);
                        h = fnv64_feed(h, val.as_bytes());
                        hits += 1;
                        if summary.len() + val.len() + 1 < 64 {
                            summary.extend_from_slice(val.as_bytes());
                            summary.push(b';');
                        }
                    } else {
                        h = fnv64_feed(h, &[0u8]);
                    }
                }
            } else {
                h = fnv64_feed(h, &[0u8]);
            }
        }
        ((sc as i64) * 100 + hits, h, summary)
    });

    match res {
        Ok((rc, h, summary)) => {
            out_ref.status = 0;
            out_ref.ret_code = rc;
            out_ref.out_hash = h;
            out_ref.out_len = summary.len() as u32;
            let n = summary.len().min(64);
            out_ref.preview[..n].copy_from_slice(&summary[..n]);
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
