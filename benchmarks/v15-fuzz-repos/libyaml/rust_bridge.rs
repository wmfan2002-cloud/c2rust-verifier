use std::mem::MaybeUninit;
use std::panic;
use std::slice;
use unsafe_libyaml::{
    yaml_document_delete, yaml_document_get_root_node, yaml_document_t, yaml_event_delete,
    yaml_event_t, yaml_parser_delete, yaml_parser_initialize, yaml_parser_load,
    yaml_parser_parse, yaml_parser_scan, yaml_parser_set_input_string, yaml_parser_t,
    yaml_token_delete, yaml_token_t, YAML_SCALAR_EVENT, YAML_STREAM_END_EVENT,
    YAML_STREAM_END_TOKEN,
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

    let res = panic::catch_unwind(|| unsafe {
        let mut h: u64 = 14695981039346656037u64;
        let mut pv: Vec<u8> = Vec::with_capacity(64);
        let mut total_items: i64 = 0;

        // 1. scan
        {
            let mut parser = MaybeUninit::<yaml_parser_t>::uninit();
            let parser = parser.as_mut_ptr();
            if yaml_parser_initialize(parser).ok {
                yaml_parser_set_input_string(parser, input.as_ptr(), input.len() as u64);
                let mut token = MaybeUninit::<yaml_token_t>::uninit();
                let token = token.as_mut_ptr();
                let mut guard = 0;
                while guard < 2048 && yaml_parser_scan(parser, token).ok {
                    guard += 1;
                    let t = (*token).type_ as u32;
                    h = fnv64_feed(h, &t.to_ne_bytes());
                    if pv.len() < 24 {
                        pv.push((t & 0xff) as u8);
                    }
                    total_items += 1;
                    let done = (*token).type_ == YAML_STREAM_END_TOKEN;
                    yaml_token_delete(token);
                    if done {
                        break;
                    }
                }
                let err = (&(*parser)).error as u32;
                h = fnv64_feed(h, &err.to_ne_bytes());
                yaml_parser_delete(parser);
            }
        }

        // 2. parse
        {
            let mut parser = MaybeUninit::<yaml_parser_t>::uninit();
            let parser = parser.as_mut_ptr();
            if yaml_parser_initialize(parser).ok {
                yaml_parser_set_input_string(parser, input.as_ptr(), input.len() as u64);
                let mut event = MaybeUninit::<yaml_event_t>::uninit();
                let event = event.as_mut_ptr();
                let mut guard = 0;
                while guard < 2048 && yaml_parser_parse(parser, event).ok {
                    guard += 1;
                    let t = (*event).type_ as u32;
                    h = fnv64_feed(h, &t.to_ne_bytes());
                    if (*event).type_ == YAML_SCALAR_EVENT {
                        let ptr = (*event).data.scalar.value;
                        let len = (*event).data.scalar.length as usize;
                        if !ptr.is_null() {
                            h = fnv64_feed(h, slice::from_raw_parts(ptr, len));
                        }
                    }
                    if pv.len() < 48 {
                        pv.push((t & 0xff) as u8);
                    }
                    total_items += 1;
                    let done = (*event).type_ == YAML_STREAM_END_EVENT;
                    yaml_event_delete(event);
                    if done {
                        break;
                    }
                }
                let err = (&(*parser)).error as u32;
                h = fnv64_feed(h, &err.to_ne_bytes());
                yaml_parser_delete(parser);
            }
        }

        // 3. load
        {
            let mut parser = MaybeUninit::<yaml_parser_t>::uninit();
            let parser = parser.as_mut_ptr();
            if yaml_parser_initialize(parser).ok {
                yaml_parser_set_input_string(parser, input.as_ptr(), input.len() as u64);
                let mut doc = MaybeUninit::<yaml_document_t>::uninit();
                let doc = doc.as_mut_ptr();
                let mut guard = 0;
                while guard < 128 && yaml_parser_load(parser, doc).ok {
                    guard += 1;
                    let root = yaml_document_get_root_node(doc);
                    let has_root: u8 = if root.is_null() { 0 } else { 1 };
                    h = fnv64_feed(h, &[has_root]);
                    if !root.is_null() {
                        let rt = (*root).type_ as u32;
                        h = fnv64_feed(h, &rt.to_ne_bytes());
                        if pv.len() < 64 {
                            pv.push((rt & 0xff) as u8);
                        }
                        total_items += 1;
                    }
                    yaml_document_delete(doc);
                    if root.is_null() {
                        break;
                    }
                }
                let err = (&(*parser)).error as u32;
                h = fnv64_feed(h, &err.to_ne_bytes());
                yaml_parser_delete(parser);
            }
        }

        (total_items, h, pv)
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
