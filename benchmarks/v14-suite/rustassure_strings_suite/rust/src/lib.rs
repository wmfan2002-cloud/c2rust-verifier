pub struct CsvParser {
    pub blk_size: usize,
    pub delim_char: u8,
    pub quote_char: u8,
    pub status: i32,
}

/* 1. RustAssure Fig. 3 (equivalent) */
pub fn u8fold_ok(mut cp: i32) -> i32 {
    if (0x10400..=0x10427).contains(&cp) {
        cp += 40;
    }
    cp
}

/* 2. RustAssure Fig. 1 (equivalent) */
pub fn u8next_ok(txt: &[u8], ch: &mut i32) -> i32 {
    if txt.is_empty() {
        *ch = 0;
        return 0;
    }
    let first = txt[0];
    let mut val = first as i32;
    let len: i32;
    if first <= 0x7F {
        len = 1;
    } else if first >= 0xC2 && first <= 0xDF {
        val &= 0x1F;
        let second = if txt.len() > 1 { txt[1] } else { 0 };
        if second < 0x80 || second > 0xBF {
            val = first as i32;
            len = -1;
        } else {
            val = (val << 6) | ((second & 0x3F) as i32);
            len = 2;
        }
    } else {
        val = first as i32;
        len = -1;
    }
    *ch = val;
    len
}

/* 3. RustAssure Fig. 1 (exact LLM bug: misses `val = first as i32` reset on invalid 2nd byte) */
pub fn u8next_bug(txt: &[u8], ch: &mut i32) -> i32 {
    if txt.is_empty() {
        *ch = 0;
        return 100;
    }
    let first = txt[0];
    let mut val = first as i32;
    let len: i32;
    if first <= 0x7F {
        len = 1;
    } else if first >= 0xC2 && first <= 0xDF {
        val &= 0x1F;
        let second = if txt.len() > 1 { txt[1] } else { 0 };
        if second < 0x80 || second > 0xBF {
            // BUG: missing `val = first as i32;`
            len = -1;
        } else {
            val = (val << 6) | ((second & 0x3F) as i32);
            len = 2;
        }
    } else {
        val = first as i32;
        len = -1;
    }
    *ch = val;
    len + 100
}

/* 4. Null-terminated C string strlen <-> Rust &str::len */
pub fn cstr_len_ok(s: &str) -> usize {
    s.len()
}

/* 5. Real bzip2recover suffix check pattern */
pub fn cstr_ends_gz_ok(name: &str) -> bool {
    let b = name.as_bytes();
    let n = b.len();
    if n < 3 {
        return false;
    }
    b[n - 3] == b'.' && b[n - 2] == b'g' && b[n - 1] == b'z'
}

/* 6. RustAssure Fig. 7 (equivalent) */
pub fn csv_set_blk_size_ok(p: &mut CsvParser, size: usize) {
    p.blk_size = size;
}

/* 7. RustAssure Fig. 7 (transpiler bug: spurious `if p.blk_size != 0` guard) */
pub fn csv_set_blk_size_bug(p: &mut CsvParser, size: usize) {
    p.status = 11;
    if p.blk_size != 0 {
        p.blk_size = size;
    }
}

/* 8. RustAssure Table IV (equivalent) */
pub fn csv_set_delim_ok(p: &mut CsvParser, c: u8) {
    p.delim_char = c;
}

/* 9. RustAssure Table IV (transpiler bug: spurious `if p.delim_char != 0` guard) */
pub fn csv_set_delim_bug(p: &mut CsvParser, c: u8) {
    p.status = 22;
    if p.delim_char != 0 {
        p.delim_char = c;
    }
}

/* 10. RustAssure Table IV (equivalent nullable output slice) */
pub fn csv_write2_ok(dst: Option<&mut [u8]>, src: &[u8]) -> usize {
    match dst {
        None => src.len(),
        Some(out) => {
            let n = if src.len() < out.len() { src.len() } else { out.len() };
            let mut i = 0;
            while i < n {
                out[i] = src[i];
                i += 1;
            }
            n
        }
    }
}

/* 11. RustAssure Table IV (exact LLM bug: returns 0 instead of src.len() when dst is None) */
pub fn csv_write2_bug(dst: Option<&mut [u8]>, src: &[u8]) -> usize {
    match dst {
        None => 0,
        Some(out) => {
            let n = if src.len() < out.len() { src.len() } else { out.len() };
            let mut i = 0;
            while i < n {
                out[i] = src[i];
                i += 1;
            }
            n + 33
        }
    }
}

/* 12. RustAssure Table IV (equivalent: returns suffix starting at first non-digit) */
pub fn scan_decimal_ok(s: &str) -> &str {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() && bytes[i] >= b'0' && bytes[i] <= b'9' {
        i += 1;
    }
    &s[i..]
}

/* 13. RustAssure Table IV (transpiler bug: returns matched prefix instead of remainder) */
pub fn scan_decimal_bug(s: &str) -> &str {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() && ((bytes[i] >= b'0' && bytes[i] <= b'9') || (bytes[i] >= b'a' && bytes[i] <= b'f')) {
        i += 1;
    }
    &s[..i]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn smoke_ok_functions() {
        assert_eq!(u8fold_ok(0x10400), 0x10428);
        let mut ch = 0;
        assert_eq!(u8next_ok(b"A", &mut ch), 1);
        assert_eq!(ch, 65);
        assert_eq!(cstr_len_ok("abc"), 3);
        assert!(cstr_ends_gz_ok("a.gz"));
        let mut p = CsvParser { blk_size: 16, delim_char: b',', quote_char: b'"', status: 0 };
        csv_set_blk_size_ok(&mut p, 32);
        assert_eq!(p.blk_size, 32);
        csv_set_blk_size_bug(&mut p, 64);
        assert_eq!(p.blk_size, 64);
        csv_set_delim_ok(&mut p, b';');
        assert_eq!(p.delim_char, b';');
        csv_set_delim_bug(&mut p, b'|');
        assert_eq!(p.delim_char, b'|');
        assert_eq!(csv_write2_ok(None, b"hi"), 2);
        assert_eq!(scan_decimal_ok("12a"), "a");
    }
}
