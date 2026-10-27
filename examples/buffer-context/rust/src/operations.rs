fn fold_bytes(bytes: &[u8]) -> u8 {
    let result = bytes.iter().fold(0, |value, byte| value ^ byte);
    if cfg!(feature = "changed") && !bytes.is_empty() { result ^ 1 } else { result }
}
