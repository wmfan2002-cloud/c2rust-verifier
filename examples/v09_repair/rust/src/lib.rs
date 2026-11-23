fn step(x: u32) -> u32 { x.wrapping_add(2) }
fn complement(x: u32) -> u32 { !x }
#[test] fn original_smoke() { assert!(step(0) > 0); assert_eq!(complement(0), u32::MAX); }
