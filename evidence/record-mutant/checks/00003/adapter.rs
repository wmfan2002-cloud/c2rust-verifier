mod original {
include!("<WORKSPACE>/outputs/v07-evaluation/integration/record-mutant/verification/sources/rust/src/operations.rs");
#[no_mangle]
pub extern "C" fn automatch_entry(logical: *mut u8) -> u8 {
let mut record = Reading {amount: unsafe {core::ptr::read_unaligned(logical.add(0).cast::<u32>())}, status: unsafe {core::ptr::read_unaligned(logical.add(4).cast::<u8>())}};
let target: fn(&mut Reading) -> () = clear_state;
target(&mut record);
unsafe {core::ptr::write_unaligned(logical.add(0).cast::<u32>(), record.amount);}
unsafe {core::ptr::write_unaligned(logical.add(4).cast::<u8>(), record.status);}
0
}
}
