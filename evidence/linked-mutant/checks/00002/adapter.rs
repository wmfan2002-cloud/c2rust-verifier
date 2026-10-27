mod original {
include!("<WORKSPACE>/outputs/v07-evaluation/integration/linked-mutant/verification/sources/rust/src/operations.rs");
#[no_mangle]
pub extern "C" fn automatch_entry(arg0: u64) -> u64 {
let target: fn(u64) -> u64 = process;
target(arg0)
}
}
