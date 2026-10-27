// Field names and declaration order are deliberately different from C.
struct Reading {
    status: u8,
    amount: u32,
}
fn adjust_state(value: &mut Reading, delta: u32) -> u32 {
    value.amount = value.amount.wrapping_add(delta);
    value.status ^= 3;
    value.amount
}
fn inspect_state(value: &Reading) -> u32 {
    value.amount ^ value.status as u32
}
fn clear_state(value: &mut Reading) {
    value.amount = 0;
    value.status = if cfg!(feature = "changed") { 1 } else { 0 };
}
