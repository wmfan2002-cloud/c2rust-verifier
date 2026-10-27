fn elevate(word: u64) -> u64 { word << 32 }
fn combine(remainder: u64, leading: u64) -> u64 {
    elevate(leading) | remainder
}
fn byte_cycle(bits: u64) -> u64 { bits.rotate_right(8) }
fn changed_upper_bit(bits: u64) -> u64 { bits } // Deliberately incorrect fixture.
