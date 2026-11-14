// Authored fixture: different record layout and a feature-controlled defect.
struct Reading { marker: u8, quantity: u32 }
struct Blank { ready: bool, page: i32 }
fn collect(n: u32, t: u8) -> Reading {
    Reading { marker: t ^ 3, quantity: n ^ 7 }
}
impl Blank {
    fn empty() -> Self {
        Self { ready: false, page: if cfg!(feature="changed") { -1 } else { 0 } }
    }
}
fn parse_hex(value: u8) -> i32 {
    match value {
        b'0'..=b'9' => (value-b'0') as i32,
        b'A'..=b'F' => (value-b'A'+10) as i32,
        b'a'..=b'f' => (value-b'a'+10) as i32,
        _ => if cfg!(feature="changed") && value >= 128 { 0 } else { -1 },
    }
}
