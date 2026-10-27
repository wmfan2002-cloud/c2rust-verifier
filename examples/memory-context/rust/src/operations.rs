fn transform_bytes(x:&mut [u8], key:u8){for b in x {*b ^= key;}}
fn aggregate_signed(x:&[i16])->i32 {x.iter().map(|&v|v as i32).sum()}
fn head_word(x:&[u32])->u32 {x.first().copied().unwrap_or(0)}
fn duplicate_values(to:&mut [u16], from:&[u16]){to.copy_from_slice(from);}
fn paint(x:&mut [u8],v:u8){x.fill(v);}
fn adjust_counter(x:&mut u32, amount:u32){*x=x.wrapping_add(amount);}
unsafe fn alter_word(x:*mut u64)->u32 {*x ^=123;1}
fn exchange_values(x:&mut u32,y:&mut u32){std::mem::swap(x,y);}
fn maybe_update(x:&mut u32,k:u8){if k!=0 {*x=if cfg!(feature="changed") {10} else {9};}}
struct Entry {a:u32,b:u32}
fn record_total(x:&Entry)->u32 {x.a.wrapping_add(x.b)}
fn allocate_bytes(n:usize)->Vec<u8>{vec![0;n]}
