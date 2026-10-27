fn shift_bounded(x:u64,n:u64)->u64 {x >> (n & 63)}
fn bit_population(x:u32)->u32 {x.count_ones()}
fn quotient_nonzero(x:u32,y:u32)->u32 {x/(y|1)}
