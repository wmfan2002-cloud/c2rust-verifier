fn step(value:u64)->u64 {value.wrapping_add(if cfg!(feature="changed"){4}else{3})}
fn process(value:u64)->u64 {step(value)^7}
