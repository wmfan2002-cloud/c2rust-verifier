use std::process::exit;

fn main() {
    // C argv is byte data; env::args() panics on non-UTF-8 arguments
    // (e.g. awk programs with raw 8-bit bytes), so collect raw bytes.
    let args: Vec<Vec<u8>> = std::env::args_os().map(argv_bytes).collect();
    exit(awk::main::awk_main(args));
}

fn argv_bytes(a: std::ffi::OsString) -> Vec<u8> {
    #[cfg(unix)]
    {
        use std::os::unix::ffi::OsStringExt;
        a.into_vec()
    }
    #[cfg(not(unix))]
    {
        a.to_string_lossy().into_owned().into_bytes()
    }
}
