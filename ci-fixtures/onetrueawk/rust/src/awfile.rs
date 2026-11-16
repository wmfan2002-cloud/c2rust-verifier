//! awfile.rs — the Rust analogue of the C `FILE *` used by awk's run/lib
//! I/O machinery (plan §9.1).
//!
//! The C side (run.c openfile/stdinit/closefile/closeall/redirect/
//! awkgetline/flush_all, lib.c getrec/readrec, b.c fnematch) uses stdio
//! FILE* streams with:
//!   * glibc default full buffering (4096 bytes here, plan §0.7) for files,
//!     pipes, and non-tty stdout; line buffering for tty stdout; stderr
//!     unbuffered,
//!   * error latches with C `ferror` semantics (visible only after the
//!     buffered write that failed is actually flushed),
//!   * `getc`/`ungetc` byte streams (readrec, fnematch loop over getc),
//!   * popen(3)/pclose(3) pipes (`|`/LE modes) whose child must be reaped,
//!   * freopen("/dev/null", "r+") on the stdin/stdout/stderr slots when awk
//!     closes "/dev/stdin" etc. (run.c closefile, the Dec-2021 fix commit).
//!
//! Everything here is safe code: OS errors are latched into the C-style
//! `w_err`/`r_err` indicators and reported through bool/i32 results, never
//! panics (the C code inspects ferror and FATALs itself).

use std::cell::RefCell;
use std::io::{self, BufReader, IsTerminal, Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::fd::AsRawFd;
use std::process::{Child, Command, Stdio};
use std::rc::Rc;

/// One open awk stream — the Rust port of `FILE *`.
///
/// An AwkFile is always used behind `Rc<RefCell<AwkFile>>` (the run.rs
/// files[] table and lib.rs infile hold clones); methods take `&mut self`
/// and callers borrow_mut.
pub struct AwkFile {
    /// buffered write side (None for read-only streams, like C fopen "r")
    pub w: Option<BufOut>,
    /// C ferror latch of the write stream (set once a flush fails)
    pub w_err: bool,
    /// raw reader (files/pipes/stdin)
    pub r: Option<Box<dyn Read>>,
    /// C ferror latch of the read stream
    pub r_err: bool,
    /// read side saw EOF (C feof indicator)
    pub r_eof: bool,
    /// pushback chars, LIFO (C ungetc; glibc guarantees 1 slot, awk's
    /// fnematch pushes back a whole record tail, so we allow many)
    pub unget: Vec<u8>,
    /// '|' or LE → pclose semantics (popen child present)
    pub is_pipe: bool,
    /// popen child (owns the pipes' far ends)
    pub child: Option<Child>,
    /// Some(slot) when this stream is process stdin/stdout/stderr
    pub stdio: Option<StdioSlot>,
    /// this slot's backing has been replaced by /dev/null (freopen)
    pub devnull: bool,
}

/// Which process-standard stream a slot AwkFile is bound to.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StdioSlot {
    Stdin,
    Stdout,
    Stderr,
}

/// Buffering mode of a write stream, mirroring glibc's per-stream policy.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BufMode {
    /// glibc default: flush when the 4096-byte buffer fills (or on fflush)
    Full,
    /// stdout on a tty: additionally flush after every '\n' byte
    Line,
    /// stderr: write through immediately, no buffering
    Unbuffered,
}

/// glibc-style buffered writer: 4096-byte buffer, mode-dependent flush
/// points, and an error latch surfaced to the owning AwkFile.
pub struct BufOut {
    out: Box<dyn Write>,
    buf: Vec<u8>,
    cap: usize,
    mode: BufMode,
}

impl BufOut {
    /// Full-buffered writer with a 4096-byte buffer (glibc default for
    /// files, pipes and non-tty stdout).
    pub fn full(out: Box<dyn Write>) -> BufOut {
        BufOut {
            out,
            buf: Vec::with_capacity(4096),
            cap: 4096,
            mode: BufMode::Full,
        }
    }

    /// Line-buffered writer (stdout attached to a tty).
    pub fn line(out: Box<dyn Write>) -> BufOut {
        BufOut {
            out,
            buf: Vec::with_capacity(4096),
            cap: 4096,
            mode: BufMode::Line,
        }
    }

    /// Unbuffered writer (stderr): every write reaches the fd immediately.
    pub fn unbuffered(out: Box<dyn Write>) -> BufOut {
        BufOut {
            out,
            buf: Vec::new(),
            cap: 0,
            mode: BufMode::Unbuffered,
        }
    }

    /// Whether `buf` still holds unwritten data.
    pub fn has_pending(&self) -> bool {
        !self.buf.is_empty()
    }

    /// Replace the underlying sink (freopen: keeps our buffering policy but
    /// points the stream at a new file).  The old buffer must already be
    /// empty (callers flush first, like C freopen).
    fn set_sink(&mut self, out: Box<dyn Write>) {
        debug_assert!(self.buf.is_empty());
        self.out = out;
    }

    /// Write `data` into the buffer / sink.  Returns true when a flush to
    /// the underlying sink failed (the caller latches C ferror).  Once an
    /// error has been reported the owning AwkFile drops further writes, like
    /// C stdio after the error indicator is set.
    ///
    /// Flush triggers mirror glibc's char-at-a-time model: the buffer is
    /// flushed when appending a byte would make it exceed `cap` (so writing
    /// exactly `cap` bytes leaves them buffered at rest), and, in line mode,
    /// right after a `\n` byte is placed.  Bulk writes are decomposed into
    /// the same flush events, in the same order.
    fn write(&mut self, data: &[u8]) -> bool {
        match self.mode {
            BufMode::Unbuffered => {
                if self.out.write_all(data).is_err() {
                    return true;
                }
                // Rust's Stderr/Stdout handles sit on top of small internal
                // line buffers; push through to the fd so that "unbuffered"
                // really is unbuffered.
                self.out.flush().is_err()
            }
            BufMode::Full | BufMode::Line => {
                let start_len = self.buf.len();
                self.buf.extend_from_slice(data);
                let mut flushed = 0usize; // front bytes of buf already flushed
                let mut j = 0usize; // index into `data`
                while j < data.len() {
                    // buffer length *before* data[j] would be placed
                    let before = start_len + j - flushed;
                    if before >= self.cap {
                        // glibc flushes the full buffer before storing the
                        // byte that would overflow it
                        if self.flush_front(before) {
                            self.buf.clear();
                            return true;
                        }
                        flushed += before;
                        continue;
                    }
                    if self.mode == BufMode::Line && data[j] == b'\n' {
                        // glibc flushes through the newline just placed
                        let end = start_len + j + 1 - flushed;
                        if self.flush_front(end) {
                            self.buf.clear();
                            return true;
                        }
                        flushed += end;
                    }
                    j += 1;
                }
                false
            }
        }
    }

    /// Flush whatever is buffered to the underlying sink.  Returns true on
    /// write error (C fflush → EOF).  The sink itself is flushed as well so
    /// that no bytes linger in an intermediate line buffer.
    fn flush(&mut self) -> bool {
        if self.buf.is_empty() {
            return false;
        }
        let flushed: Vec<u8> = self.buf.drain(..).collect();
        self.write_out(&flushed)
    }

    /// Flush the first `n` buffered bytes and keep the tail buffered
    /// (glibc's partial flush); true on write error.
    fn flush_front(&mut self, n: usize) -> bool {
        debug_assert!(n <= self.buf.len());
        if n == self.buf.len() {
            return self.flush();
        }
        let tail = self.buf.split_off(n); // buf[..n] stays in self.buf
        let prefix = std::mem::take(&mut self.buf);
        let err = self.write_out(&prefix);
        self.buf = tail;
        err
    }

    /// write_all + flush of the underlying sink; true on error.
    fn write_out(&mut self, data: &[u8]) -> bool {
        if self.out.write_all(data).is_err() {
            return true;
        }
        self.out.flush().is_err()
    }
}

/// glibc default stream buffer size used by the C awk build (plan §0.7).
const BUF_CAP: usize = 4096;

impl AwkFile {
    /// Construct a stream with the given sides.
    fn new(
        w: Option<BufOut>,
        r: Option<Box<dyn Read>>,
        is_pipe: bool,
        child: Option<Child>,
        stdio: Option<StdioSlot>,
    ) -> AwkFile {
        AwkFile {
            w,
            w_err: false,
            r,
            r_err: false,
            r_eof: false,
            unget: Vec::new(),
            is_pipe,
            child,
            stdio,
            devnull: false,
        }
    }

    /// C `getc(stream)` — next byte or -1 on EOF / read error.  Drains the
    /// ungetc pushback stack first (LIFO, like C).
    pub fn getc(&mut self) -> i32 {
        if let Some(c) = self.unget.pop() {
            return i32::from(c);
        }
        if self.r_eof || self.r_err {
            return -1;
        }
        let mut b = [0u8; 1];
        match self.r.as_mut() {
            None => {
                self.r_eof = true;
                -1
            }
            Some(r) => match r.read(&mut b) {
                Ok(0) => {
                    self.r_eof = true;
                    -1
                }
                Ok(_) => i32::from(b[0]),
                Err(_) => {
                    self.r_err = true;
                    -1
                }
            },
        }
    }

    /// C `ungetc(c, stream)` — push one byte back; returns c, or -1 for
    /// c == EOF.  Clearing the EOF latch mirrors C (ungetc clears the EOF
    /// indicator).  glibc guarantees one pushback slot and awk's fnematch
    /// can push a whole tail, so we allow any number (LIFO).
    pub fn ungetc(&mut self, c: i32) -> i32 {
        if !(0..=255).contains(&c) {
            return -1;
        }
        self.r_eof = false;
        self.unget.push(c as u8);
        c
    }

    /// Buffered write (C fwrite/fputs).  Once w_err latches, further writes
    /// are dropped exactly like C stdio after the error indicator is set.
    /// The error only *appears* when the buffered data is flushed — same
    /// visibility as C ferror.
    pub fn write(&mut self, b: &[u8]) {
        if self.w_err {
            return;
        }
        let Some(w) = self.w.as_mut() else {
            return; // writing to a read-only stream: C would EBADF; awk never does
        };
        if w.write(b) {
            self.w_err = true;
        }
    }

    /// C `fflush(stream)` — 0 on success, -1 (EOF) on write error; the error
    /// is latched into w_err.  Flushing a stream with no write side is a
    /// no-op returning 0 (glibc behavior for read-only streams).
    pub fn fflush(&mut self) -> i32 {
        let Some(w) = self.w.as_mut() else {
            return 0;
        };
        if self.w_err {
            return -1; // C: fflush on an error-latched stream → EOF
        }
        if w.flush() {
            self.w_err = true;
        }
        if self.w_err { -1 } else { 0 }
    }

    /// C `ferror(stream)`.
    pub fn ferror(&self) -> bool {
        self.w_err || self.r_err
    }

    /// C `feof(stream)` (EOF latch of the read side; only used for parity —
    /// awk itself never calls feof).
    pub fn is_eof(&self) -> bool {
        self.r_eof
    }

    /// C `fclose(stream)` semantics for the error path: flush buffered
    /// output; true (EOF) iff the flush failed.  The underlying handle is
    /// dropped.  Not used for pipes (run.rs pcloses those, like C).
    pub fn fclose(&mut self) -> bool {
        let err = self.fflush() != 0;
        self.r = None;
        self.child = None;
        err
    }

    /// C `pclose(stream)` — drop the pipe end(s) so the child sees EOF, then
    /// wait for it.  Returns true exactly when C pclose returns -1 (wait
    /// failure; a non-zero child exit is NOT an error for awk, closefile
    /// only tests `pclose() == -1`).
    pub fn pclose(&mut self) -> bool {
        // C pclose's internal fclose flushes first; errors stay latched in
        // w_err (closefile/closeall already flushed and checked ferror
        // before reaching here).
        if !self.w_err && self.w.as_mut().is_some_and(|w| w.flush()) {
            self.w_err = true;
        }
        self.w = None; // drop the write half → child stdin hits EOF
        self.r = None; // drop the read half (mode LE)
        match self.child.take() {
            None => true, // pclose on a non-popen stream returns -1 in C
            Some(mut child) => child.wait().is_err(),
        }
    }

    /// C `freopen("/dev/null", "r+", stream)` for the stdio slots
    /// (run.c:1886).  Flushes any buffered output to the ORIGINAL sink
    /// first (like C freopen), then swaps the stream's backing to a
    /// /dev/null handle opened read-write and clears the error/EOF latches
    /// (C clears them on a successful reopen).  For the real stdio slots
    /// the process fd 0/1/2 is ALSO dup2'd to the /dev/null handle —
    /// exactly what glibc freopen does — so any later OS-level open of
    /// `/dev/stdin|/dev/stdout|/dev/stderr` (or a child process inheriting
    /// the fd) sees /dev/null, as in C.  Returns true iff the reopen failed
    /// (C: result == NULL), which cannot realistically happen for
    /// /dev/null.
    pub fn freopen_devnull(&mut self) -> bool {
        let _ = self.fflush(); // C freopen flushes pending output first
        let Ok(f) = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open("/dev/null")
        else {
            return true;
        };
        // C freopen("/dev/null", ..., stdin/stdout/stderr) dup2s the new
        // file over the process fd (verified: after close("/dev/stdout"),
        // further fopen("/dev/stdout") in the same C process reaches
        // /dev/null).  Reproduce that for the stdio slots.  The raw fd is
        // captured before `f` is consumed by the branch below.
        let raw_fd = f.as_raw_fd();
        if let Some(slot) = self.stdio {
            // SAFETY: the /dev/null handle was just opened successfully
            // (checked above); dup2 is async-signal-safe and cannot fail
            // for a valid fd except EBADF/EINTR (retried on EINTR).
            let target = match slot {
                StdioSlot::Stdin => 0,
                StdioSlot::Stdout => 1,
                StdioSlot::Stderr => 2,
            };
            let mut res = unsafe { libc::dup2(raw_fd, target) };
            while res == -1 {
                let err = std::io::Error::last_os_error();
                if err.raw_os_error() == Some(libc::EINTR) {
                    res = unsafe { libc::dup2(raw_fd, target) };
                } else {
                    return true;
                }
            }
        }
        if let Some(w) = self.w.as_mut() {
            // keep the stream's buffering mode; point it at /dev/null
            let Ok(dev) = f.try_clone() else {
                return true;
            };
            w.set_sink(Box::new(dev));
        } else {
            let r: Box<dyn Read> = Box::new(BufReader::with_capacity(BUF_CAP, f));
            self.r = Some(r);
        }
        self.w_err = false;
        self.r_err = false;
        self.r_eof = false;
        self.unget.clear();
        self.devnull = true;
        false
    }

    /// fopen(path, "r").
    pub fn open_read(path: &[u8]) -> Option<Rc<RefCell<AwkFile>>> {
        let f = std::fs::File::open(std::ffi::OsStr::from_bytes(path)).ok()?;
        let r: Box<dyn Read> = Box::new(BufReader::with_capacity(BUF_CAP, f));
        Some(Rc::new(RefCell::new(AwkFile::new(
            None,
            Some(r),
            false,
            None,
            None,
        ))))
    }

    /// fopen(path, "w") — create/truncate, full-buffered writes.
    pub fn open_write(path: &[u8]) -> Option<Rc<RefCell<AwkFile>>> {
        let f = std::fs::File::create(std::ffi::OsStr::from_bytes(path)).ok()?;
        let w = Some(BufOut::full(Box::new(f)));
        Some(Rc::new(RefCell::new(AwkFile::new(
            w, None, false, None, None,
        ))))
    }

    /// fopen(path, "a") — append, full-buffered writes.
    pub fn open_append(path: &[u8]) -> Option<Rc<RefCell<AwkFile>>> {
        let f = std::fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(std::ffi::OsStr::from_bytes(path))
            .ok()?;
        let w = Some(BufOut::full(Box::new(f)));
        Some(Rc::new(RefCell::new(AwkFile::new(
            w, None, false, None, None,
        ))))
    }

    /// fopen("/dev/null", "r+") — the backing store freopen() points the
    /// stdio slots at.  Reads return EOF immediately; writes vanish.
    pub fn open_readwrite_null() -> Option<Rc<RefCell<AwkFile>>> {
        let f = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open("/dev/null")
            .ok()?;
        let w = Some(BufOut::full(Box::new(f.try_clone().ok()?)));
        let r: Box<dyn Read> = Box::new(BufReader::with_capacity(BUF_CAP, f));
        Some(Rc::new(RefCell::new(AwkFile::new(
            w,
            Some(r),
            false,
            None,
            None,
        ))))
    }

    /// Bind a stream to process stdin/stdout/stderr (run.c stdinit slots 0-2
    /// and the "-" / plain-stdout uses).  Stdout is line-buffered when it is
    /// a tty and full-buffered otherwise; stderr is unbuffered — exactly
    /// glibc's default policies for the standard streams.
    pub fn stdio_slot(slot: StdioSlot) -> Rc<RefCell<AwkFile>> {
        let f = match slot {
            StdioSlot::Stdin => {
                let r: Box<dyn Read> = Box::new(io::stdin());
                AwkFile::new(None, Some(r), false, None, Some(slot))
            }
            StdioSlot::Stdout => {
                let out: Box<dyn Write> = Box::new(io::stdout());
                let w = if io::stdout().is_terminal() {
                    BufOut::line(out)
                } else {
                    BufOut::full(out)
                };
                AwkFile::new(Some(w), None, false, None, Some(slot))
            }
            StdioSlot::Stderr => {
                let out: Box<dyn Write> = Box::new(io::stderr());
                let w = BufOut::unbuffered(out);
                AwkFile::new(Some(w), None, false, None, Some(slot))
            }
        };
        Rc::new(RefCell::new(f))
    }

    /// popen(cmd, "w"): spawn `sh -c cmd` with our write pipe as its stdin.
    /// Returns None when the spawn fails (C popen → NULL).
    pub fn popen_write(cmd: &[u8]) -> Option<Rc<RefCell<AwkFile>>> {
        let mut child = Command::new("sh")
            .arg("-c")
            .arg(std::ffi::OsStr::from_bytes(cmd))
            .stdin(Stdio::piped())
            .spawn()
            .ok()?;
        let stdin = child.stdin.take()?;
        let w = Some(BufOut::full(Box::new(stdin)));
        Some(Rc::new(RefCell::new(AwkFile::new(
            w,
            None,
            true,
            Some(child),
            None,
        ))))
    }

    /// popen(cmd, "r"): spawn `sh -c cmd` with its stdout piped to us.
    /// Returns None when the spawn fails (C popen → NULL).
    pub fn popen_read(cmd: &[u8]) -> Option<Rc<RefCell<AwkFile>>> {
        let mut child = Command::new("sh")
            .arg("-c")
            .arg(std::ffi::OsStr::from_bytes(cmd))
            .stdout(Stdio::piped())
            .spawn()
            .ok()?;
        let stdout = child.stdout.take()?;
        let r: Box<dyn Read> = Box::new(BufReader::with_capacity(BUF_CAP, stdout));
        Some(Rc::new(RefCell::new(AwkFile::new(
            None,
            Some(r),
            true,
            Some(child),
            None,
        ))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_sink() -> (BufOut, Rc<std::cell::RefCell<Vec<u8>>>) {
        let v = Rc::new(std::cell::RefCell::new(Vec::new()));
        let v2 = v.clone();
        struct Sink(Rc<std::cell::RefCell<Vec<u8>>>);
        impl Write for Sink {
            fn write(&mut self, b: &[u8]) -> io::Result<usize> {
                self.0.borrow_mut().extend_from_slice(b);
                Ok(b.len())
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }
        (BufOut::full(Box::new(Sink(v2))), v)
    }

    #[test]
    fn full_buffering_flushes_on_capacity() {
        let (mut w, sink) = make_sink();
        assert!(!w.write(&[b'a'; 100]));
        assert!(sink.borrow().is_empty(), "buffered until flush");
        assert!(!w.flush());
        assert_eq!(sink.borrow().len(), 100);
        // capacity semantics: writing exactly 4096 leaves the buffer full
        // (glibc flushes only when the next byte would overflow) ...
        let (mut w2, sink2) = make_sink();
        assert!(!w2.write(&[b'x'; 4096]));
        assert!(sink2.borrow().is_empty());
        assert!(w2.has_pending());
        // ... and the following byte flushes exactly the first 4096
        assert!(!w2.write(&[b'y'; 16]));
        assert_eq!(sink2.borrow().len(), 4096);
        assert_eq!(sink2.borrow()[0], b'x');
        assert!(!w2.flush());
        assert_eq!(sink2.borrow().len(), 4096 + 16);
        assert!(!w2.has_pending());
        // a single oversized write decomposes into cap-sized flushes
        let (mut w3, sink3) = make_sink();
        assert!(!w3.write(&[b'z'; 4096 * 2 + 100]));
        assert_eq!(sink3.borrow().len(), 4096 * 2);
        assert_eq!(sink3.borrow().len(), 8192);
        assert!(!w3.flush());
        assert_eq!(sink3.borrow().len(), 4096 * 2 + 100);
    }

    #[test]
    fn line_buffering_flushes_through_newline() {
        let (mut w, sink) = {
            let v = Rc::new(std::cell::RefCell::new(Vec::new()));
            let v2 = v.clone();
            struct Sink(Rc<std::cell::RefCell<Vec<u8>>>);
            impl Write for Sink {
                fn write(&mut self, b: &[u8]) -> io::Result<usize> {
                    self.0.borrow_mut().extend_from_slice(b);
                    Ok(b.len())
                }
                fn flush(&mut self) -> io::Result<()> {
                    Ok(())
                }
            }
            (BufOut::line(Box::new(Sink(v2))), v)
        };
        assert!(!w.write(b"abc\ndef"));
        assert_eq!(&sink.borrow()[..], b"abc\n", "flush through the newline");
        assert!(w.has_pending(), "tail stays buffered");
        assert!(!w.flush());
        assert_eq!(&sink.borrow()[..], b"abc\ndef");
        assert!(!w.has_pending());
    }

    #[test]
    fn unbuffered_writes_through() {
        let v = Rc::new(std::cell::RefCell::new(Vec::new()));
        let v2 = v.clone();
        struct Sink(Rc<std::cell::RefCell<Vec<u8>>>);
        impl Write for Sink {
            fn write(&mut self, b: &[u8]) -> io::Result<usize> {
                self.0.borrow_mut().extend_from_slice(b);
                Ok(b.len())
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }
        let mut w = BufOut::unbuffered(Box::new(Sink(v2)));
        assert!(!w.write(b"hello"));
        assert_eq!(&v.borrow()[..], b"hello");
    }

    #[test]
    fn error_latch_on_flush_failure() {
        struct Fail;
        impl Write for Fail {
            fn write(&mut self, _b: &[u8]) -> io::Result<usize> {
                Err(io::Error::other("disk full"))
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }
        let mut af = AwkFile {
            w: Some(BufOut::full(Box::new(Fail))),
            w_err: false,
            r: None,
            r_err: false,
            r_eof: false,
            unget: vec![],
            is_pipe: false,
            child: None,
            stdio: None,
            devnull: false,
        };
        af.write(b"12345"); // buffered: no error yet
        assert!(!af.ferror());
        assert_eq!(af.fflush(), -1); // flush hits the failing sink
        assert!(af.ferror());
        af.write(b"more"); // dropped once latched, like C stdio
        assert_eq!(af.fflush(), -1);
        assert!(af.w.as_ref().unwrap().buf.is_empty());
    }

    #[test]
    fn getc_ungetc_roundtrip() {
        let v: Box<dyn Read> = Box::new(&b"hello"[..]);
        let mut af = AwkFile::new(None, Some(v), false, None, None);
        assert_eq!(af.getc(), b'h' as i32);
        assert_eq!(af.ungetc(b'h' as i32), b'h' as i32);
        assert_eq!(af.getc(), b'h' as i32);
        assert_eq!(af.ungetc(b'X' as i32), b'X' as i32);
        assert_eq!(af.ungetc(b'Y' as i32), b'Y' as i32);
        assert_eq!(af.getc(), b'Y' as i32, "LIFO pushback");
        assert_eq!(af.getc(), b'X' as i32);
        assert_eq!(af.getc(), b'e' as i32);
        // drain to EOF
        let mut n = 0;
        while af.getc() != -1 {
            n += 1;
        }
        assert_eq!(n, 3); // llo
        assert_eq!(af.getc(), -1);
        assert!(af.is_eof());
        assert!(!af.ferror());
        // ungetc clears the EOF latch and re-serves the byte
        assert_eq!(af.ungetc(b'z' as i32), b'z' as i32);
        assert!(!af.is_eof());
        assert_eq!(af.getc(), b'z' as i32);
        assert_eq!(af.getc(), -1);
        assert_eq!(af.ungetc(-1), -1, "cannot push EOF");
    }

    #[test]
    fn getc_empty_and_read_error() {
        let mut af = AwkFile::new(None, None, false, None, None); // no read side
        assert_eq!(af.getc(), -1);
        assert!(af.is_eof());
        struct ErrReader;
        impl Read for ErrReader {
            fn read(&mut self, _b: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::other("boom"))
            }
        }
        let mut af2 = AwkFile::new(None, Some(Box::new(ErrReader)), false, None, None);
        assert_eq!(af2.getc(), -1);
        assert!(af2.ferror(), "read error latched, EOF not");
        assert!(!af2.is_eof());
    }

    #[test]
    fn file_roundtrip_and_append() {
        let dir = std::env::temp_dir().join(format!("chorus-awfile-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("t.txt");
        let path = p.as_os_str().as_bytes().to_vec();
        {
            let f = AwkFile::open_write(&path).expect("create");
            f.borrow_mut().write(b"line one\nline two\n");
            assert_eq!(f.borrow_mut().fflush(), 0);
        }
        let got = std::fs::read(&p).unwrap();
        assert_eq!(got, b"line one\nline two\n");
        // append
        {
            let f = AwkFile::open_append(&path).expect("append");
            f.borrow_mut().write(b"tail");
            assert!(!f.borrow_mut().fclose());
        }
        assert_eq!(std::fs::read(&p).unwrap(), b"line one\nline two\ntail");
        // read back through getc
        {
            let f = AwkFile::open_read(&path).expect("open");
            let mut s = Vec::new();
            loop {
                let c = f.borrow_mut().getc();
                if c == -1 {
                    break;
                }
                s.push(c as u8);
            }
            assert_eq!(s, b"line one\nline two\ntail");
        }
        // open failure -> None
        assert!(AwkFile::open_read(dir.join("nope").as_os_str().as_bytes()).is_none());
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn popen_write_read_and_pclose() {
        let dir = std::env::temp_dir().join(format!("chorus-awpipe-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("out.txt");
        let ps = p.as_os_str().as_bytes().to_vec();
        // | "cat > file"  (sh -c)
        {
            let mut cmd = b"cat > ".to_vec();
            cmd.extend_from_slice(&ps);
            let f = AwkFile::popen_write(&cmd).expect("popen w");
            {
                let mut bf = f.borrow_mut();
                bf.write(b"through the pipe\n");
                bf.write(b"second line\n");
                assert!(!bf.pclose(), "pclose ok");
                assert!(bf.w.is_none());
            }
        }
        assert_eq!(
            std::fs::read(&p).unwrap(),
            b"through the pipe\nsecond line\n"
        );
        // read side: `echo hello`
        {
            let f = AwkFile::popen_read(b"echo hello").expect("popen r");
            let mut s = Vec::new();
            loop {
                let c = f.borrow_mut().getc();
                if c == -1 {
                    break;
                }
                s.push(c as u8);
            }
            assert_eq!(s, b"hello\n");
            assert!(!f.borrow_mut().pclose());
        }
        // failing command: spawn succeeds (sh runs), pclose not an error
        {
            let f = AwkFile::popen_read(b"exit 3").expect("popen r");
            assert_eq!(f.borrow_mut().getc(), -1);
            assert!(!f.borrow_mut().pclose(), "child exit code != wait error");
        }
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn freopen_devnull_swaps_slot_backing() {
        let dir = std::env::temp_dir().join(format!("chorus-awdevnull-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let p = dir.join("orig.txt");
        std::fs::write(&p, b"").unwrap();
        let path = p.as_os_str().as_bytes().to_vec();
        let f = AwkFile::open_write(&path).expect("open");
        {
            let mut bf = f.borrow_mut();
            bf.write(b"flushed before swap");
            assert!(!bf.freopen_devnull(), "reopen ok");
            bf.write(b"vanishes");
            assert_eq!(bf.fflush(), 0);
        }
        assert_eq!(std::fs::read(&p).unwrap(), b"flushed before swap");
        // read side of a /dev/null stream is at EOF immediately
        let f = AwkFile::open_read(&path).expect("open r");
        f.borrow_mut().freopen_devnull();
        assert_eq!(f.borrow_mut().getc(), -1);
        assert!(f.borrow().is_eof());
        std::fs::remove_dir_all(&dir).ok();
    }
}
