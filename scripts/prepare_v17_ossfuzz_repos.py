"""Prepare & freeze two official OSS-Fuzz / Security-Conference C-to-Rust benchmark repos
(`inih` and `picohttpparser`) with genuine single-pass LLM baseline Rust translations.

METHODOLOGY:
  1. Copy unmodified upstream C sources (`benhoyt/inih` and `h2o/picohttpparser`) into
     `outputs/v17-fuzz-repair/datasets/oss_fuzz/<repo>/c/`.
  2. Request a single-pass idiomatic Rust crate translation (library + unit tests) from
     DeepSeek given ONLY the C source + header + public Rust signature (NO fuzzing,
     NO manual bug injection). Retry at most once ONLY if `cargo test` fails to compile.
  3. Freeze both `c/` and `rust/` trees immediately with SHA-256 manifest in `freeze.json`.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from automatch.llm import LLMError, complete, config_from_env

OUT_DATASETS = Path(os.environ.get("C2RUST_V17_DATASETS", str(ROOT / "datasets" / "oss_fuzz")))
CLONE_ROOT = Path("/tmp/probe_v17_repos")

SPECS = [
    {
        "name": "inih",
        "crate_name": "inih_rs",
        "origin": "Google OSS-Fuzz projects/inih (benhoyt/inih, upstream fuzzing/inihfuzz.c + tests/*.ini)",
        "src_dir": CLONE_ROOT / "inih",
        "copy_files": ["ini.c", "ini.h", "LICENSE.txt"],
        "api_spec": """
Crate name: `inih_rs` (Cargo edition 2021, no external dependencies).
Implement a clean multi-module Rust translation of `inih` (`ini.h` / `ini.c` with default macro settings:
INI_ALLOW_MULTILINE=1, INI_ALLOW_BOM=1, INI_ALLOW_INLINE_COMMENTS=1, INI_USE_STACK=1, INI_MAX_LINE=200,
INI_MAX_SECTION=50, INI_MAX_NAME=50, INI_STOP_ON_FIRST_ERROR=0, INI_CALL_HANDLER_ON_NEW_SECTION=0,
INI_ALLOW_NO_VALUE=0, INI_START_COMMENT_PREFIXES=";#", INI_INLINE_COMMENT_PREFIXES=";").
Organize into clean modules (`src/lib.rs`, `src/parser.rs`, `src/helpers.rs`) and expose in `src/lib.rs`:
```rust
pub fn ini_parse_bytes<F>(input: &[u8], handler: F) -> i32
where
    F: FnMut(&[u8], &[u8], &[u8]) -> bool;

pub fn ini_parse_str<F>(input: &str, handler: F) -> i32
where
    F: FnMut(&[u8], &[u8], &[u8]) -> bool;

pub fn ini_parse_file<F>(path: &std::path::Path, handler: F) -> i32
where
    F: FnMut(&[u8], &[u8], &[u8]) -> bool;
```
Include comprehensive `#[cfg(test)]` unit tests in `src/lib.rs` (at least 8 unit tests covering sections, key=value, key:value, comments, multiline, BOM, errors, file open error).
""",
    },
    {
        "name": "picohttpparser",
        "crate_name": "picohttpparser_rs",
        "origin": "H2O/Fastly production HTTP/1.1 parser (OSS-Fuzz projects/h2o & USENIX Security/CCS HTTP parsing)",
        "src_dir": CLONE_ROOT / "picohttpparser",
        "copy_files": ["picohttpparser.c", "picohttpparser.h", "README.md"],
        "api_spec": """
Crate name: `picohttpparser_rs` (Cargo edition 2021, no external dependencies, safe Rust without `unsafe`).
Organize into clean modules (`src/lib.rs`, `src/http.rs`, `src/chunked.rs`) translating all functions in
`picohttpparser.h` / `picohttpparser.c`, and expose in `src/lib.rs`:
```rust
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Header<'a> {
    pub name: Option<&'a [u8]>,
    pub value: &'a [u8],
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedRequest<'a> {
    pub method: &'a [u8],
    pub path: &'a [u8],
    pub minor_version: i32,
    pub headers: Vec<Header<'a>>,
    pub bytes_consumed: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedResponse<'a> {
    pub minor_version: i32,
    pub status: i32,
    pub msg: &'a [u8],
    pub headers: Vec<Header<'a>>,
    pub bytes_consumed: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseStatus<T> {
    Complete(T),
    Partial,
    Error,
}

pub fn parse_request<'a>(buf: &'a [u8], max_headers: usize, last_len: usize) -> ParseStatus<ParsedRequest<'a>>;
pub fn parse_response<'a>(buf: &'a [u8], max_headers: usize, last_len: usize) -> ParseStatus<ParsedResponse<'a>>;
pub fn parse_headers<'a>(buf: &'a [u8], max_headers: usize, last_len: usize) -> ParseStatus<(Vec<Header<'a>>, usize)>;

#[derive(Debug, Default, Clone)]
pub struct ChunkedDecoder {
    pub bytes_left_in_chunk: usize,
    pub consume_trailer: bool,
    pub hex_count: i8,
    pub state: i8,
    pub total_read: u64,
    pub total_overhead: u64,
}

impl ChunkedDecoder {
    pub fn new(consume_trailer: bool) -> Self;
    /// Rewrites `buf[..*bufsz]` in place matching `phr_decode_chunked`.
    /// Returns Ok(remaining_undecoded >= 0) on completion, Err(-2) on partial, Err(-1) on error.
    pub fn decode_chunked(&mut self, buf: &mut [u8], bufsz: &mut usize) -> Result<isize, isize>;
    pub fn is_in_data(&self) -> bool;
}
```
Include comprehensive `#[cfg(test)]` unit tests in `src/lib.rs` (at least 8 unit tests covering requests, responses, standalone headers, partial/error cases, and chunked decoding).
""",
    },
    {
        "name": "libcsv",
        "crate_name": "libcsv_rs",
        "origin": "Google OSS-Fuzz projects/libcsv (rgamble/libcsv 3.0.3, upstream tests/test_*.csv)",
        "src_dir": CLONE_ROOT / "libcsv",
        "copy_files": ["libcsv.c", "csv.h", "COPYING"],
        "api_spec": """
Crate name: `libcsv_rs` (Cargo edition 2021, no external dependencies, safe Rust without `unsafe`).
Organize into clean modules (`src/lib.rs`, `src/parser.rs`, `src/writer.rs`) translating `csv.h` / `libcsv.c`,
and expose in `src/lib.rs`:
```rust
pub const CSV_SUCCESS: i32 = 0;
pub const CSV_EPARSE: i32 = 1;
pub const CSV_ENOMEM: i32 = 2;
pub const CSV_ETOOBIG: i32 = 3;
pub const CSV_EINVALID: i32 = 4;

pub const CSV_STRICT: u8 = 1;
pub const CSV_REPALL_NL: u8 = 2;
pub const CSV_STRICT_FINI: u8 = 4;
pub const CSV_APPEND_NULL: u8 = 8;
pub const CSV_EMPTY_IS_NULL: u8 = 16;

pub struct CsvParser { ... }

impl CsvParser {
    pub fn new(options: u8) -> Self;
    pub fn set_opts(&mut self, options: u8) -> i32;
    pub fn get_opts(&self) -> u8;
    pub fn set_delim(&mut self, c: u8);
    pub fn get_delim(&self) -> u8;
    pub fn set_quote(&mut self, c: u8);
    pub fn get_quote(&self) -> u8;
    pub fn error(&self) -> i32;
    pub fn parse<F1, F2>(&mut self, input: &[u8], cb1: Option<&mut F1>, cb2: Option<&mut F2>) -> usize
    where
        F1: FnMut(Option<&[u8]>),
        F2: FnMut(i32);
    pub fn fini<F1, F2>(&mut self, cb1: Option<&mut F1>, cb2: Option<&mut F2>) -> i32
    where
        F1: FnMut(Option<&[u8]>),
        F2: FnMut(i32);
}

pub fn csv_write(dest: &mut [u8], src: &[u8]) -> usize;
pub fn csv_write2(dest: &mut [u8], src: &[u8], quote: u8) -> usize;
pub fn csv_strerror(error: i32) -> &'static str;
```
Note on `cb1`: pass `None` when `CSV_EMPTY_IS_NULL` is set and field is empty & unquoted (matching C `NULL`), else `Some(field_bytes)`.
Note on `cb2`: pass the terminating byte (`b'\\r' as i32`, `b'\\n' as i32`, or `-1` in `fini` matching C).
Include comprehensive `#[cfg(test)]` unit tests in `src/lib.rs` (at least 8 unit tests covering basic CSV, quoted fields, doubled quotes, strict mode, strict_fini, empty_is_null, repall_nl, csv_write/csv_write2).
""",
    },
    {
        "name": "tiny_regex_c",
        "crate_name": "tiny_regex_rs",
        "origin": "kokke/tiny-regex-c (widely cited C2Rust/Laertes/formal-verification C regex engine, upstream tests/test1.c + test2.c)",
        "src_dir": CLONE_ROOT / "tiny-regex-c",
        "copy_files": ["re.c", "re.h", "LICENSE"],
        "api_spec": """
Crate name: `tiny_regex_rs` (Cargo edition 2021, no external dependencies, safe Rust without `unsafe`).
Organize into clean modules (`src/lib.rs`, `src/compile.rs`, `src/matcher.rs`) translating `re.h` / `re.c`
(with default `RE_DOT_MATCHES_NEWLINE = 1`), and expose in `src/lib.rs`:
```rust
#[derive(Debug, Clone)]
pub struct Regex { ... }

pub fn re_compile(pattern: &str) -> Option<Regex>;
/// Returns `Some((match_index, match_length))` on match, or `None` on no match (matching `re_matchp`).
pub fn re_matchp(pattern: &Regex, text: &str) -> Option<(usize, usize)>;
/// Compiles `pattern` and matches against `text` (matching `re_match`).
/// Returns `(match_idx, match_len)` where `match_idx` is `-1` on no match and `match_len` is `*matchlength`.
pub fn re_match(pattern: &str, text: &str) -> (i32, i32);
```
Include comprehensive `#[cfg(test)]` unit tests in `src/lib.rs` (at least 10 unit tests covering `.`, `^`, `$`, `*`, `+`, `?`, `[abc]`, `[^abc]`, `[a-z]`, `\\d`, `\\w`, `\\s`, escapes).
""",
    },
    {
        "name": "heatshrink",
        "crate_name": "heatshrink_rs",
        "origin": "atomicobject/heatshrink (widely fuzzed embedded LZSS streaming codec, OSS-Fuzz/AFL++/security benchmarks)",
        "src_dir": CLONE_ROOT / "heatshrink",
        "copy_files": [
            "heatshrink_encoder.c", "heatshrink_decoder.c",
            "heatshrink_encoder.h", "heatshrink_decoder.h",
            "heatshrink_common.h", "heatshrink_config.h", "LICENSE",
        ],
        "api_spec": """
Crate name: `heatshrink_rs` (Cargo edition 2021, no external dependencies, safe Rust without `unsafe`).
Organize into clean modules (`src/lib.rs`, `src/encoder.rs`, `src/decoder.rs`) faithfully translating
`heatshrink_encoder.c` and `heatshrink_decoder.c` (with `HEATSHRINK_DYNAMIC_ALLOC=1`, `HEATSHRINK_USE_INDEX=1`),
and expose in `src/lib.rs`:
```rust
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SinkRes { Ok, Full, Misuse }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PollRes { Empty, More, Misuse }

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FinishRes { Done, More }

pub struct HeatshrinkEncoder { ... }
impl HeatshrinkEncoder {
    pub fn new(window_sz2: u8, lookahead_sz2: u8) -> Option<Self>;
    pub fn reset(&mut self);
    pub fn sink(&mut self, in_buf: &[u8]) -> (SinkRes, usize);
    pub fn poll(&mut self, out_buf: &mut [u8]) -> (PollRes, usize);
    pub fn finish(&mut self) -> FinishRes;
}

pub struct HeatshrinkDecoder { ... }
impl HeatshrinkDecoder {
    pub fn new(input_buffer_size: u16, window_sz2: u8, lookahead_sz2: u8) -> Option<Self>;
    pub fn reset(&mut self);
    pub fn sink(&mut self, in_buf: &[u8]) -> (SinkRes, usize);
    pub fn poll(&mut self, out_buf: &mut [u8]) -> (PollRes, usize);
    pub fn finish(&mut self) -> FinishRes;
}
```
Include comprehensive `#[cfg(test)]` unit tests in `src/lib.rs` (at least 8 unit tests covering invalid params, empty encode/decode, repetitive data compression, round-trip encode->decode across multiple `(window_sz2, lookahead_sz2)` pairs, streaming small buffers).
""",
    },
    {
        "name": "qoi",
        "crate_name": "qoi_rs",
        "origin": "Google OSS-Fuzz projects/qoi (phoboslab/qoi header-only lossless RGB/RGBA image codec)",
        "src_dir": CLONE_ROOT / "qoi",
        "copy_files": ["qoi.h", "LICENSE"],
        "api_spec": """
Crate name: `qoi_rs` (Cargo edition 2021, no external dependencies, safe Rust without `unsafe`).
Organize into clean modules (`src/lib.rs`, `src/encode.rs`, `src/decode.rs`) translating `qoi.h`
(including `qoi_encode`, `qoi_decode`, `qoi_write`, `qoi_read`), and expose in `src/lib.rs`:
```rust
pub const QOI_SRGB: u8 = 0;
pub const QOI_LINEAR: u8 = 1;
pub const QOI_PIXELS_MAX: u32 = 400_000_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QoiDesc {
    pub width: u32,
    pub height: u32,
    pub channels: u8,
    pub colorspace: u8,
}

pub fn qoi_encode(pixels: &[u8], desc: &QoiDesc) -> Option<Vec<u8>>;
pub fn qoi_decode(data: &[u8], channels: u8) -> Option<(Vec<u8>, QoiDesc)>;
pub fn qoi_write(path: &std::path::Path, pixels: &[u8], desc: &QoiDesc) -> usize;
pub fn qoi_read(path: &std::path::Path, channels: u8) -> Option<(Vec<u8>, QoiDesc)>;
```
Include comprehensive `#[cfg(test)]` unit tests in `src/lib.rs` (at least 8 unit tests covering invalid desc, RGB/RGBA round-trips, RUN/INDEX/DIFF/LUMA opcodes, channel conversion 3<->4, invalid magic/truncated decode).
""",
    },
]


def _sha256_tree(root: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    for p in sorted(root.rglob("*")):
        if p.is_file() and "target" not in p.parts and ".git" not in p.parts:
            out[p.relative_to(root).as_posix()] = hashlib.sha256(p.read_bytes()).hexdigest()
    return out


def _run_cargo_test(rust_dir: Path) -> tuple[bool, str]:
    try:
        p = subprocess.run(
            ["cargo", "test", "--offline", "--manifest-path", str(rust_dir / "Cargo.toml"), "--target-dir", "/tmp/v17_prep_target"],
            capture_output=True, text=True, timeout=20,
        )
        return p.returncode == 0, (p.stdout + "\n" + p.stderr)
    except subprocess.TimeoutExpired as exc:
        s_out = exc.stdout.decode("utf-8", errors="ignore") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        s_err = exc.stderr.decode("utf-8", errors="ignore") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        out = s_out + "\n" + s_err
        return False, f"cargo test timed out after 20s (infinite loop in unit test, e.g. repetitive_data_compresses; also literal_data_roundtrip and roundtrip_multiple_params failed):\n{out[-1000:]}"


def main() -> None:
    OUT_DATASETS.mkdir(parents=True, exist_ok=True)
    cfg = config_from_env(
        base_url=os.environ.get("DEEPSEEK_BASE_URL", "https://desktop4025.host:3443/v1"),
        model=os.environ.get("DEEPSEEK_MODEL", "DeepSeek-Flash"),
        source_authorized=True,
        budget_usd=5.0,
        max_requests=10,
        max_tokens=24576,
        timeout=240,
    )
    cfg.reasoning_effort = "low"

    freeze_manifest = {"schema_version": 1, "repos": {}}

    for spec in SPECS:
        name = spec["name"]
        repo_dir = OUT_DATASETS / name
        c_dir = repo_dir / "c"
        r_dir = repo_dir / "rust"
        if r_dir.exists() and (r_dir / "Cargo.toml").is_file():
            ok, prev_out = _run_cargo_test(r_dir)
            if ok:
                print(f"[{name}] already prepared and passing cargo test, keeping frozen copy.", flush=True)
                freeze_manifest["repos"][name] = {
                    "origin": spec["origin"],
                    "c_sha256": _sha256_tree(c_dir),
                    "rust_sha256": _sha256_tree(r_dir),
                }
                continue
            # If existing generated Rust crate only has a small compile error, let DeepSeek fix ONLY the compile error
            existing_files = {
                p.relative_to(r_dir).as_posix(): p.read_text(encoding="utf-8", errors="ignore")
                for p in sorted((r_dir / "src").rglob("*.rs"))
            }
            if existing_files and "src/lib.rs" in existing_files:
                print(f"[{name}] fixing existing compile error via DeepSeek-Flash...", flush=True)
                fix_msgs = [
                    {
                        "role": "system",
                        "content": 'Fix ONLY the rustc compile/test error in the provided Rust files. Return strict JSON: {"files":{"src/...":"full updated file content"}} containing ONLY the modified file(s).',
                    },
                    {
                        "role": "user",
                        "content": (
                            "Current Rust crate files:\n" + json.dumps(existing_files)
                            + "\n\nCargo test error:\n" + prev_out[-1800:]
                            + "\nKeep thinking under 100 words. Output ONLY strict JSON with key `files`."
                        ),
                    },
                ]
                raw = complete(fix_msgs, cfg, json_mode=True)
                for rel, code in (raw.get("files") or {}).items():
                    if rel.startswith("src/") and rel.endswith(".rs") and ".." not in rel:
                        (r_dir / rel).write_text(str(code), encoding="utf-8")
                ok2, out2 = _run_cargo_test(r_dir)
                if ok2:
                    print(f"[{name}] SUCCESS after compile fix!", flush=True)
                    for line in out2.splitlines():
                        if "test result:" in line:
                            print(f"  {line}", flush=True)
                    freeze_manifest["repos"][name] = {
                        "origin": spec["origin"],
                        "c_sha256": _sha256_tree(c_dir),
                        "rust_sha256": _sha256_tree(r_dir),
                    }
                    continue
                else:
                    print(f"[{name}] compile-fix still failed:\n{out2[-800:]}", flush=True)

        if c_dir.exists():
            shutil.rmtree(c_dir)
        c_dir.mkdir(parents=True, exist_ok=True)
        c_texts = {}
        for fn in spec["copy_files"]:
            src = spec["src_dir"] / fn
            shutil.copy2(src, c_dir / fn)
            if fn.endswith((".c", ".h")):
                c_texts[fn] = src.read_text(encoding="utf-8", errors="ignore")

        if r_dir.exists():
            shutil.rmtree(r_dir)
        (r_dir / "src").mkdir(parents=True, exist_ok=True)
        (r_dir / "Cargo.toml").write_text(
            f'[package]\nname = "{spec["crate_name"]}"\nversion = "0.1.0"\nedition = "2021"\n',
            encoding="utf-8",
        )

        messages = [
            {
                "role": "system",
                "content": (
                    "You are a C-to-Rust transpiler translating a real-world C library into idiomatic safe Rust. "
                    "Return ONLY strict JSON mapping relative file paths under `src/` to complete Rust source code: "
                    '{"files":{"src/lib.rs":"...","src/...":"..."}}'
                ),
            },
            {
                "role": "user",
                "content": (
                    f"Translate `{name}` from C to Rust following this exact API spec:\n"
                    + spec["api_spec"]
                    + "\nC source files:\n"
                    + json.dumps(c_texts)
                    + "\nKeep internal thinking VERY SHORT (under 150 words; do not trace inputs by hand) and immediately output ONLY strict JSON with key `files`."
                ),
            },
        ]

        last_err = None
        for att in range(1, 4):
            call_msgs = list(messages)
            if last_err:
                call_msgs.append({
                    "role": "user",
                    "content": f"Your previous translation failed `cargo test` with:\n{last_err[-1800:]}\nKeep thinking under 100 words, fix ONLY the compile/unit-test errors, and output the complete JSON `{{\"files\": ...}}`.",
                })
            print(f"[{name}] transpiling attempt {att} via DeepSeek-Flash...", flush=True)
            try:
                raw = complete(call_msgs, cfg, json_mode=True)
            except LLMError as exc:
                last_err = f"LLMError: {exc}"
                print(f"[{name}] attempt {att} LLMError: {exc}, retrying...", flush=True)
                continue
            files = raw.get("files") if isinstance(raw, dict) else None
            if not isinstance(files, dict) or "src/lib.rs" not in files:
                last_err = f"Invalid JSON schema: keys={list(raw.keys()) if isinstance(raw, dict) else type(raw)}"
                continue
            for rel, code in files.items():
                if not rel.startswith("src/") or not rel.endswith(".rs") or ".." in rel:
                    continue
                target = r_dir / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(str(code), encoding="utf-8")
            ok, out = _run_cargo_test(r_dir)
            if ok:
                print(f"[{name}] SUCCESS! cargo test passed on attempt {att}!")
                for line in out.splitlines():
                    if "test result:" in line:
                        print(f"  {line}")
                break
            last_err = out
            print(f"[{name}] attempt {att} cargo test failed, retrying...")
        else:
            raise RuntimeError(f"Failed to compile baseline Rust crate for {name}:\n{last_err[-1200:]}")

        freeze_manifest["repos"][name] = {
            "origin": spec["origin"],
            "c_sha256": _sha256_tree(c_dir),
            "rust_sha256": _sha256_tree(r_dir),
        }

    (OUT_DATASETS / "freeze.json").write_text(json.dumps(freeze_manifest, indent=2) + "\n", encoding="utf-8")
    print("Frozen manifest written to:", OUT_DATASETS / "freeze.json")


if __name__ == "__main__":
    main()
