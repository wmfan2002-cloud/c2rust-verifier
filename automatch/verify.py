"""Compile and verify a proposed scalar correspondence against original sources.

The matcher is an untrusted proposer: its only executable effect is selecting a
source symbol and a bijection between typed parameters. All adapters below are
fixed templates. A proof establishes the selected scalar observation on the
compiled target, never that a candidate is the intended repository mapping.
"""
from __future__ import annotations

import contextvars
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import signal
from .process_env import native_environment
import subprocess
import sys
import time

_CALLEE_SUMMARIES_CTX: contextvars.ContextVar[list | None] = contextvars.ContextVar("_CALLEE_SUMMARIES_CTX", default=None)
_ADVANCED_MEMORY_CTX: contextvars.ContextVar[bool] = contextvars.ContextVar("_ADVANCED_MEMORY_CTX", default=True)
_PBT_PREFILTER_CTX: contextvars.ContextVar[bool] = contextvars.ContextVar("_PBT_PREFILTER_CTX", default=True)
_UNBOUNDED_INDUCTION_CTX: contextvars.ContextVar[bool] = contextvars.ContextVar("_UNBOUNDED_INDUCTION_CTX", default=True)
_EXPORT_VERUS_CTX: contextvars.ContextVar[bool] = contextvars.ContextVar("_EXPORT_VERUS_CTX", default=True)
_JOBS_CTX: contextvars.ContextVar[int] = contextvars.ContextVar("_JOBS_CTX", default=1)
_ADAPTIVE_TIMEOUT_CTX: contextvars.ContextVar[bool] = contextvars.ContextVar("_ADAPTIVE_TIMEOUT_CTX", default=True)


HERE = Path(__file__).resolve().parent
IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
C_TYPES = {
    "int8_t": "i8", "uint8_t": "u8", "signed char": "i8", "unsigned char": "u8",
    "int16_t": "i16", "uint16_t": "u16", "short": "i16", "short int": "i16",
    "signed short": "i16", "signed short int": "i16", "unsigned short": "u16",
    "unsigned short int": "u16", "int32_t": "i32", "uint32_t": "u32",
    "int": "i32", "signed": "i32", "signed int": "i32", "unsigned": "u32",
    "unsigned int": "u32", "int64_t": "i64", "uint64_t": "u64",
    "long long": "i64", "long long int": "i64", "signed long long": "i64",
    "signed long long int": "i64", "unsigned long long": "u64",
    "unsigned long long int": "u64",
    "__int128": "i128", "__int128_t": "i128", "int128_t": "i128",
    "unsigned __int128": "u128", "__uint128_t": "u128", "uint128_t": "u128",
    "_Bool": "bool", "bool": "bool", "double": "f64",
}
C_CANONICAL = {**{f"{s}{n}": f"{'u' if s == 'u' else ''}int{n}_t"
                 for s in ("i", "u") for n in (8, 16, 32, 64)},
               "i128": "__int128_t", "u128": "__uint128_t",
               "bool": "_Bool", "f64": "double"}
RUST_TYPES = set(C_CANONICAL)
SCOPE = ("Equality of the selected scalar return observation for all inputs in the "
         "compiled C-defined domain, under the exact typed argument bijection; compiled target only")
EXCLUDES = ["whole-program equivalence", "proof that a candidate is the intended code correspondence",
            "coverage-region discharge", "heap or global-state equivalence", "I/O traces",
            "floating exception flags and traps", "independent proof-certificate checking"]


def _write(path: Path, value):
    path.write_text(json.dumps(value, indent=2, allow_nan=False) + "\n")


def _hash(path: Path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _tree_hashes(root: Path):
    """Track project source/build inputs; system headers remain trusted inputs."""
    return {str(p.relative_to(root)): _hash(p) for p in sorted(root.rglob("*"))
            if p.is_file() and not any(x in {"target", ".git", "__pycache__"} for x in p.relative_to(root).parts)
            and (p.suffix in {".c", ".h", ".rs", ".toml", ".inc"} or p.name in {"Cargo.lock","compile_commands.json"})}


def _scalar_type(value: str, language: str):
    if not isinstance(value, str):
        raise ValueError("missing scalar type")
    value = " ".join(value.split())
    if language == "C":
        # Top-level qualifiers do not change value parameter/return types.
        value = re.sub(r"\b(?:const|volatile)\b", "", value)
        value = " ".join(value.split())
        result = C_TYPES.get(value)
    else:
        result = (("u" if value == "usize" else "i") + str(ctypes.sizeof(ctypes.c_void_p)*8)) if value in {"usize", "isize"} else (value if value in RUST_TYPES else None)
    if result is None:
        raise ValueError(f"unsupported or target-dependent {language} scalar type: {value!r}")
    return result


def _c_type(nominal, desugared=""):
    try:
        return _scalar_type(nominal, "C")
    except ValueError:
        if not desugared:
            raise
        # Clang supplies alias desugaring. Compiler assertions in the adapter
        # independently validate width, kind and signedness on the actual target.
        host_long = {"long": "i", "long int": "i", "unsigned long": "u", "unsigned long int": "u"}
        if desugared in host_long:
            return host_long[desugared] + str(ctypes.sizeof(ctypes.c_long)*8)
        return _scalar_type(desugared, "C")


def scalar_input_support(fn):
    """Scheduling hint only; the actual adapter, IR and contract still need checking."""
    try:
        for p in fn.get('params', []):
            _c_type(p.get('type'),p.get('desugared_type',''))
        output=_c_type(fn.get('return_type','').split('(',1)[0].strip(),fn.get('return_desugared_type',''))
        if output=='f64':raise ValueError('floating outputs require an explicit observation policy')
        return {'eligible':True,'scope':'signature only; no behavior or correspondence established'}
    except (ValueError,TypeError,AttributeError) as exc:
        return {'eligible':False,'reason':str(exc)}


def _signature(c_fn, r_fn, mapping, *, crate_context=False):
    for language, fn in (("C", c_fn), ("Rust", r_fn)):
        if not isinstance(fn, dict) or not IDENTIFIER.fullmatch(str(fn.get("name", ""))):
            raise ValueError(f"{language} symbol must be a plain identifier")
        if fn.get("receiver") or fn.get("is_method"):
            raise ValueError("methods and receivers require a state relation and are unsupported")
        if language == "Rust" and any(re.search(r"\bcfg(?:_attr)?\b", str(attr))
                                      for attr in fn.get("attributes", [])):
            raise ValueError("conditional Rust definitions require compiler-resolved source identity")
        qualified = fn.get("qualified_name")
        allowed_qualified = {fn["name"]}
        if language == "C":
            # Static C definitions use file-qualified inventory IDs, but are
            # still ordinary local symbols in their included translation unit.
            allowed_qualified.add(str(fn.get("file", "")) + "::" + fn["name"])
        if language == "Rust" and crate_context and fn.get("scope_kinds") and all(k == "mod" for k in fn["scope_kinds"]):
            if qualified and all(IDENTIFIER.fullmatch(x) for x in qualified.split("::")):
                allowed_qualified.add(qualified)
        if qualified and qualified not in allowed_qualified:
            raise ValueError("nested or qualified symbols require a module-aware adapter")
    c_params, r_params = c_fn.get("params"), r_fn.get("params")
    if not isinstance(c_params, list) or not isinstance(r_params, list):
        raise ValueError("both parameter inventories are required")
    for language, params in (("C", c_params), ("Rust", r_params)):
        names = [p.get("name") for p in params if isinstance(p, dict)]
        if len(names) != len(params) or any(not isinstance(n, str) or not IDENTIFIER.fullmatch(n)
                                         or n == "self" for n in names) or len(set(names)) != len(names):
            raise ValueError(f"{language} parameter names must be unique plain identifiers")
    if not isinstance(mapping, list) or len(mapping) != len(c_params) or len(mapping) != len(r_params):
        raise ValueError("argument mapping must be a complete bijection")
    if any(not isinstance(p, dict) or set(p) - {"c_arg", "rust_arg"} for p in mapping):
        raise ValueError("argument mapping allows only c_arg and rust_arg identifiers")
    c_names = [p["name"] for p in c_params]
    r_names = [p["name"] for p in r_params]
    if sorted(p.get("c_arg", "") for p in mapping) != sorted(c_names) or sorted(
            p.get("rust_arg", "") for p in mapping) != sorted(r_names):
        raise ValueError("argument mapping must cover each parameter exactly once")
    c_types = [_c_type(p.get("type"), p.get("desugared_type", "")) for p in c_params]
    r_types = [_scalar_type(p.get("type"), "Rust") for p in r_params]
    r_to_c = {p["rust_arg"]: c_names.index(p["c_arg"]) for p in mapping}
    for index, name in enumerate(r_names):
        if r_types[index] != c_types[r_to_c[name]]:
            raise ValueError("argument mapping must preserve width, signedness, and scalar kind")
    c_return = c_fn.get("return_type", "")
    if not isinstance(c_return, str):
        raise ValueError("missing C return type")
    # Clang's inventory stores the complete function type, e.g. uint64_t (uint64_t).
    if "(" in c_return:
        c_return = c_return.split("(", 1)[0].strip()
    output = _c_type(c_return, c_fn.get("return_desugared_type", ""))
    rust_output = _scalar_type(r_fn.get("return_type"), "Rust")
    if output == "f64" or rust_output == "f64":
        raise ValueError("floating outputs require an explicit observation policy")
    if output != rust_output:
        raise ValueError("return types must preserve width, signedness, and scalar kind")
    return c_types, r_types, output, [r_to_c[name] for name in r_names]


def _source(root: Path, fn: dict):
    value = fn.get("file")
    if not isinstance(value, str):
        raise ValueError("source path is required")
    path = (root / value).resolve()
    if not path.is_relative_to(root) or not path.is_file():
        raise ValueError("source must be an existing file within the selected project root")
    return path


def _adapters(c_fn, r_fn, c_path, r_path, c_types, r_types, output, permutation):
    args = [f"arg{i}" for i in range(len(c_types))]
    c_input = [C_CANONICAL[t] for t in c_types]
    nominal_inputs = [p["type"] for p in c_fn['params']]
    nominal_output = c_fn['return_type'].split('(',1)[0].strip()
    for nominal in nominal_inputs + [nominal_output]:
        if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_ ]*",nominal):
            raise ValueError('unsupported nominal C scalar spelling')
    c_signature = ", ".join(nominal_inputs) or "void"
    c = "#include <stdint.h>\n#include <stdbool.h>\n#include " + json.dumps(str(c_path)) + "\n"
    c += (f"_Static_assert(__builtin_types_compatible_p(__typeof__(&{c_fn['name']}), "
          f"{nominal_output} (*)({c_signature})), \"C signature differs from inventory\");\n")
    for nominal, ty in zip(nominal_inputs + [nominal_output], c_types + [output]):
        c += f'_Static_assert(sizeof({nominal}) == sizeof({C_CANONICAL[ty]}), "alias width mismatch");\n'
        if ty in {"bool", "f64"}:
            c += f'_Static_assert(__builtin_types_compatible_p({nominal}, {C_CANONICAL[ty]}), "scalar kind mismatch");\n'
        else:
            c += f'_Static_assert(__builtin_classify_type(({nominal})0) == 1 && !__builtin_types_compatible_p({nominal}, _Bool), "integer kind mismatch");\n'
            comparison = '<' if ty.startswith('i') else '>'
            c += f'_Static_assert((({nominal})-1) {comparison} 0, "alias signedness mismatch");\n'
    for ty in set(c_types + [output]) - {"bool", "f64"}:
        c += f'_Static_assert(sizeof({C_CANONICAL[ty]}) * __CHAR_BIT__ == {ty[1:]}, "integer width mismatch");\n'
    params = ", ".join(f"{t} {a}" for t, a in zip(c_input, args)) or "void"
    c += f"{C_CANONICAL[output]} automatch_entry({params}) {{ return {c_fn['name']}({', '.join(args)}); }}\n"
    # The bridge is inside the original module, making its private free functions
    # callable without changing the source or cloning any algorithm body.
    r = "mod original {\ninclude!(" + json.dumps(str(r_path)) + ");\n"
    rparams = ", ".join(f"{a}: {t}" for a, t in zip(args, c_types))
    r += f"#[no_mangle]\npub extern \"C\" fn automatch_entry({rparams}) -> {output} {{\n"
    r += f"let target: fn({', '.join(p['type'] for p in r_fn['params'])}) -> {r_fn['return_type']} = {r_fn['name']};\n"
    for nominal, ty in zip([p['type'] for p in r_fn['params']] + [r_fn['return_type']], r_types + [output]):
        if nominal in {'usize','isize'}:
            r += f'const _: () = assert!(core::mem::size_of::<{nominal}>() * 8 == {ty[1:]});\n'
    arguments = [args[i] + (f" as {p['type']}" if p['type'] in {'usize','isize'} else '') for i,p in zip(permutation,r_fn['params'])]
    cast = f" as {output}" if r_fn['return_type'] in {'usize','isize'} else ''
    r += "target(" + ", ".join(arguments) + ")" + cast + "\n}\n}\n"
    return c, r


def _execute(argv, remaining, log, *, cwd=None):
    started = time.monotonic()
    row = {"command": list(map(str, argv)), "returncode": None, "log": str(log)}
    try:
        if remaining <= 0:
            raise subprocess.TimeoutExpired(argv, 0)
        with log.open("wb") as stream:
            process = subprocess.Popen(argv, env=native_environment(), stdout=stream, stderr=subprocess.STDOUT, cwd=cwd,
                                       start_new_session=(os.name == "posix"))
            try:
                row["returncode"] = process.wait(timeout=remaining)
            except BaseException:
                try:
                    if os.name == "posix":
                        os.killpg(process.pid, signal.SIGKILL)
                    else:
                        process.kill()
                except ProcessLookupError:
                    pass
                process.wait()
                raise
    except subprocess.TimeoutExpired:
        row["reason"] = "total candidate verification timeout"
    except OSError as exc:
        row["reason"] = str(exc)
    row["seconds"] = round(time.monotonic() - started, 3)
    return row


def verify_pair(c_fn: dict, r_fn: dict, mapping: list[dict], c_root: Path,
                rust_root: Path, out: Path, timeout_s=30, *, c_flags=None, crate_config=None, contract=None, _buffer_obligation=None, _memory_obligation=None, _record_obligation=None, _record_return_obligation=None, _char_obligation=None, _finite_obligation=None, _state_obligation=None, _heap_graph_obligation=None, _string_obligation=None, _ownership_obligation=None, _io_obligation=None, _composite_obligation=None, scalar_loop_bound=16, callee_summaries=None) -> dict:
    """Verify one untrusted candidate with compiler-checked generated adapters.

    Set AUTOMATCH_SOLVER_PYTHON to a Python interpreter containing cvc5 if it is
    not installed in the calling interpreter. No package is installed implicitly.
    Every failed/refused stage returns UNKNOWN and preserves inspectable logs.
    """
    active_summaries = callee_summaries if callee_summaries is not None else _CALLEE_SUMMARIES_CTX.get()
    token = _CALLEE_SUMMARIES_CTX.set(active_summaries)
    try:
        return _verify_pair_impl(
            c_fn, r_fn, mapping, c_root, rust_root, out, timeout_s,
            c_flags=c_flags, crate_config=crate_config, contract=contract,
            _buffer_obligation=_buffer_obligation, _memory_obligation=_memory_obligation,
            _record_obligation=_record_obligation, _record_return_obligation=_record_return_obligation,
            _char_obligation=_char_obligation, _finite_obligation=_finite_obligation,
            _state_obligation=_state_obligation, _heap_graph_obligation=_heap_graph_obligation,
            _string_obligation=_string_obligation,
            _ownership_obligation=_ownership_obligation,
            _io_obligation=_io_obligation,
            _composite_obligation=_composite_obligation,
            scalar_loop_bound=scalar_loop_bound,
            callee_summaries=active_summaries,
        )
    finally:
        _CALLEE_SUMMARIES_CTX.reset(token)


def _verify_pair_impl(c_fn: dict, r_fn: dict, mapping: list[dict], c_root: Path,
                rust_root: Path, out: Path, timeout_s=30, *, c_flags=None, crate_config=None, contract=None, _buffer_obligation=None, _memory_obligation=None, _record_obligation=None, _record_return_obligation=None, _char_obligation=None, _finite_obligation=None, _state_obligation=None, _heap_graph_obligation=None, _string_obligation=None, _ownership_obligation=None, _io_obligation=None, _composite_obligation=None, scalar_loop_bound=16, callee_summaries=None) -> dict:
    if isinstance(mapping,dict) and mapping.get('kind')=='relational_family':
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract overrides inferred family'}
        from .family_proof import verify
        return verify(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind') in ('inductive_heap','region_view'):
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be replaced by a heap induction'}
        from .inductive_heap import verify as induct
        return induct(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='borrowed_heap':
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be replaced by a heap footprint'}
        from .borrowed_heap import verify as verify_footprint
        return verify_footprint(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='composite_contract' and _composite_obligation is None:
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be replaced by composite contract inference'}
        from .composite_contracts import verify as verify_composite
        return verify_composite(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='bounded_ownership' and _ownership_obligation is None:
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be replaced by ownership inference'}
        from .ownership_contracts import verify as verify_ownership
        return verify_ownership(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config,jobs=_JOBS_CTX.get())
    if isinstance(mapping,dict) and mapping.get('kind')=='bounded_stream_io' and _io_obligation is None:
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be replaced by stream I/O inference'}
        from .io_contracts import verify as verify_stream_io
        return verify_stream_io(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config,jobs=_JOBS_CTX.get())
    if isinstance(mapping,dict) and mapping.get('kind')=='bounded_c_string_slice' and _string_obligation is None:
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be replaced by string/slice inference'}
        from .string_contracts import verify as verify_string_slice
        return verify_string_slice(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='bounded_heap_graph' and _heap_graph_obligation is None:
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be replaced by heap-graph inference'}
        from .heap_graph import verify as verify_heap_graph
        return verify_heap_graph(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='logical_state' and _state_obligation is None:
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be replaced by state inference'}
        from .state_records import verify as verify_state
        return verify_state(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='finite_interface' and _finite_obligation is None and _state_obligation is None:
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be silently replaced by finite-interface inference'}
        from .finite_contracts import verify as verify_finite
        return verify_finite(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='record_return' and _record_return_obligation is None:
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be silently replaced by record-return inference'}
        from .record_returns import verify as verify_record_return
        return verify_record_return(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='plain_char_bits' and _char_obligation is None and _finite_obligation is None and _state_obligation is None:
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be silently replaced by plain-char bitpattern inference'}
        from .char_contracts import verify as verify_char
        return verify_char(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='flat_record' and _record_obligation is None:
        if contract is not None:return {'status':'UNKNOWN','reason':'explicit contract cannot be silently replaced by record inference'}
        from .records import verify as verify_record
        return verify_record(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='bounded_memory' and _memory_obligation is None:
        if contract is not None:
            return {'status':'UNKNOWN','reason':'explicit contract cannot be silently replaced by memory inference'}
        from .memory import verify as verify_memory
        return verify_memory(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    if isinstance(mapping,dict) and mapping.get('kind')=='readonly_byte_buffer' and _buffer_obligation is None:
        if contract is not None:
            return {'status':'UNKNOWN','reason':'explicit contract cannot be silently replaced by buffer inference'}
        from .buffer import verify as verify_buffer
        return verify_buffer(c_fn,r_fn,mapping,c_root,rust_root,out,timeout_s,c_flags,crate_config)
    result = {"status": "UNKNOWN", "backend": "original-source-scalar-llvm-smt",
              "scope": SCOPE, "excludes": EXCLUDES, "coverage_discharged": False,
              "candidate": {"c": c_fn, "rust": r_fn, "argument_mapping": mapping}}
    out = Path(out).resolve()
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        result["reason"] = "output directory is nonempty; stale evidence is refused"
        return result
    out.mkdir(parents=True, exist_ok=True)
    commands = []
    started = time.monotonic()
    deadline = started + max(0.0, float(timeout_s))
    roots = {"c": Path(c_root).resolve(), "rust": Path(rust_root).resolve()}
    initial = None
    memory_spec = None
    try:
        from .contracts import validate
        _is_special_obligation = any(x is not None for x in (
            _composite_obligation, _ownership_obligation, _io_obligation, _string_obligation, _heap_graph_obligation,
            _state_obligation, _finite_obligation, _record_return_obligation, _char_obligation,
            _record_obligation, _memory_obligation, _buffer_obligation,
        ))
        if _composite_obligation is not None:
            from .composite_contracts import contract as comp_contract
            result['observation_contract'] = comp_contract(mapping)
            result['scope'] = f"Bounded composite {mapping['family']} equivalence on topology {_composite_obligation['topology']['label']}"
            result['backend'] = f"composite-{mapping['family']}-llvm-smt"
        elif _ownership_obligation is not None:
            from .ownership_contracts import contract as own_contract
            result['observation_contract'] = own_contract(mapping)
            result['scope'] = f"Bounded heap ownership ({mapping['ownership_mode']}) on topology {_ownership_obligation['topology']['label']}"
            result['backend'] = 'bounded-ownership-llvm-smt'
        elif _io_obligation is not None:
            from .io_contracts import contract as io_contract
            result['observation_contract'] = io_contract(mapping)
            result['scope'] = f"Deterministic bounded stream I/O ({mapping['io_mode']}) on topology {_io_obligation['topology']['label']}"
            result['backend'] = 'bounded-stream-io-llvm-smt'
        elif _string_obligation is not None:
            from .string_contracts import contract as str_contract
            result['observation_contract']=str_contract(mapping)
            result['scope']=f"Bounded C-string/byte-slice equivalence on topology {_string_obligation['topology']['label']}"
            result['backend']='bounded-c-string-slice-llvm-smt'
        elif _heap_graph_obligation is not None:
            from .heap_graph import contract as hg_contract
            result['observation_contract']=hg_contract(mapping)
            result['scope']=f"Bounded {mapping['graph_kind']} heap-graph equivalence on topology {_heap_graph_obligation['topology']['label']}"
            result['backend']='bounded-heap-graph-llvm-smt'
        elif _state_obligation is not None:
            from .state_records import contract as state_contract
            result['observation_contract']=state_contract(mapping)
            result['scope']='All logical record input/final-state fields and integer/Boolean return; exact recorded disjoint-state relation'
            result['backend']='logical-state-llvm-smt'
        elif _finite_obligation is not None:
            from .finite_contracts import contract as finite_contract
            result['observation_contract']=finite_contract(mapping)
            result['scope']='Return payload and outcome tag over the explicit finite interface domain; caller satisfaction unproved'
            result['backend']='finite-interface-llvm-smt'
        elif _record_return_obligation is not None:
            from .record_returns import contract as record_return_contract
            result['observation_contract']=record_return_contract(mapping)
            result['scope']='All named logical return-record fields; integer and canonical boolean values; no layout or padding equality; compiled host only'
            result['backend']='logical-record-return-llvm-smt'
        elif _char_obligation is not None:
            from .char_contracts import contract as char_contract
            result['observation_contract']=char_contract(mapping)
            result['scope']='Scalar return equality under explicit plain-C-char byte-pattern relations; every 8-bit pattern; actual C signedness retained by compilation'
            result['backend']='plain-char-bitpattern-llvm-smt'
        elif _record_obligation is not None:
            from .records import contract as record_contract
            result['observation_contract']=record_contract(mapping)
            result['scope']='Return and final logical flat-record fields; all declared integer field values; source representation observations refused; compiled host only'
            result['backend']='logical-flat-record-llvm-smt'
        elif _memory_obligation is not None:
            from .memory import contract as memory_contract, lengths as memory_lengths
            if _memory_obligation['extents'] not in list(memory_lengths(mapping)): raise ValueError('invalid memory extent obligation')
            result['observation_contract']=memory_contract(mapping)
            result['scope']='Bounded return and final memory equality; access/arithmetic safety and termination; compiled host only'
            result['backend']='fixed-extent-memory-llvm-smt'
        elif _buffer_obligation is None:
            result["observation_contract"] = validate(contract,scalar_loop_bound)
        else:
            from .buffer import contract as buffer_contract
            result["observation_contract"]=buffer_contract(mapping)
            result['scope']='Bounded read-only byte-buffer return equality and access safety; compiled host only'
            result['backend']='fixed-length-readonly-buffer-llvm-smt'
            if type(_buffer_obligation['length'])!=int or not 0<=_buffer_obligation['length']<=mapping['max_length']:
                raise ValueError('invalid buffer obligation length')
        flags = list(c_fn.get("compile_flags",[])) + ([] if c_flags is None else c_flags)
        if not isinstance(flags, list) or any(not isinstance(flag, str) or "\0" in flag for flag in flags):
            raise ValueError("c_flags must be a list of strings")
        result["build_configuration"] = {"c_flags": flags, "rust_edition": "2021"}
        use_crate = crate_config is not None or (roots["rust"] / "Cargo.toml").is_file()
        if _composite_obligation is not None:
            from .composite_contracts import plan as comp_plan, adapters as comp_adapters
            comp_plan(c_fn, r_fn, mapping, use_crate)
            c_path_tmp, r_path_tmp = _source(roots["c"], c_fn), _source(roots["rust"], r_fn)
            _ct_pre, _rt_pre, _ms_pre = comp_adapters(c_fn, r_fn, c_path_tmp, r_path_tmp, mapping, _composite_obligation['topology'], use_crate)
            c_types = list(_ms_pre['inputs']); r_types = list(_ms_pre['inputs']); output = _ms_pre['output']; permutation = list(range(len(c_types)))
        elif _ownership_obligation is not None:
            from .ownership_contracts import plan as own_plan, adapters as own_adapters
            own_plan(c_fn, r_fn, mapping, use_crate)
            c_path_tmp, r_path_tmp = _source(roots["c"], c_fn), _source(roots["rust"], r_fn)
            _ct_pre, _rt_pre, _ms_pre = own_adapters(c_fn, r_fn, c_path_tmp, r_path_tmp, mapping, _ownership_obligation['topology'], use_crate)
            c_types = list(_ms_pre['inputs']); r_types = list(_ms_pre['inputs']); output = _ms_pre['output']; permutation = list(range(len(c_types)))
        elif _io_obligation is not None:
            from .io_contracts import plan as io_plan, adapters as io_adapters
            io_plan(c_fn, r_fn, mapping, use_crate)
            c_path_tmp, r_path_tmp = _source(roots["c"], c_fn), _source(roots["rust"], r_fn)
            _ct_pre, _rt_pre, _ms_pre = io_adapters(c_fn, r_fn, c_path_tmp, r_path_tmp, mapping, _io_obligation['topology'], use_crate)
            c_types = list(_ms_pre['inputs']); r_types = list(_ms_pre['inputs']); output = _ms_pre['output']; permutation = list(range(len(c_types)))
        elif _string_obligation is not None:
            from .string_contracts import plan as str_plan
            plan=str_plan(c_fn,r_fn,mapping,use_crate)
            c_types=['ptr']*plan['ptr_count']+plan['c_types'];r_types=['ptr']*plan['ptr_count']+plan['r_types'];output=plan['output'];permutation=plan['permutation']
        elif _heap_graph_obligation is not None:
            from .heap_graph import plan as hg_plan
            plan=hg_plan(c_fn,r_fn,mapping,use_crate)
            c_types=['ptr']+plan['c_types'];r_types=['ptr']+plan['r_types'];output=plan['output'];permutation=plan['permutation']
        elif _state_obligation is not None:
            from .state_records import plan as state_plan
            plan=state_plan(c_fn,r_fn,mapping,use_crate)
            c_types=['ptr']+plan['c_types'];r_types=['ptr']+plan['r_types'];output=plan['output'];permutation=plan['permutation']
        elif _finite_obligation is not None:
            c_types=[x['canonical'] for x in mapping['inputs']];r_types=list(c_types);output='u64';permutation=list(range(len(c_types)))
        elif _record_return_obligation is not None:
            from .record_returns import plan as record_return_plan
            plan=record_return_plan(c_fn,r_fn,mapping,use_crate)
            c_types=['ptr']+plan['c_types'];r_types=['ptr']+plan['r_types'];output=plan['output'];permutation=plan['permutation']
        elif _char_obligation is not None:
            from .char_contracts import plan as char_plan
            plan=char_plan(c_fn,r_fn,mapping,use_crate)
            c_types=plan['c_types'];r_types=plan['r_types'];output=plan['output'];permutation=plan['permutation']
        elif _record_obligation is not None:
            from .records import plan as record_plan
            plan=record_plan(c_fn,r_fn,mapping,use_crate)
            c_types=['ptr']+plan['c_types'];r_types=['ptr']+plan['r_types'];output=plan['output'];permutation=plan['permutation']
        elif _memory_obligation is not None:
            from .memory import plan as memory_plan
            plan=memory_plan(c_fn,r_fn,mapping,use_crate)
            c_types=['ptr']*len(mapping['buffers'])+plan['c_types'];r_types=['ptr']*len(mapping['buffers'])+plan['r_types'];output=plan['output'];permutation=plan['permutation']
        elif _buffer_obligation is None:
            c_types, r_types, output, permutation = _signature(c_fn, r_fn, mapping, crate_context=use_crate)
        else:
            from .buffer import plan as buffer_plan
            plan=buffer_plan(c_fn,r_fn,mapping,use_crate)
            c_types=['ptr']+plan['c_types'];r_types=['ptr']+plan['r_types'];output=plan['output'];permutation=plan['permutation']
        if not _is_special_obligation:
            from .contracts import bind_ranges
            bind_ranges(result['observation_contract'],c_types)
        c_path, r_path = _source(roots["c"], c_fn), _source(roots["rust"], r_fn)
        for language, fn, path in (("C", c_fn, c_path), ("Rust", r_fn, r_path)):
            inventory_hash = fn.get("source_sha256")
            if inventory_hash and inventory_hash != _hash(path):
                raise ValueError(language + " source inventory is stale: source_sha256 differs")
        initial = {language: _tree_hashes(root) for language, root in roots.items()}
        if result['observation_contract'].get('schema_version')==2 and not _is_special_obligation:
            result['scope']='Scalar return equivalence within the explicit integer input ranges; all-input operation safety; compiled host only'
        result["contract"] = {"inputs_in_c_parameter_order": c_types, "output": output,
                              "rust_argument_indices": permutation, "domain": "all C-defined inputs"}
        if not _is_special_obligation and result['observation_contract']['inputs']!='all_c_defined':result['contract']['domain']='recorded integer input ranges'
        _write(out / "source-sha256.json", initial)
        if _composite_obligation is not None:
            from .composite_contracts import adapters as comp_adapters
            c_text, r_text, memory_spec = comp_adapters(c_fn, r_fn, c_path, r_path, mapping, _composite_obligation['topology'], use_crate)
            result['contract']['domain'] = f"all bounded composite {mapping['family']} values under topology {_composite_obligation['topology']['label']}"
            result['contract']['allocations'] = memory_spec['allocations']
            if 'pointer_map' in memory_spec: result['contract']['pointer_map'] = memory_spec['pointer_map']
            if 'byte_constraints' in memory_spec: result['contract']['byte_constraints'] = memory_spec['byte_constraints']
        elif _ownership_obligation is not None:
            from .ownership_contracts import adapters as own_adapters
            c_text, r_text, memory_spec = own_adapters(c_fn, r_fn, c_path, r_path, mapping, _ownership_obligation['topology'], use_crate)
            result['contract']['domain'] = f"all bounded ownership values under topology {_ownership_obligation['topology']['label']} (zero heap leaks)"
            result['contract']['allocations'] = memory_spec['allocations']
            result['contract']['check_no_heap_leak'] = True
        elif _io_obligation is not None:
            from .io_contracts import adapters as io_adapters
            c_text, r_text, memory_spec = io_adapters(c_fn, r_fn, c_path, r_path, mapping, _io_obligation['topology'], use_crate)
            result['contract']['domain'] = f"all deterministic stream I/O bytes & cursor positions under topology {_io_obligation['topology']['label']}"
            result['contract']['allocations'] = memory_spec['allocations']
            result['contract']['pointer_map'] = memory_spec['pointer_map']
        elif _string_obligation is not None:
            from .string_contracts import adapters as str_adapters
            c_text,r_text,memory_spec=str_adapters(c_fn,r_fn,c_path,r_path,mapping,_string_obligation['topology'],use_crate)
            result['contract']['domain']=f"all C-string/byte-slice values under topology {_string_obligation['topology']['label']}"
            result['contract']['allocations']=memory_spec['allocations']
            if 'pointer_map' in memory_spec:result['contract']['pointer_map']=memory_spec['pointer_map']
            if 'byte_constraints' in memory_spec:result['contract']['byte_constraints']=memory_spec['byte_constraints']
        elif _heap_graph_obligation is not None:
            from .heap_graph import adapters as hg_adapters
            c_text,r_text,memory_spec=hg_adapters(c_fn,r_fn,c_path,r_path,mapping,_heap_graph_obligation['topology'],use_crate)
            result['contract']['domain']=f"all initialized bounded heap-graph values under topology {_heap_graph_obligation['topology']['label']}"
            result['contract']['allocations']=memory_spec['allocations']
        elif _state_obligation is not None:
            from .state_records import adapters as state_adapters
            c_text,r_text,memory_spec=state_adapters(c_fn,r_fn,c_path,r_path,mapping,use_crate)
            result['contract']['domain']='all initialized logical field/scalar values of nonnull disjoint records; no implicit range restriction'
            result['contract']['allocations']=memory_spec['allocations']
        elif _finite_obligation is not None:
            from .finite_contracts import adapters as finite_adapters
            c_text,r_text,finite_external,_=finite_adapters(c_fn,r_fn,c_path,r_path,mapping)
            result['contract']['domain']=mapping['domain_policy']
        elif _record_return_obligation is not None:
            from .record_returns import adapters as record_return_adapters
            c_text,r_text,memory_spec=record_return_adapters(c_fn,r_fn,c_path,r_path,mapping,use_crate)
            result['contract']['domain']='all declared scalar inputs; every named logical field of the returned records is observed'
            result['contract']['allocations']=memory_spec['allocations']
        elif _char_obligation is not None:
            from .char_contracts import adapters as char_adapters
            c_text,r_text=char_adapters(c_fn,r_fn,c_path,r_path,mapping,use_crate)
            result['contract']['domain']='all plain-char input byte patterns and all other declared scalar values'
        elif _record_obligation is not None:
            from .records import adapters as record_adapters
            c_text,r_text,memory_spec=record_adapters(c_fn,r_fn,c_path,r_path,mapping,use_crate)
            result['contract']['domain']='all logical integer field and scalar values'
            result['contract']['allocations']=memory_spec['allocations']
        elif _memory_obligation is not None:
            from .memory import adapters as memory_adapters
            c_text,r_text,memory_spec=memory_adapters(c_fn,r_fn,c_path,r_path,mapping,_memory_obligation['extents'],use_crate,topology=_memory_obligation.get('topology'))
            result['contract']['domain']='all initialized memory and scalar values for the recorded extents and pointer topology'
            result['contract']['allocations']=memory_spec['allocations']
            if 'pointer_map' in memory_spec:result['contract']['pointer_map']=memory_spec['pointer_map']
        elif _buffer_obligation is None:
            c_text, r_text = _adapters(c_fn, r_fn, c_path, r_path, c_types, r_types, output, permutation)
        else:
            from .buffer import adapters as buffer_adapters
            c_text,r_text,_=buffer_adapters(c_fn,r_fn,c_path,r_path,mapping,_buffer_obligation['length'],use_crate)
            result['contract']['domain']='all byte/scalar values for the recorded fixed buffer length'
            result['contract']['buffer_length']=_buffer_obligation['length']
        (out / "adapter.c").write_text(c_text)
        (out / "adapter.rs").write_text(r_text)
        use_crate = crate_config is not None or (roots["rust"] / "Cargo.toml").is_file()
        clang, rustc = shutil.which("clang"), shutil.which("rustc")
        if not clang or not rustc:
            raise ValueError("clang and rustc are required")
        result["build_configuration"]["c_dialect"] = "Explicit source flags preserved; compiler default when no -std is supplied, matching extraction."
        result["build_configuration"]["c_native_exports"] = "automatch_entry only; linker removes unreachable sections; unresolved reachable symbols remain errors"
        result["toolchains"] = {}
        for tool, path in (("clang", clang), ("rustc", rustc)):
            log = out / (tool + "-version.log")
            row = _execute([path, "--version"], deadline - time.monotonic(), log)
            commands.append(row)
            _write(out / "commands.json", commands)
            if row["returncode"] != 0:
                raise ValueError("toolchain version query failed or timed out: " + tool)
            result["toolchains"][tool] = {"path": path, "version": log.read_text()}
        if sys.platform == "darwin":
            shared, extension = ["-dynamiclib", "-Wl,-dead_strip", "-Wl,-exported_symbol,_automatch_entry"], ".dylib"
        elif sys.platform.startswith("linux"):
            (out / "c-exports.map").write_text("{ global: automatch_entry; local: *; };\n")
            shared, extension = ["-shared", "-fPIC", "-Wl,--gc-sections", "-Wl,--no-undefined", "-Wl,--version-script=" + str(out / "c-exports.map")], ".so"
        else:
            raise ValueError("native replay currently supports macOS and Linux")
        cc = [clang, *flags, "-O2", "-fno-vectorize", "-fno-slp-vectorize",
              "-I", str(roots["c"]), "-I", str(c_path.parent)]
        if _ADVANCED_MEMORY_CTX.get() or (memory_spec and memory_spec.get("check_no_heap_leak")):
            # Prevent clang dead-allocation / builtin heap elision from silently erasing
            # double-free, use-after-free, uninitialized heap reads, or leaked malloc() calls.
            cc.extend(["-fno-builtin-malloc", "-fno-builtin-calloc", "-fno-builtin-free", "-fno-builtin-realloc"])
        if _composite_obligation is not None and mapping.get('family') in ('array_count','bulk_state','decimal_tokens'):
            cc.extend(['-mllvm','-inline-threshold=2500','-mllvm','-unroll-threshold=4096'])
        if _composite_obligation is not None and mapping.get('family') in ('owned_bytes','view_state','tree_views'):
            # The generated dylib exports just the bridge. Bind lifecycle helpers
            # to this translation unit for the IR and native builds alike.
            cc.extend(['-fvisibility=hidden','-mllvm','-inline-threshold=2000'])
        if _composite_obligation is not None and mapping.get('family')=='enum_context':
            # Specialize the declared context through inlined helper calls.
            cc.extend(['-mllvm','-inline-threshold=10000'])
        rc = [rustc, "--edition=2021", "--crate-name=automatch_candidate", "-C", "opt-level=3",
              "-C", "no-vectorize-loops", "-C", "no-vectorize-slp"]
        build = [
            (cc + ["-S", "-emit-llvm", str(out / "adapter.c"), "-o", str(out / "c.ll")], "c-ir"),
            (rc + ["--crate-type=lib", "--emit=llvm-ir", str(out / "adapter.rs"), "-o", str(out / "rust.ll")], "rust-ir"),
            (cc + ["-ffunction-sections", "-fdata-sections"] + shared + [str(out / "adapter.c"), "-o", str(out / ("c" + extension))], "c-native"),
            (rc + ["--crate-type=cdylib", str(out / "adapter.rs"), "-o", str(out / ("rust" + extension))], "rust-native"),
        ]
        if c_fn.get('link_units'):
            from .link_c import build as build_linked_c
            link_flags = ([] if c_flags is None else list(c_flags)) + (["-fno-builtin-malloc", "-fno-builtin-calloc", "-fno-builtin-free", "-fno-builtin-realloc"] if (_ADVANCED_MEMORY_CTX.get() or (memory_spec and memory_spec.get("check_no_heap_leak"))) else [])
            result['build_configuration']['c_link']=build_linked_c(roots['c'],c_fn,out,clang,link_flags,_execute,deadline,shared,extension)
            build=[(argv,label) for argv,label in build if not label.startswith('c-')]
        if use_crate:
            build = [(argv, label) for argv, label in build if not label.startswith("rust-")]
        for argv, label in build:
            row = _execute(argv, deadline - time.monotonic(), out / (label + ".log"))
            commands.append(row)
            _write(out / "commands.json", commands)
            if row["returncode"] != 0:
                if label=="c-native" and c_fn.get('auto_link',True) and not c_fn.get('link_units') and 'timeout' not in row.get('reason',''):
                    from .auto_link import recover
                    result['build_configuration']['c_link']=recover(roots['c'],c_fn,out,clang,[] if c_flags is None else c_flags,_execute,deadline,shared,extension,out/(label+'.log'))
                else:
                    raise ValueError(("build timeout at " if "timeout" in row.get("reason", "") else "build failed at ") + label)
        if use_crate:
            from .crate import build as build_crate
            bridge = r_text.split("#[no_mangle]", 1)[1].rsplit("}", 1)[0]
            bridge = "#[unsafe(no_mangle)]" + bridge
            if (_state_obligation is not None or _heap_graph_obligation is not None or
                    (_composite_obligation is not None and memory_spec.get('external'))):
                from .external_crate import build as external_build
                bridge_fn={**r_fn,'receiver':None,'is_method':False}
                result['build_configuration']['cargo']=external_build(roots['rust'],bridge_fn,memory_spec['external'],out,_execute,deadline,crate_config or {})
            elif _finite_obligation is not None:
                from .external_crate import build as external_build
                result['build_configuration']['cargo'] = external_build(roots['rust'],r_fn,finite_external,out,_execute,deadline,crate_config or {})
            elif _record_return_obligation is not None:
                from .record_returns import external_adapter
                from .external_crate import build as external_build
                result["build_configuration"]["cargo"] = external_build(roots["rust"],r_fn,external_adapter(c_fn,r_fn,mapping),out,_execute,deadline,crate_config or {})
            elif _memory_obligation is None and _buffer_obligation is None and _record_obligation is None and _string_obligation is None and _ownership_obligation is None and _io_obligation is None and _composite_obligation is None:
                from .external_crate import build as external_build, scalar_adapter
                result["build_configuration"]["cargo"] = external_build(roots["rust"],r_fn,scalar_adapter(bridge),out,_execute,deadline,crate_config or {})
            else:
                bridge_fn = {**r_fn, 'receiver': None, 'is_method': False} if _composite_obligation is not None else r_fn
                if _composite_obligation is not None and mapping.get('family') in ('borrowed_cursor','bit_reader','scalar_views'):
                    bridge_fn={**bridge_fn,'scope_kinds':[]}
                result["build_configuration"]["cargo"] = build_crate(roots["rust"], bridge_fn, bridge, out, _execute, deadline, crate_config or {})
        use_memory_worker = any(x is not None for x in (
            _composite_obligation, _ownership_obligation, _io_obligation, _string_obligation, _heap_graph_obligation,
            _state_obligation, _record_obligation, _memory_obligation, _record_return_obligation,
        ))
        worker = HERE / ("vendor/memory_worker.py" if use_memory_worker else "vendor/buffer_worker.py" if _buffer_obligation is not None else "vendor/scalar_worker.py")
        contract_kind = (
            'composite_contract' if _composite_obligation is not None else
            'bounded_ownership' if _ownership_obligation is not None else
            'bounded_stream_io' if _io_obligation is not None else
            'bounded_string' if _string_obligation is not None else
            'bounded_heap_graph' if _heap_graph_obligation is not None else
            'state_record' if _state_obligation is not None else
            'bounded_pointer' if _memory_obligation is not None else
            'bounded_buffer' if _buffer_obligation is not None else
            'record_return' if _record_return_obligation is not None else
            'char_byte' if _char_obligation is not None else
            'finite_domain' if _finite_obligation is not None else
            'scalar'
        )
        from .adaptive_timeout import compute_adaptive_timeout, estimate_ir_complexity
        ir_comp = {}
        try:
            ir_blob = (out / "c.ll").read_text(errors="ignore") + "\n" + (out / "rust.ll").read_text(errors="ignore")
            ir_comp = estimate_ir_complexity(ir_blob)
        except OSError:
            ir_comp = {}
        rem_ms = max(1, int((deadline - time.monotonic()) * 1000))
        tplan = compute_adaptive_timeout(
            base_timeout_ms=rem_ms,
            contract_kind=contract_kind,
            ir_lines=ir_comp.get('ir_lines', 0),
            branch_count=ir_comp.get('branch_count', 0),
            has_loops=ir_comp.get('has_loops', False),
            has_heap=ir_comp.get('has_heap', False),
            adaptive=_ADAPTIVE_TIMEOUT_CTX.get(),
        )
        active_timeout_ms = tplan.initial_ms
        spec = {"function": {"inputs": c_types, "output": output}, "symbol": "automatch_entry",
                "subject": {"c_name": c_fn.get("name", ""), "rust_name": r_fn.get("name", ""), "rust_qualified_name": r_fn.get("qualified_name") or r_fn.get("name", "")},
                "advanced_memory": _ADVANCED_MEMORY_CTX.get(),
                "pbt_prefilter": _PBT_PREFILTER_CTX.get(),
                "directory": str(out), "extension": extension,
                "timeout_ms": active_timeout_ms}
        if not _is_special_obligation:
            from .contracts import bind_ranges
            spec['input_ranges']=bind_ranges(result['observation_contract'],c_types)
            termination=result['observation_contract']['termination']
            spec['loop_bound']=termination['block_repeat_bound'] if isinstance(termination,dict) else 0
        if use_memory_worker:
            spec.update(memory_allocations=memory_spec['allocations'],loop_bound=memory_spec.get('loop_bound', mapping.get('loop_bound', 16)))
            if 'pointer_map' in memory_spec:spec['pointer_map']=memory_spec['pointer_map']
            if memory_spec.get('check_no_heap_leak'):spec['check_no_heap_leak']=True
            if memory_spec.get('byte_constraints'):spec['byte_constraints']=memory_spec['byte_constraints']
            if (_composite_obligation is not None and mapping.get('family')=='owned_bytes'
                    and mapping.get('mode')=='duplicate'):
                spec['subject']['isolated_duplicate']=True
            if memory_spec.get('context_frame'):
                if _composite_obligation is None or mapping.get('family')!='enum_context':
                    raise ValueError('unbound context frame')
                spec['subject']['context_frame']=memory_spec['context_frame']
            if _heap_graph_obligation is not None and memory_spec.get('heap_graph'):spec['heap_graph']=memory_spec['heap_graph']
        if _char_obligation is not None or _finite_obligation is not None:spec.update(input_ranges=[],loop_bound=mapping['loop_bound'])
        if _buffer_obligation is not None:spec['buffer_length']=_buffer_obligation['length']
        if callee_summaries:
            spec['callee_summaries']=callee_summaries
        _write(out / "worker-input.json", spec)
        python = os.environ.get("AUTOMATCH_SOLVER_PYTHON", sys.executable)
        escalated = False
        row = _execute([python, str(worker), "--worker", str(out / "worker-input.json")],
                       min(deadline - time.monotonic(), (active_timeout_ms / 1000.0) + 5.0), out / "worker.log")
        commands.append(row)
        _write(out / "commands.json", commands)
        if row["returncode"] != 0:
            raise ValueError("solver/native replay worker timeout" if "timeout" in row.get("reason", "") else "solver/native replay worker failed")
        checked = json.loads((out / "worker-result.json").read_text())
        if (
            checked.get("status") == "UNKNOWN"
            and "timeout" in str(checked.get("reason", "")).lower()
            and tplan.escalated_ms(active_timeout_ms) is not None
            and (deadline - time.monotonic()) > 2.0
        ):
            esc_ms = min(tplan.escalated_ms(active_timeout_ms), max(1, int((deadline - time.monotonic()) * 1000)))
            if esc_ms > active_timeout_ms:
                escalated = True
                active_timeout_ms = esc_ms
                spec["timeout_ms"] = active_timeout_ms
                _write(out / "worker-input.json", spec)
                row2 = _execute([python, str(worker), "--worker", str(out / "worker-input.json")],
                                deadline - time.monotonic(), out / "worker-escalated.log")
                commands.append(row2)
                _write(out / "commands.json", commands)
                if row2["returncode"] == 0 and (out / "worker-result.json").is_file():
                    checked = json.loads((out / "worker-result.json").read_text())
        result["adaptive_timeout"] = {**tplan.to_dict(), "escalated": escalated, "final_timeout_ms": active_timeout_ms}
        result.update(checked)
        if callee_summaries is not None:
            ir_reuses = result.get("solver", {}).get("summary_reuses", [])
            supplied_ids = {s["summary_id"] for s in callee_summaries}
            used_ids = sorted(supplied_ids & {r.get("summary_id") for r in ir_reuses})
            result["compositional"] = {
                "enabled": True,
                "supplied_summaries": sorted(supplied_ids),
                "ir_summary_reuses": ir_reuses,
                "ir_reuse_count": len(ir_reuses),
                "used_summaries": used_ids if result.get("status") == "PROVED_SCOPED" else [],
            }
        if result["status"] not in {"UNKNOWN", "PROVED_SCOPED", "DIFFERENT"}:
            raise ValueError("invalid backend status")
        if result["status"] != "UNKNOWN" and not (result.get("native_validation", {}).get("all_agree")
                                                  and result.get("query_replay", {}).get("matches")):
            raise ValueError("backend validation evidence is incomplete")
        if result["status"] == "DIFFERENT" and not result.get("counterexample", {}).get("confirmed"):
            raise ValueError("counterexample was not confirmed by native replay")
    except (ValueError, TypeError, KeyError, OSError) as exc:
        result.update(status="UNKNOWN", reason=str(exc))
    finally:
        if initial is not None:
            try:
                unchanged = initial == {language: _tree_hashes(root) for language, root in roots.items()}
            except OSError:
                unchanged = False
            result["source_inputs_unchanged"] = unchanged
            if not unchanged:
                result.update(status="UNKNOWN", reason="project source/build inputs changed during verification")
        result["seconds"] = round(time.monotonic() - started, 3)
        result["artifacts"] = {"directory": str(out), "result": str(out / "result.json")}
        result["trusted_components"] = ["compiler and system/build dependencies", "fixed typed adapter templates",
                                        "restricted LLVM interpreter", "cvc5", "native replay ABI"]
        result["checker_sha256"] = {str(p.relative_to(HERE)): _hash(p) for p in [Path(__file__),
                                        HERE / "vendor/scalar_worker.py", HERE / "vendor/verify_ir.py", HERE / "buffer.py",
                                        HERE / "vendor/buffer_ir.py", HERE / "vendor/buffer_worker.py", HERE / "memory.py", HERE / "vendor/memory_ir.py", HERE / "vendor/vector_growth.py", HERE / "vendor/memory_worker.py", HERE / "vendor/pbt_prefilter.py", HERE / "vendor/integer_ir.py", HERE / "link_c.py", HERE / "vendor/lto_worker.py", HERE / "records.py", HERE / "record_returns.py", HERE / "char_contracts.py", HERE / "finite_contracts.py", HERE / "external_crate.py", HERE / "auto_link.py", HERE / "aggregate_shapes.py", HERE / "state_records.py", HERE / "state_shapes.py", HERE / "heap_graph.py", HERE / "string_contracts.py", HERE / "ownership_contracts.py", HERE / "io_contracts.py", HERE / "proof_cache.py", HERE / "borrowed_heap.py", HERE / "inductive_heap.py", HERE / "descent_ir.py", HERE / "scan_ir.py", HERE / "owned_bytes.py", HERE / "vector_cursor.py", HERE / "tagged_state.py", HERE / "array_count.py", HERE / "bulk_state.py", HERE / "bit_reader.py", HERE / "scalar_views.py", HERE / "view_state.py", HERE / "record_pool.py", HERE / "bit_writer.py", HERE / "tree_views.py", HERE / "decimal_tokens.py", HERE / "cursor_contracts.py", HERE / "enum_context.py", HERE / "borrowed_slice.py", HERE / "paired_text.py", HERE / "counted_text.py", HERE / "composite_contracts.py", HERE / "fixed_buffer_contracts.py", HERE / "parallel.py", HERE / "adaptive_timeout.py", HERE / "diff_fuzz.py", HERE / "fuzz_corpus.py", HERE / "fuzz_repair.py", HERE / "unbounded_proof.py", HERE / "rustc_repair.py", HERE / "vendor/layout_ir.py", HERE / "vendor/aggregate_ir.py", HERE / "compositional.py"] if p.is_file()}
        result["untracked_build_inputs"] = "System headers and dependencies outside the project roots remain trusted."
        if result.get("status") == "UNKNOWN" and _EXPORT_VERUS_CTX.get():
            r_low = str(result.get("reason", "")).lower()
            viols = result.get("safety_violations") or result.get("solver", {}).get("safety_violations") or []
            if "loop_bound_cutoff" in r_low or any(v.get("kind") == "loop_bound_cutoff" for v in viols) or "exceeded recursion depth bound" in r_low or "bounded termination not established" in r_low:
                try:
                    from .unbounded_proof import export_verus_obligation
                    result["verus_obligation"] = export_verus_obligation(c_fn, r_fn, result.get("observation_contract"), result, out)
                except Exception:
                    pass
        from .diagnostics import diagnose
        result["diagnosis"] = diagnose(result, out)
        _write(out / "result.json", result)
        _write(out / "artifact-sha256.json", {str(p.relative_to(out)): _hash(p) for p in sorted(out.rglob("*"))
                                             if p.is_file() and p.name != "artifact-sha256.json"})
    return result
