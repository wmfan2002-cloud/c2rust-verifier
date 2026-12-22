"""Source-bound C/Rust definition inventories for correspondence discovery.

C definitions come from clang's AST. Rust uses a balanced lexical scanner, not
name-only regular expressions. The scanner does not expand macros or resolve
Cargo features; diagnostics make those limitations explicit. Inventories are
matching evidence, never a substitute for compiler validation of a proof job.
"""
from __future__ import annotations

import hashlib
import json
import re
from .process_env import native_environment
import subprocess
from dataclasses import dataclass, field, asdict
from pathlib import Path
from typing import Iterable


@dataclass
class Param:
    name: str
    type: str
    desugared_type: str = ""


@dataclass
class Function:
    # Preserve the original positional constructor used by existing callers.
    name: str
    file: str
    line: int
    return_type: str
    params: list[Param] = field(default_factory=list)
    callees: list[str] = field(default_factory=list)
    structs: list[str] = field(default_factory=list)
    is_static: bool = False
    body: str = ""
    stable_id: str = ""
    qualified_name: str = ""
    end_line: int = 0
    receiver: Param | None = None
    source_sha256: str = ""
    language: str = ""
    column: int = 0
    end_column: int = 0
    attributes: list[str] = field(default_factory=list)
    return_desugared_type: str = ""
    scope_kinds: list[str] = field(default_factory=list)
    compile_flags: list[str] = field(default_factory=list)
    enum_types: dict = field(default_factory=dict)

    def to_dict(self) -> dict:
        return asdict(self)


def normalize_name(name: str) -> str:
    return re.sub(r"[^A-Za-z0-9]+", "", name).lower()


def split_top_level(text: str, sep: str = ",") -> list[str]:
    parts, stack, start = [], [], 0
    closes = {")": "(", "]": "[", "}": "{", ">": "<"}
    for index, char in enumerate(text):
        if char in "([{<":
            stack.append(char)
        elif char in closes and stack and stack[-1] == closes[char]:
            stack.pop()
        if char == sep and not stack:
            parts.append(text[start:index].strip())
            start = index + 1
    if text[start:].strip():
        parts.append(text[start:].strip())
    return parts


def _position(text: str, offset: int) -> tuple[int, int]:
    return text.count("\n", 0, offset) + 1, offset - text.rfind("\n", 0, offset)


def _identity(language: str, file: str, qualified: str, start, end) -> str:
    data = json.dumps([language, file, qualified, start, end], separators=(",", ":"))
    return language + ":" + hashlib.sha256(data.encode()).hexdigest()[:24]


def _diagnose(diagnostics, language, file, code, message, **extra):
    if diagnostics is not None:
        diagnostics.append(dict(language=language, file=str(file), code=code, message=message, **extra))


def _walk(node):
    if isinstance(node, dict):
        yield node
        for value in node.get("inner", []):
            yield from _walk(value)
    elif isinstance(node, list):
        for value in node:
            yield from _walk(value)


def _location(loc: dict) -> dict:
    # Macro expansions belong to their expansion site, not a header's spelling.
    return loc.get("expansionLoc") or loc.get("spellingLoc") or loc


def _decls_with_files(ast):
    """Track clang's elided file fields across sibling declarations."""
    current_file = None
    for node in ast.get("inner", []):
        loc = _location(node.get("loc") or {})
        if loc.get("file"):
            current_file = loc["file"]
        if node.get("kind") == "FunctionDecl":
            yield node, current_file
        elif node.get("kind") in ("LinkageSpecDecl", "ExternCContextDecl"):
            for child, file in _decls_with_files(node):
                yield child, file or current_file


def _c_return_type(qual_type: str) -> str:
    prefix, _, rest = qual_type.partition("(")
    # Preserve complex function-pointer returns conservatively. They are not a
    # scalar merely because the underlying pointee returns an integer.
    if rest.lstrip().startswith(("*", "^")):
        return qual_type
    return prefix.strip()


def _desugar_c_type(value: str, aliases: dict[str, str]) -> str:
    """Preserve clang's underlying spelling, without guessing machine widths."""
    seen = set()
    while value in aliases and value not in seen:
        seen.add(value)
        value = aliases[value]
    return value


def _referenced_names(node: dict) -> set[str]:
    result = set()
    for call in _walk(node):
        if call.get("kind") != "CallExpr":
            continue
        # Only the callee subtree, never local variables or enum constants in
        # the arguments. Function-pointer calls remain unresolved here.
        children = call.get("inner", [])
        for child in _walk(children[:1]):
            ref = child.get("referencedDecl") or {}
            if ref.get("kind") == "FunctionDecl" and ref.get("name"):
                result.add(ref["name"])
    return result


def _structs_in_type(type_text: str) -> list[str]:
    return sorted(set(re.findall(r"\bstruct\s+([A-Za-z_]\w*)", type_text)))


def _excluded_file(path: Path, root: Path) -> bool:
    rel = path.relative_to(root)
    return any(p.lower() in {"test", "tests", "examples", "benchmark", "benchmarks", "target", ".git"} for p in rel.parts[:-1]) or path.stem.lower() in {"test", "tests"} or bool(re.match(r"(?:test_|.*_test\.)", path.name, re.I))


def _header_impl_defines(src: Path, c_root: Path) -> list[str]:
    """Detect stb-style single-header implementation guards (#ifdef *_IMPLEMENTATION / *_IMPL)."""
    if src.suffix != ".h":
        return []
    # Only activate when no .c source in the tree already implements or defines the guard.
    c_files = [p for p in c_root.rglob("*.c") if p.is_file() and not _excluded_file(p, c_root)]
    text = src.read_text(encoding="utf-8", errors="replace")
    guards = re.findall(r"^\s*#\s*ifdef\s+([A-Z][A-Z0-9_]*(?:_IMPLEMENTATION|_IMPL))\b", text, re.M)
    if not guards:
        return []
    # If a .c file already defines one of these guards, let normal .c extraction own it.
    for cf in c_files:
        ctext = cf.read_text(encoding="utf-8", errors="replace")
        if any(re.search(rf"^\s*#\s*define\s+{re.escape(g)}\b", ctext, re.M) for g in guards):
            return []
    return [f"-D{guards[0]}"]


def extract_c(c_root: Path, diagnostics: list | None = None, c_flags: list[str] | None = None, compile_config: dict | None = None) -> list[Function]:
    c_root = Path(c_root).resolve()
    if not c_root.is_dir():
        raise ValueError(f"C source root is not a directory: {c_root}")
    functions = {}
    for src in sorted(c_root.rglob("*")):
        if not src.is_file() or src.suffix not in (".c", ".h") or _excluded_file(src, c_root):
            continue
        rel = src.relative_to(c_root).as_posix()
        configured=[]
        if compile_config is not None:
            if rel not in compile_config:
                _diagnose(diagnostics,'c',rel,'missing_compile_configuration','No unique supported compilation-database entry; definition inventory incomplete.')
                continue
            configured=compile_config[rel]
        else:
            configured = _header_impl_defines(src, c_root)
        source_bytes = src.read_bytes()
        source = source_bytes.decode("utf-8", errors="replace")
        command = ["clang", "-I", str(c_root), "-I", str(src.parent), *configured, *(c_flags or []), "-Xclang", "-ast-dump=json", "-fsyntax-only", str(src)]
        try:
            proc = subprocess.run(command, env=native_environment(), capture_output=True, text=True, timeout=120)
        except (OSError, subprocess.TimeoutExpired) as exc:
            _diagnose(diagnostics, "c", rel, "compiler_unavailable", str(exc), command=command)
            continue
        if proc.returncode:
            _diagnose(diagnostics, "c", rel, "compiler_error", proc.stderr, command=command)
            continue
        try:
            ast = json.loads(proc.stdout)
        except json.JSONDecodeError as exc:
            _diagnose(diagnostics, "c", rel, "invalid_compiler_ast", str(exc), command=command)
            continue
        aliases = {node["name"]: (node.get("type", {}).get("desugaredQualType") or node.get("type", {}).get("qualType", ""))
                   for node in _walk(ast) if node.get("kind") == "TypedefDecl" and node.get("name")}
        from .finite_contracts import c_enums
        enum_types=c_enums(ast)
        for node, declared_file in _decls_with_files(ast):
            compounds = [child for child in node.get("inner", []) if child.get("kind") == "CompoundStmt"]
            if not compounds or not node.get("name"):
                continue  # Declarations without bodies are not verification targets.
            if declared_file and Path(declared_file).resolve() != src:
                continue
            loc = _location(node.get("loc") or {})
            offset = loc.get("offset")
            name = node["name"]
            if not isinstance(offset, int) or source_bytes[offset:offset + len(name.encode())] != name.encode():
                _diagnose(diagnostics, "c", rel, "unresolved_source_location", f"Cannot bind definition {name} to its source bytes.")
                continue
            rng = compounds[0].get("range") or {}
            start = _location(rng.get("begin") or {})
            end = _location(rng.get("end") or {})
            begin_offset, end_offset = start.get("offset"), end.get("offset")
            if not isinstance(begin_offset, int) or not isinstance(end_offset, int):
                _diagnose(diagnostics, "c", rel, "unresolved_body", f"Cannot recover the full definition of {name}.")
                continue
            end_offset += end.get("tokLen", 1)
            # clang offsets are UTF-8 byte offsets, not Python character indices.
            before = source_bytes[:offset].decode("utf-8", errors="replace")
            finish = source_bytes[:end_offset].decode("utf-8", errors="replace")
            line, column = _position(before, len(before))
            end_line, end_column = _position(finish, len(finish))
            params = [Param(ch.get("name", ""), ch.get("type", {}).get("qualType", ""),
                            _desugar_c_type(ch.get("type", {}).get("desugaredQualType") or ch.get("type", {}).get("qualType", ""), aliases))
                      for ch in node.get("inner", []) if ch.get("kind") == "ParmVarDecl"]
            qual_type = node.get("type", {}).get("qualType", "")
            static = node.get("storageClass") == "static"
            qualified = f"{rel}::{name}" if static else name
            fn = Function(name=name, file=rel, line=line, return_type=_c_return_type(qual_type), params=params,
                          callees=sorted(_referenced_names(compounds[0])), structs=_structs_in_type(qual_type), is_static=static,
                          body=source_bytes[begin_offset:end_offset].decode("utf-8", errors="replace"),
                          qualified_name=qualified, end_line=end_line, source_sha256=hashlib.sha256(source_bytes).hexdigest(), language="c", column=column, end_column=end_column,
                          return_desugared_type=_desugar_c_type(_c_return_type(node.get("type", {}).get("desugaredQualType") or qual_type), aliases))
            fn.compile_flags=configured
            fn.enum_types=enum_types
            fn.stable_id = _identity("c", rel, qualified, [line, column], [end_line, end_column])
            functions[fn.stable_id] = fn
    return sorted(functions.values(), key=lambda f: (f.file, f.line, f.column))


# Mask lexical trivia without removing a single newline or changing offsets.
# This handles Rust nested comments, escaped strings/chars and raw byte strings.
_RAW_START = re.compile(r'(?:br|r)(#*)"')
_CHAR = re.compile(r"'(?:\\(?:u\{[0-9a-fA-F_]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'")
_TOKEN = re.compile(r"[A-Za-z_]\w*|->|::|=>|&&|\.\.\.|[^\s]", re.UNICODE)


def _mask_trivia(text: str) -> str:
    chars = list(text)
    i, n = 0, len(text)
    def blank(a, b):
        for j in range(a, b):
            if chars[j] not in "\n\r": chars[j] = " "
    while i < n:
        start = i
        if text.startswith("//", i):
            end = text.find("\n", i)
            i = n if end < 0 else end
        elif text.startswith("/*", i):
            i += 2
            depth = 1
            while i < n and depth:
                if text.startswith("/*", i): depth += 1; i += 2
                elif text.startswith("*/", i): depth -= 1; i += 2
                else: i += 1
        else:
            raw = _RAW_START.match(text, i) if i == 0 or not (text[i-1].isalnum() or text[i-1] == "_") else None
            if raw:
                marker = '"' + raw.group(1)
                end = text.find(marker, raw.end())
                i = n if end < 0 else end + len(marker)
            elif text[i] == '"':
                i += 1
                while i < n:
                    if text[i] == "\\": i += 2
                    elif text[i] == '"': i += 1; break
                    else: i += 1
                i = min(i, n)
            elif text[i] == "'" and (char := _CHAR.match(text, i)):
                i = char.end()
            else:
                i += 1
                continue
        blank(start, i)
    return "".join(chars)


def _strip_comments(text: str) -> str:
    # Kept for import compatibility; unlike the former implementation this
    # preserves offsets and additionally masks strings for safe brace scanning.
    return _mask_trivia(text)


def _match_brace(text: str, open_idx: int) -> int:
    masked = _mask_trivia(text)
    depth = 0
    for i in range(open_idx, len(masked)):
        if masked[i] == "{": depth += 1
        elif masked[i] == "}":
            depth -= 1
            if depth == 0: return i
    return len(text)


def _parse_params(args: str) -> list[Param]:
    params = []
    for part in split_top_level(args):
        part = part.strip()
        if not part: continue
        # `::` in paths/patterns is not the parameter/type delimiter.
        colon = re.search(r"(?<!:):(?!:)", part)
        if colon:
            raw_name = re.sub(r'^mut\s+', '', part[:colon.start()].strip())
            params.append(Param(raw_name, part[colon.end():].strip()))
        elif re.search(r"\bself\b", part):
            params.append(Param("self", part))
        else:
            params.append(Param(part, ""))
    return params


def _test_attributes(attrs):
    return any(re.search(r"\[\s*(?:test|bench)\s*\]", a) or re.search(r"\bcfg\s*\(\s*test\s*\)", a) for a in attrs)


def _impl_scope(header):
    header = header.strip()
    if header.startswith("<"):
        depth = 0
        for i, char in enumerate(header):
            if char == "<": depth += 1
            elif char == ">":
                depth -= 1
                if depth == 0: header = header[i+1:].strip(); break
    header = re.split(r"\bwhere\b", header, maxsplit=1)[0].strip()
    parts = re.split(r"\s+for\s+", header, maxsplit=1)
    return f"<{parts[1]} as {parts[0]}>" if len(parts) == 2 else header


def extract_rust(rust_root: Path, diagnostics: list | None = None) -> list[Function]:
    rust_root = Path(rust_root).resolve()
    if not rust_root.is_dir():
        raise ValueError(f"Rust source root is not a directory: {rust_root}")
    functions = []
    for src in sorted(rust_root.rglob("*.rs")):
        if _excluded_file(src, rust_root): continue
        source_bytes = src.read_bytes()
        source = source_bytes.decode("utf-8", errors="replace")
        masked = _mask_trivia(source)
        tokens = list(_TOKEN.finditer(masked))
        rel = src.relative_to(rust_root).as_posix()
        source_hash = hashlib.sha256(source_bytes).hexdigest()
        pairs, stack = {}, []
        for i, token in enumerate(tokens):
            text = token.group()
            if text in ("(", "[", "{"): stack.append((text, i))
            elif text in (")", "]", "}"):
                if stack and {"(": ")", "[": "]", "{": "}"}[stack[-1][0]] == text:
                    _, opening = stack.pop(); pairs[opening] = i
                else:
                    _diagnose(diagnostics, "rust", rel, "unbalanced_tokens", f"Unbalanced delimiter at offset {token.start()}.")
        if stack:
            _diagnose(diagnostics, "rust", rel, "unbalanced_tokens", "Unclosed source delimiter; incomplete definitions are excluded.")
        if re.search(r"\b(?:macro_rules|include)\s*!", masked):
            _diagnose(diagnostics, "rust", rel, "macros_not_expanded", "Macro-generated definitions require compiler expansion; the lexical inventory does not include them.")
        def scan(lo, hi, scope, inherited_attrs=(), scope_kinds=()):
            i, attrs = lo, []
            while i < hi:
                token = tokens[i].group()
                if token == "#" and i+1 < hi and tokens[i+1].group() == "[" and i+1 in pairs:
                    end = pairs[i+1]
                    attrs.append(source[tokens[i].start():tokens[end].end()]); i = end+1; continue
                if token in ("mod", "impl", "trait"):
                    j = i+1
                    while j < hi and tokens[j].group() not in ("{", ";"):
                        if tokens[j].group() in ("(", "[") and j in pairs: j = pairs[j]+1
                        else: j += 1
                    if j < hi and tokens[j].group() == "{" and j in pairs:
                        header = masked[tokens[i].end():tokens[j].start()].strip()
                        label = _impl_scope(header) if token == "impl" else (header.split()[0] if header else token)
                        all_attrs = list(inherited_attrs) + attrs
                        if not _test_attributes(all_attrs): scan(j+1, pairs[j], scope+[label], all_attrs, (*scope_kinds, token))
                        i = pairs[j]+1; attrs = []; continue
                    if token == "mod" and j < hi and tokens[j].group() == ";":
                        i = j+1; attrs = []; continue
                if token == "macro_rules":
                    j = i+1
                    while j < hi and tokens[j].group() not in ("{", "(", "["): j += 1
                    if j in pairs: i = pairs[j]+1; attrs=[]; continue
                if token == "fn" and i+1 < hi and re.fullmatch(r"[A-Za-z_]\w*", tokens[i+1].group()):
                    name = tokens[i+1].group()
                    j = i+2
                    # Skip generic parameters, including bounds with Fn(...).
                    if j < hi and tokens[j].group() == "<":
                        depth=1; j+=1
                        while j < hi and depth:
                            if tokens[j].group() == "<": depth+=1
                            elif tokens[j].group() == ">": depth-=1
                            j+=1
                    if j >= hi or tokens[j].group() != "(" or j not in pairs:
                        _diagnose(diagnostics, "rust", rel, "unsupported_signature", f"Could not parse parameters of {name}."); i+=1; continue
                    close_params=pairs[j]
                    params=_parse_params(masked[tokens[j].end():tokens[close_params].start()])
                    receiver=next((p for p in params if re.search(r"\bself\b", p.name)), None)
                    params=[p for p in params if p is not receiver]
                    k=close_params+1
                    while k < hi and tokens[k].group() not in ("{", ";"):
                        if tokens[k].group() in ("(", "[") and k in pairs: k=pairs[k]+1
                        else: k+=1
                    if k >= hi or tokens[k].group() != "{" or k not in pairs:
                        i=min(k+1,hi); attrs=[]; continue
                    end=pairs[k]
                    all_attrs=list(inherited_attrs)+attrs
                    if not _test_attributes(all_attrs):
                        signature_tail=masked[tokens[close_params].end():tokens[k].start()].strip()
                        ret="()"
                        if signature_tail.startswith("->"):
                            ret=re.split(r"\bwhere\b",signature_tail[2:],maxsplit=1)[0].strip()
                        qualified="::".join(scope+[name])
                        line,column=_position(source,tokens[i].start())
                        end_line,end_column=_position(source,tokens[end].end())
                        body=source[tokens[k].start():tokens[end].end()]
                        code=masked[tokens[k].end():tokens[end].start()]
                        calls=sorted(set(x for x in re.findall(r"\b([A-Za-z_]\w*(?:::[A-Za-z_]\w*)*)\s*\(",code) if x not in {"if","while","for","match","return","Some","None","Ok","Err"}))
                        fn=Function(name=name,file=rel,line=line,return_type=ret,params=params,callees=calls,body=body,
                                    qualified_name=qualified,end_line=end_line,receiver=receiver,source_sha256=source_hash,
                                    language="rust",column=column,end_column=end_column,attributes=all_attrs,scope_kinds=list(scope_kinds))
                        fn.stable_id=_identity("rust",rel,qualified,[line,column],[end_line,end_column])
                        functions.append(fn)
                        # Local named helpers remain distinct from module functions.
                        scan(k+1,end,scope+[name+"::<local>"],all_attrs,(*scope_kinds,"local"))
                        if any("cfg" in a for a in all_attrs):
                            _diagnose(diagnostics,"rust",rel,"cfg_not_resolved",f"{qualified} has conditional attributes; compiler validation must establish the active configuration.")
                    i=end+1; attrs=[]; continue
                if token == "{" and i in pairs:
                    # Non-function blocks can contain local definitions; lexical
                    # matching still does not claim expansion of macro bodies.
                    i=pairs[i]+1; attrs=[]; continue
                if token in (";", "}"): attrs=[]
                i+=1
        scan(0,len(tokens),[])
    from .finite_contracts import rust_enums
    enums=rust_enums(rust_root)
    for fn in functions:fn.enum_types=enums
    return sorted(functions,key=lambda f:(f.file,f.line,f.column))


def extract_pair(c_root: Path, rust_root: Path, diagnostics: list | None = None, c_flags: list[str] | None = None, compile_config: dict | None = None) -> tuple[list[Function], list[Function]]:
    return extract_c(c_root, diagnostics=diagnostics, c_flags=c_flags, compile_config=compile_config), extract_rust(rust_root, diagnostics=diagnostics)


def dump(functions: Iterable[Function], path: Path) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps([f.to_dict() for f in functions], indent=2))
