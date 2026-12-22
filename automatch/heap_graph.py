"""Bounded heap graph verification for linked lists, binary trees, and nested heap structs.

Supports:
  - Singly linked lists (Option<Box<T>>, &Option<Box<T>>, &mut Option<Box<T>>, *const/*mut T)
  - Doubly linked lists (*mut/*const T with verified prev <-> next symmetry & interior aliasing)
  - Binary trees (Option<Box<T>>, &Option<Box<T>>, &mut Option<Box<T>>, *const/*mut T)
  - Nested heap structures and pointer chains (Box<U>, Option<Box<U>>, *mut/*const U)
  - Shared/aliased roots, shared tails, shared subtrees, and heap alloc/dealloc mutations.

Every bounded topology is checked via Clang/Rustc LLVM IR -> MemoryEngine (cvc5 SMT
memory-safety.smt2 + query.smt2) -> independent archive replay -> native ctypes replay
with 0xA5 canary guards. Unbounded graphs and arbitrary cycles remain UNKNOWN.
"""
from __future__ import annotations

import copy
import hashlib
import itertools
import json
from pathlib import Path
import re
import subprocess
import time

from .process_env import native_environment

LEAF_TYPES = {s + str(w) for s in ("u", "i") for w in (8, 16, 32, 64)} | {"bool", "f64"}
MAX_GRAPH_NODES = 3


def _width(ty: str) -> int:
    return 1 if ty == "bool" else int(ty[1:]) // 8


def _c_ptr_type(param: dict) -> tuple[str, bool] | None:
    t = " ".join(param.get("type", "").split())
    m = re.fullmatch(r"(const\s+)?((?:struct\s+)?[A-Za-z_]\w*)\s*\*", t)
    if not m:
        return None
    base = m.group(2).strip()
    if base in {"void", "char", "int", "short", "long", "unsigned", "signed", "double", "float", "_Bool", "bool"}:
        return None
    if re.fullmatch(r"u?int(?:8|16|32|64)_t|size_t|ptrdiff_t|FILE", base):
        return None
    return base, bool(m.group(1))


def _rust_graph_param(param: dict) -> dict | None:
    ty = " ".join(param.get("type", "").split())
    # Option<Box<T>>
    m = re.fullmatch(r"(?:(?:core|std)::option::)?Option<\s*(?:(?:alloc|std)::boxed::)?Box<\s*((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>\s*>", ty)
    if m:
        return {"type": m.group(1), "form": "option_box", "mutable": True, "nullable": True, "owned": True}
    # &Option<Box<T>> or &mut Option<Box<T>>
    m = re.fullmatch(r"&\s*(?:\'[A-Za-z_]\w*\s+)?(mut\s+)?(?:(?:core|std)::option::)?Option<\s*(?:(?:alloc|std)::boxed::)?Box<\s*((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>\s*>", ty)
    if m:
        return {"type": m.group(2), "form": "ref_option_box", "mutable": bool(m.group(1)), "nullable": True, "owned": False}
    # Box<T>
    m = re.fullmatch(r"(?:(?:alloc|std)::boxed::)?Box<\s*((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>", ty)
    if m:
        return {"type": m.group(1), "form": "box", "mutable": True, "nullable": False, "owned": True}
    # *mut T or *const T
    m = re.fullmatch(r"\*\s*(const|mut)\s+((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)", ty)
    if m:
        inner = m.group(2)
        if inner in LEAF_TYPES | {"usize", "isize", "c_void", "u8", "i8"}:
            return None
        return {"type": inner, "form": "raw", "mutable": m.group(1) == "mut", "nullable": True, "owned": False}
    # Option<&T> or Option<&mut T>
    m = re.fullmatch(r"(?:(?:core|std)::option::)?Option<\s*&\s*(?:\'[A-Za-z_]\w*\s+)?(mut\s+)?((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>", ty)
    if m:
        inner = m.group(2)
        if inner in LEAF_TYPES | {"usize", "isize"}:
            return None
        return {"type": inner, "form": "option_ref", "mutable": bool(m.group(1)), "nullable": True, "owned": False}
    # &T or &mut T
    m = re.fullmatch(r"&\s*(?:\'[A-Za-z_]\w*\s+)?(mut\s+)?((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)", ty)
    if m:
        inner = m.group(2)
        if inner in LEAF_TYPES | {"usize", "isize"}:
            return None
        return {"type": inner, "form": "ref", "mutable": bool(m.group(1)), "nullable": False, "owned": False}
    return None


def _rust_graph_return(ret_ty: str) -> dict | None:
    ty = " ".join(ret_ty.split())
    if ty == "()":
        return {"kind": "void"}
    m = re.fullmatch(r"(?:(?:core|std)::option::)?Option<\s*(?:(?:alloc|std)::boxed::)?Box<\s*((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>\s*>", ty)
    if m:
        return {"kind": "graph_ptr", "type": m.group(1), "form": "option_box"}
    m = re.fullmatch(r"\*\s*(const|mut)\s+((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)", ty)
    if m and m.group(2) not in LEAF_TYPES | {"usize", "isize"}:
        return {"kind": "graph_ptr", "type": m.group(2), "form": "raw"}
    return None


def c_graph_struct(fn: dict, root: Path, ty: str, c_flags=()) -> dict:
    """Parse a recursive (list/tree) or nested-pointer C struct from Clang JSON AST."""
    from .extract import _walk
    from .verify import _source, _c_type

    path = _source(Path(root).resolve(), fn)
    cmd = ["clang", "-I", str(root), "-I", str(path.parent), *fn.get("compile_flags", []), *c_flags,
           "-Xclang", "-ast-dump=json", "-fsyntax-only", str(path)]
    proc = subprocess.run(cmd, env=native_environment(), capture_output=True, text=True, timeout=60)
    if proc.returncode:
        raise ValueError("heap-graph C AST failed: " + proc.stderr[-1200:])
    nodes = list(_walk(json.loads(proc.stdout)))
    aliases = {n.get("name"): n.get("type", {}).get("desugaredQualType") or n.get("type", {}).get("qualType")
               for n in nodes if n.get("kind") == "TypedefDecl"}
    records = {n.get("id"): n for n in nodes if n.get("kind") == "RecordDecl" and n.get("completeDefinition")}

    def find_record(tname: str):
        if tname.startswith("struct "):
            matches = [n for n in records.values() if n.get("name") == tname[7:].strip()]
        else:
            tdefs = [n for n in nodes if n.get("kind") == "TypedefDecl" and n.get("name") == tname]
            ids = {n.get("decl", {}).get("id") or n.get("ownedTagDecl", {}).get("id") for a in tdefs for n in _walk(a)}
            matches = [n for k, n in records.items() if k in ids]
            if not matches:
                matches = [n for n in records.values() if n.get("name") == tname]
        if len(matches) != 1 or matches[0].get("tagUsed") != "struct":
            raise ValueError(f"C graph struct missing or ambiguous: {tname}")
        return matches[0]

    def inspect_struct(tname: str, depth: int = 0) -> dict:
        if depth > 2:
            raise ValueError("nested heap depth exceeds 3 levels")
        rec = find_record(tname)
        rec_id = rec["id"]
        rec_tag = rec.get("name", "")
        scalar_fields = []
        self_ptrs = []
        child_ptrs = []
        for n in rec.get("inner", []):
            if n.get("kind") != "FieldDecl":
                continue
            fname = n.get("name", "")
            ft = " ".join(n.get("type", {}).get("qualType", "").split())
            des = " ".join(n.get("type", {}).get("desugaredQualType", "").split())
            if n.get("isBitfield") or not re.fullmatch(r"[A-Za-z_]\w*", fname):
                raise ValueError("bitfield or anonymous field unsupported in heap graph")
            pm = re.fullmatch(r"(?:const\s+)?((?:struct\s+)?[A-Za-z_]\w*)\s*\*", ft)
            if pm:
                target_t = pm.group(1).strip()
                target_rec = None
                try:
                    target_rec = find_record(target_t)
                except ValueError:
                    target_rec = None
                if target_rec is not None and target_rec["id"] == rec_id:
                    self_ptrs.append({"name": fname, "type": ft, "target": tname})
                elif target_rec is not None:
                    child_desc = inspect_struct(target_t, depth + 1)
                    if child_desc["self_ptrs"]:
                        raise ValueError("nested recursive child struct unsupported")
                    child_ptrs.append({"name": fname, "type": ft, "target": target_t, "child": child_desc})
                else:
                    raise ValueError(f"unsupported pointer field {tname}.{fname}: {ft}")
            else:
                underlying = des or aliases.get(ft, "")
                try:
                    sty = _c_type(ft, underlying)
                except ValueError:
                    raise ValueError(f"unsupported non-scalar field {tname}.{fname}: {ft}")
                if sty not in LEAF_TYPES:
                    raise ValueError(f"unsupported scalar field type {sty}")
                scalar_fields.append({"name": fname, "type": sty, "nominal": ft})
        if not scalar_fields and not child_ptrs:
            raise ValueError("heap graph struct requires at least one scalar or nested child field")
        if len(self_ptrs) > 2:
            raise ValueError(f"more than 2 self-pointer fields unsupported: {tname}")
        if self_ptrs and child_ptrs:
            raise ValueError(f"mixed self-recursive and nested child pointers unsupported: {tname}")
        return {
            "type": tname,
            "tag": rec_tag,
            "scalars": scalar_fields,
            "self_ptrs": self_ptrs,
            "child_ptrs": child_ptrs,
        }

    desc = inspect_struct(ty, 0)
    if not desc["self_ptrs"] and not desc["child_ptrs"]:
        raise ValueError(f"struct {ty} has no graph pointer edges")
    if len(desc["self_ptrs"]) == 1:
        desc["graph_kind"] = "singly_linked_list"
    elif len(desc["self_ptrs"]) == 2:
        pnames = {p["name"].lower() for p in desc["self_ptrs"]}
        if any("prev" in x or "back" in x for x in pnames) and any("next" in x or "fwd" in x for x in pnames):
            desc["graph_kind"] = "doubly_linked_list"
        else:
            desc["graph_kind"] = "binary_tree"
    else:
        desc["graph_kind"] = "nested_heap"
    return desc


def rust_graph_struct(root: Path, ty: str) -> dict:
    """Parse a matching Rust recursive (list/tree) or nested-heap struct."""
    from .extract import _mask_trivia, _match_brace, split_top_level, _excluded_file

    definitions = {}
    for p in sorted(Path(root).rglob("*.rs")):
        if _excluded_file(p, Path(root)):
            continue
        text = p.read_text()
        masked = _mask_trivia(text)
        for m in re.finditer(r"\bstruct\s+([A-Za-z_]\w*)\s*\{", masked):
            end = _match_brace(text, m.end() - 1)
            prefix = masked[max(0, m.start() - 300):m.start()]
            definitions.setdefault(m.group(1), []).append(
                (masked[m.end():end], bool(re.search(r"repr\s*\([^)]*(?:packed|align)", prefix)))
            )

    def inspect_struct(tname: str, depth: int = 0) -> dict:
        if depth > 2:
            raise ValueError("Rust nested heap depth exceeds 3 levels")
        sname = tname.split("::")[-1]
        matches = definitions.get(sname, [])
        if len(matches) != 1 or matches[0][1]:
            raise ValueError(f"Rust graph struct missing, ambiguous, or packed: {tname}")
        body = matches[0][0]
        scalar_fields = []
        self_ptrs = []
        child_ptrs = []
        for part in split_top_level(body):
            m = re.fullmatch(r"\s*(?:pub(?:\s*\([^)]*\))?\s+)?([A-Za-z_]\w*)\s*:\s*(.+?)\s*", part)
            if not m:
                raise ValueError(f"unsupported Rust graph field: {part}")
            fname, fty = m.group(1), " ".join(m.group(2).split())
            canon = {"usize": "u64", "isize": "i64"}.get(fty, fty)
            if canon in LEAF_TYPES:
                scalar_fields.append({"name": fname, "type": canon, "nominal": fty})
                continue
            # Option<Box<X>>
            om = re.fullmatch(r"(?:(?:core|std)::option::)?Option<\s*(?:(?:alloc|std)::boxed::)?Box<\s*((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>\s*>", fty)
            bm = re.fullmatch(r"(?:(?:alloc|std)::boxed::)?Box<\s*((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)\s*>", fty)
            rm = re.fullmatch(r"\*\s*(const|mut)\s+((?:[A-Za-z_]\w*::)*[A-Za-z_]\w*)", fty)
            if om:
                target = om.group(1)
                form = "option_box"
            elif bm:
                target = bm.group(1)
                form = "box"
            elif rm:
                target = rm.group(2)
                form = "raw_" + rm.group(1)
            else:
                raise ValueError(f"unsupported Rust graph field type {tname}.{fname}: {fty}")
            if target.split("::")[-1] == sname:
                if form == "box":
                    raise ValueError("non-optional recursive Box field impossible")
                self_ptrs.append({"name": fname, "type": fty, "target": target, "form": form})
            else:
                child_desc = inspect_struct(target, depth + 1)
                if child_desc["self_ptrs"]:
                    raise ValueError("nested recursive child struct unsupported")
                child_ptrs.append({"name": fname, "type": fty, "target": target, "form": form, "child": child_desc})
        if len(self_ptrs) > 2:
            raise ValueError("more than 2 self-pointer fields unsupported")
        if self_ptrs and child_ptrs:
            raise ValueError("mixed self and child pointers unsupported")
        if not self_ptrs and not child_ptrs:
            raise ValueError(f"Rust struct {tname} has no graph pointer edges")
        gkind = (
            "singly_linked_list" if len(self_ptrs) == 1 else
            ("doubly_linked_list" if len(self_ptrs) == 2 and any("prev" in p["name"].lower() for p in self_ptrs) and any("next" in p["name"].lower() for p in self_ptrs) else
             "binary_tree" if len(self_ptrs) == 2 else "nested_heap")
        )
        return {
            "type": tname,
            "scalars": scalar_fields,
            "self_ptrs": self_ptrs,
            "child_ptrs": child_ptrs,
            "graph_kind": gkind,
        }

    return inspect_struct(ty, 0)


def _match_struct_fields(c_desc: dict, r_desc: dict) -> dict | None:
    if c_desc["graph_kind"] != r_desc["graph_kind"]:
        return None
    if len(c_desc["scalars"]) != len(r_desc["scalars"]):
        return None
    if len(c_desc["self_ptrs"]) != len(r_desc["self_ptrs"]):
        return None
    if len(c_desc["child_ptrs"]) != len(r_desc["child_ptrs"]):
        return None
    # Match scalar fields by name preference + exact type
    used_r = set()
    scalar_map = []
    for cf in c_desc["scalars"]:
        cands = [j for j, rf in enumerate(r_desc["scalars"]) if j not in used_r and rf["type"] == cf["type"]]
        if not cands:
            return None
        best = next((j for j in cands if r_desc["scalars"][j]["name"] == cf["name"]), cands[0])
        used_r.add(best)
        scalar_map.append({"c_field": cf["name"], "rust_field": r_desc["scalars"][best]["name"], "type": cf["type"], "rust_nominal": r_desc["scalars"][best]["nominal"]})
    # Match self pointers
    used_rp = set()
    self_map = []
    for cp in c_desc["self_ptrs"]:
        cands = [j for j in range(len(r_desc["self_ptrs"])) if j not in used_rp]
        best = next((j for j in cands if r_desc["self_ptrs"][j]["name"].lower() == cp["name"].lower()), cands[0])
        used_rp.add(best)
        rp = r_desc["self_ptrs"][best]
        self_map.append({"c_field": cp["name"], "rust_field": rp["name"], "rust_form": rp["form"]})
    # Order doubly_linked_list self_map cleanly as [prev, next]
    if c_desc["graph_kind"] == "doubly_linked_list":
        self_map.sort(key=lambda x: (0 if "prev" in x["c_field"].lower() else 1, x["c_field"]))
    # Match nested child pointers recursively
    used_rc = set()
    child_map = []
    for cc in c_desc["child_ptrs"]:
        matched = None
        for j, rc in enumerate(r_desc["child_ptrs"]):
            if j in used_rc:
                continue
            sub = _match_struct_fields(cc["child"], rc["child"])
            if sub is not None:
                if rc["name"] == cc["name"] or matched is None:
                    matched = (j, rc, sub)
                    if rc["name"] == cc["name"]:
                        break
        if matched is None:
            return None
        j, rc, sub = matched
        used_rc.add(j)
        child_map.append({
            "c_field": cc["name"],
            "rust_field": rc["name"],
            "c_target": cc["target"],
            "rust_target": rc["target"],
            "rust_form": rc["form"],
            "child_map": sub,
        })
    return {
        "graph_kind": c_desc["graph_kind"],
        "c_type": c_desc["type"],
        "rust_type": r_desc["type"],
        "scalars": scalar_map,
        "self_ptrs": self_map,
        "child_ptrs": child_map,
    }


def c_shape(fn: dict) -> bool:
    ptrs = [p for p in fn.get("params", []) if _c_ptr_type(p)]
    return 1 <= len(ptrs) <= 2


def proposals(c: dict, r: dict, croot: Path, rroot: Path, limit: int = 4, loop_bound: int = 16, c_flags=(), max_nodes: int = MAX_GRAPH_NODES) -> list[dict]:
    from .verify import _c_type, _scalar_type
    from .correspondence import argument_maps

    try:
        if r.get("receiver") or r.get("is_method"):
            return []
        c_ptrs = [(p, _c_ptr_type(p)) for p in c.get("params", [])]
        c_ptrs = [(p, info) for p, info in c_ptrs if info is not None]
        r_ptrs = [(p, _rust_graph_param(p)) for p in r.get("params", [])]
        r_ptrs = [(p, info) for p, info in r_ptrs if info is not None]
        if not 1 <= len(c_ptrs) <= 2 or len(c_ptrs) != len(r_ptrs):
            return []
        c_ptr_names = {p["name"] for p, _ in c_ptrs}
        r_ptr_names = {p["name"] for p, _ in r_ptrs}
        c_scalars = [p for p in c["params"] if p["name"] not in c_ptr_names]
        r_scalars = [p for p in r["params"] if p["name"] not in r_ptr_names]
        if len(c_scalars) != len(r_scalars):
            return []
        # Check return compatibility
        c_ret_raw = c.get("return_type", "").split("(", 1)[0].strip()
        r_ret_raw = r.get("return_type", "").strip()
        c_ret_ptr = _c_ptr_type({"type": c_ret_raw})
        r_ret_graph = _rust_graph_return(r_ret_raw)
        if c_ret_raw == "void" and r_ret_raw == "()":
            ret_spec = {"kind": "void", "c": "void", "rust": "void"}
        elif c_ret_ptr is not None and r_ret_graph is not None and r_ret_graph["kind"] == "graph_ptr":
            ret_spec = {"kind": "graph_ptr", "c_type": c_ret_ptr[0], "rust_type": r_ret_graph["type"], "rust_form": r_ret_graph["form"]}
        else:
            try:
                cty = _c_type(c_ret_raw, c.get("return_desugared_type", ""))
                rty = _scalar_type(r_ret_raw, "Rust")
                if cty != rty or cty == "f64":
                    return []
                ret_spec = {"kind": "scalar", "c": cty, "rust": rty}
            except ValueError:
                return []

        # Inspect root struct graph shapes
        answers = []
        scalar_c = {**c, "params": c_scalars, "receiver": None}
        scalar_r = {**r, "params": r_scalars, "receiver": None}
        s_orders = argument_maps(scalar_c, scalar_r, limit) if c_scalars else [[]]
        for r_perm in itertools.permutations(r_ptrs):
            roots = []
            graph_kind = None
            ok_perm = True
            for (cp, (ctype, c_const)), (rp, rinfo) in zip(c_ptrs, r_perm):
                cd = c_graph_struct(c, Path(croot), ctype, c_flags)
                rd = rust_graph_struct(Path(rroot), rinfo["type"])
                fmap = _match_struct_fields(cd, rd)
                if fmap is None:
                    ok_perm = False
                    break
                if graph_kind is None:
                    graph_kind = fmap["graph_kind"]
                elif graph_kind != fmap["graph_kind"]:
                    ok_perm = False
                    break
                roots.append({
                    "c_arg": cp["name"],
                    "rust_arg": rp["name"],
                    "c_type": ctype,
                    "rust_type": rinfo["type"],
                    "rust_form": rinfo["form"],
                    "mutable": bool(rinfo["mutable"]),
                    "nullable": bool(rinfo["nullable"]),
                    "owned": bool(rinfo["owned"]),
                    "c_const": bool(c_const),
                    "node_type": ctype,
                    "struct_map": fmap,
                })
            if not ok_perm or not roots:
                continue
            if ret_spec["kind"] == "graph_ptr":
                if ret_spec["c_type"] != roots[0]["c_type"] or ret_spec["rust_type"] != roots[0]["rust_type"]:
                    continue
            # Enable aliasing topologies when raw pointers or shared refs permit aliasing
            allow_aliasing = False
            if len(roots) == 2 and roots[0]["c_type"] == roots[1]["c_type"]:
                both_safe_mut = any(rt["rust_form"] in {"ref_option_box", "option_ref", "ref", "option_box", "box"} and rt["mutable"] for rt in roots)
                if not both_safe_mut:
                    allow_aliasing = True
            elif graph_kind == "nested_heap" and roots[0]["rust_form"] == "raw":
                # Check if two sibling child pointers share the same target type
                cps = roots[0]["struct_map"]["child_ptrs"]
                if len(cps) >= 2 and any(cps[i]["c_target"] == cps[j]["c_target"] for i in range(len(cps)) for j in range(i + 1, len(cps))):
                    allow_aliasing = True
            # Detect whether function allocates or frees heap nodes
            body_text = (c.get("body", "") + "\n" + r.get("body", ""))
            uses_heap_lifecycle = bool(
                any(rt["owned"] for rt in roots)
                or ret_spec["kind"] == "graph_ptr"
                or re.search(r"\b(?:free|malloc|calloc|Box::new|Box::from_raw|Box::into_raw|drop)\b", body_text)
            )
            for s_map in s_orders:
                cidx = {p["name"]: p for p in c_scalars}
                ridx = {p["name"]: p for p in r_scalars}
                if any(_c_type(cidx[x["c_arg"]]["type"], cidx[x["c_arg"]].get("desugared_type", "")) != _scalar_type(ridx[x["rust_arg"]]["type"], "Rust") for x in s_map):
                    continue
                rel = {
                    "kind": "bounded_heap_graph",
                    "graph_kind": graph_kind,
                    "roots": roots,
                    "scalars": s_map,
                    "return": ret_spec,
                    "max_nodes": max_nodes,
                    "loop_bound": loop_bound,
                    "allow_aliasing": allow_aliasing,
                    "heap_lifecycle": uses_heap_lifecycle,
                }
                if rel not in answers:
                    answers.append(rel)
                if len(answers) >= limit:
                    return answers
        return answers
    except (ValueError, TypeError, KeyError, OSError):
        return []


def plan(c: dict, r: dict, rel: dict, crate_context: bool = False) -> dict:
    from .verify import _c_type, _scalar_type

    req = {"kind", "graph_kind", "roots", "scalars", "return", "max_nodes", "loop_bound"}
    opt = {"allow_aliasing", "heap_lifecycle"}
    if not isinstance(rel, dict) or not req.issubset(set(rel)) or not set(rel).issubset(req | opt) or rel["kind"] != "bounded_heap_graph":
        raise ValueError("invalid bounded_heap_graph relation schema")
    if rel["graph_kind"] not in {"singly_linked_list", "doubly_linked_list", "binary_tree", "nested_heap"}:
        raise ValueError("unsupported graph_kind")
    if type(rel["max_nodes"]) != int or not 1 <= rel["max_nodes"] <= 4:
        raise ValueError("heap graph max_nodes must be 1..4")
    if type(rel["loop_bound"]) != int or not 1 <= rel["loop_bound"] <= 64:
        raise ValueError("invalid loop_bound")
    roots = rel["roots"]
    if not 1 <= len(roots) <= 2:
        raise ValueError("bounded_heap_graph supports 1..2 roots")
    r_cnames = {rt["c_arg"] for rt in roots}
    r_rnames = {rt["rust_arg"] for rt in roots}
    c_sc = [p for p in c["params"] if p["name"] not in r_cnames]
    r_sc = [p for p in r["params"] if p["name"] not in r_rnames]
    ct = [_c_type(p["type"], p.get("desugared_type", "")) for p in c_sc]
    rt = [_scalar_type(p["type"], "Rust") for p in r_sc]
    cnames = [p["name"] for p in c_sc]
    smap = {x["rust_arg"]: x["c_arg"] for x in rel["scalars"]}
    perm = [cnames.index(smap[p["name"]]) for p in r_sc]
    return {"c_scalar": c_sc, "r_scalar": r_sc, "c_types": ct, "r_types": rt, "output": "u64", "permutation": perm}


def _two_lists(roots, bound, allow_alias):
    """Every finite acyclic pair is two disjoint prefixes and one shared suffix.

    Allocate one physical node per logical identity. Nullable roots are
    independent. An exclusive Rust owner cannot share a suffix.
    """
    if roots[0]['struct_map'] != roots[1]['struct_map']:
        raise ValueError("heterogeneous list roots require different node layouts")
    if allow_alias and any(rt.get('owned') or
            (rt['rust_form'] != 'raw' and rt.get('mutable')) for rt in roots):
        raise ValueError("shared suffix violates separation of exclusive roots")
    labels = {(0,0,0):'empty_empty',(0,1,0):'empty_len1',(1,0,0):'len1_empty',
              (1,1,0):'disjoint_1_1',(2,1,0):'disjoint_2_1',(0,0,2):'aliased_roots_2',
              (1,1,1):'shared_tail_3'}
    order={key:i for i,key in enumerate(labels)}
    cases=[]
    for total in range(bound+1):
        for tail in range(total+1 if allow_alias else 1):
            for left in range(total-tail+1):
                right=total-left-tail
                paths=[list(range(left)),list(range(left,left+right))]
                shared=list(range(left+right,total))
                heads=[(prefix+shared+[None])[0] for prefix in paths]
                if any(h is None and not r['nullable'] for h,r in zip(heads,roots)):
                    continue
                edges=[]
                for chain,after in [(paths[0],shared[:1]),(paths[1],shared[:1]),(shared,[])]:
                    edges.extend((i,0,j) for i,j in zip(chain,chain[1:]+after+[None]))
                key=left,right,tail
                cases.append((order.get(key,99),dict(label=labels.get(key,f'prefix_{left}_{right}_suffix_{tail}'),
                    mode='aliased' if tail else 'nullable' if None in heads else 'disjoint',
                    nodes=total,edges=edges,root_nodes=heads)))
    return [t for _,t in sorted(cases,key=lambda item:item[0])]


def topologies(rel: dict) -> list[dict]:
    """Enumerate explicit bounded graph topologies for the declared graph_kind and aliasing policy."""
    gkind = rel["graph_kind"]
    roots = rel["roots"]
    max_n = rel["max_nodes"]
    allow_alias = bool(rel.get("allow_aliasing", False))
    out = []

    if gkind == "singly_linked_list":
        if len(roots) == 1:
            if roots[0].get("nullable", True):
                out.append({"label": "empty", "mode": "nullable", "nodes": 0, "edges": [], "root_nodes": [None]})
            for n in range(1, max_n + 1):
                edges = [(i, 0, i + 1 if i + 1 < n else None) for i in range(n)]
                out.append({"label": f"len_{n}", "mode": "disjoint", "nodes": n, "edges": edges, "root_nodes": [0]})
        else:
            out.extend(_two_lists(roots,max_n,allow_alias))
    elif gkind == "doubly_linked_list":
        # self_ptrs ordered as [0=prev, 1=next]
        if len(roots) == 1:
            if roots[0].get("nullable", True):
                out.append({"label": "empty", "mode": "nullable", "nodes": 0, "edges": [], "root_nodes": [None]})
            for n in range(1, max_n + 1):
                edges = []
                for i in range(n):
                    edges.append((i, 0, i - 1 if i > 0 else None))
                    edges.append((i, 1, i + 1 if i + 1 < n else None))
                out.append({"label": f"dlen_{n}", "mode": "disjoint", "nodes": n, "edges": edges, "root_nodes": [0]})
        else:
            out.append({"label": "disjoint_d1_d1", "mode": "disjoint", "nodes": 2, "edges": [(0, 0, None), (0, 1, None), (1, 0, None), (1, 1, None)], "root_nodes": [0, 1]})
            if allow_alias:
                out.append({"label": "aliased_dlen_2", "mode": "aliased", "nodes": 2, "edges": [(0, 0, None), (0, 1, 1), (1, 0, 0), (1, 1, None)], "root_nodes": [0, 0]})
                if max_n >= 3:
                    # root0 = head (n0), root1 = middle (n1) in n0 <-> n1 <-> n2
                    out.append({"label": "interior_alias_3", "mode": "aliased", "nodes": 3,
                                "edges": [(0, 0, None), (0, 1, 1), (1, 0, 0), (1, 1, 2), (2, 0, 1), (2, 1, None)],
                                "root_nodes": [0, 1]})
    elif gkind == "binary_tree":
        if max_n > 3 and len(roots)==1:
            raise ValueError("tree observation requires depth at most three")
        # self_ptrs: [0=left, 1=right]
        if len(roots) == 1:
            if roots[0].get("nullable", True):
                out.append({"label": "empty", "mode": "nullable", "nodes": 0, "edges": [], "root_nodes": [None]})
            out.append({"label": "leaf", "mode": "disjoint", "nodes": 1, "edges": [(0, 0, None), (0, 1, None)], "root_nodes": [0]})
            if max_n >= 2:
                out.append({"label": "left_only", "mode": "disjoint", "nodes": 2, "edges": [(0, 0, 1), (0, 1, None), (1, 0, None), (1, 1, None)], "root_nodes": [0]})
                out.append({"label": "right_only", "mode": "disjoint", "nodes": 2, "edges": [(0, 0, None), (0, 1, 1), (1, 0, None), (1, 1, None)], "root_nodes": [0]})
            if max_n >= 3:
                out.append({"label": "full_3", "mode": "disjoint", "nodes": 3, "edges": [(0, 0, 1), (0, 1, 2), (1, 0, None), (1, 1, None), (2, 0, None), (2, 1, None)], "root_nodes": [0]})
                out.append({"label": "chain_left_2", "mode": "disjoint", "nodes": 3, "edges": [(0, 0, 1), (0, 1, None), (1, 0, 2), (1, 1, None), (2, 0, None), (2, 1, None)], "root_nodes": [0]})
                for side in (0,1):
                    edges=[(i,j,i+1 if (i==0 and j==side) or (i==1 and j!=side) else None)
                           for i in range(3) for j in range(2)]
                    out.append(dict(label=f"zigzag_{side}",mode="disjoint",nodes=3,edges=edges,root_nodes=[0]))
                out.append({"label": "chain_right_2", "mode": "disjoint", "nodes": 3, "edges": [(0, 0, None), (0, 1, 1), (1, 0, None), (1, 1, 2), (2, 0, None), (2, 1, None)], "root_nodes": [0]})
        else:
            out.append({"label": "disjoint_leaves", "mode": "disjoint", "nodes": 2, "edges": [(0, 0, None), (0, 1, None), (1, 0, None), (1, 1, None)], "root_nodes": [0, 1]})
            if allow_alias:
                out.append({"label": "aliased_tree_leaf", "mode": "aliased", "nodes": 1, "edges": [(0, 0, None), (0, 1, None)], "root_nodes": [0, 0]})
                if max_n >= 3:
                    out.append({"label": "shared_subtree_3", "mode": "aliased", "nodes": 3, "edges": [(0, 0, 2), (0, 1, None), (1, 0, None), (1, 1, 2), (2, 0, None), (2, 1, None)], "root_nodes": [0, 1]})
    elif gkind == "nested_heap":
        if len(roots)!=1:
            raise ValueError("nested heap adapter requires one complete root")
        # Non-recursive nested heap structure (depth <= 3)
        smap = roots[0]["struct_map"]
        # Full non-null nested chain
        out.append({"label": "nested_full", "mode": "disjoint", "null_fields": [], "aliased_children": None, "root_null": False})
        if roots[0].get("nullable", True):
            out.append({"label": "root_null", "mode": "nullable", "null_fields": [], "aliased_children": None, "root_null": True})
        for cp in smap["child_ptrs"]:
            if cp["rust_form"] != "box":
                out.append({"label": f"null_{cp['c_field']}", "mode": "nullable", "null_fields": [cp["c_field"]], "aliased_children": None, "root_null": False})
        if allow_alias:
            cps = smap["child_ptrs"]
            for i in range(len(cps)):
                for j in range(i + 1, len(cps)):
                    if cps[i]["c_target"] == cps[j]["c_target"]:
                        out.append({"label": f"aliased_{cps[i]['c_field']}_{cps[j]['c_field']}", "mode": "aliased", "null_fields": [], "aliased_children": [i, j], "root_null": False})
                        break
    return [t for t in out if t.get("nodes",0)<=max_n]


def contract(rel: dict) -> dict:
    topos = topologies(rel)
    obj = {
        "schema_version": 1,
        "kind": "bounded_heap_graph",
        "graph_kind": rel["graph_kind"],
        "max_nodes": rel["max_nodes"],
        "topologies": [t["label"] for t in topos],
        "aliasing_checked": any(t.get("mode")=="aliased" for t in topos),
        "topology_scope": "Only enumerated cases. No extrapolation beyond this list.",
        "obligations": topos,
        "heap_lifecycle_checked": bool(rel.get("heap_lifecycle", False)),
        "memory": {
            "policy": f"bounded_{rel['graph_kind']}_heap_graph",
            "nonnull": not any(rt.get("nullable", True) for rt in rel["roots"]),
            "aliasing": "disjoint and shared/aliased bounded graph topologies" if rel.get("allow_aliasing") else "disjoint owned/borrowed bounded graph topologies",
            "max_nodes": rel["max_nodes"],
            "safety_checks": ["use_after_free", "double_free", "uninitialized_read", "null_dereference", "out_of_bounds"],
        },
        "observations": ["exact return value", "all reachable post-state node scalar fields", "canonical post-state graph edges"],
        "termination": {"policy": "all bounded inputs terminate within loop and recursion bounds", "block_repeat_bound": rel["loop_bound"]},
        "excludes": ["unbounded heap graphs (>max_nodes)", "unmodeled pointer cycles", "whole-repository equivalence"],
        "relation": rel,
    }
    obj["sha256"] = hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()
    return obj


def _nested_adapters(c: dict, r: dict, cpath: Path, rpath: Path, rel: dict, topo: dict, crate_context: bool):
    """Generate layout-independent C & Rust adapters for nested heap structures (Outer -> Inner -> Leaf)."""
    from .verify import C_CANONICAL
    from .external_crate import NAME

    spec = plan(c, r, rel, crate_context)
    rt0 = rel["roots"][0]
    smap = rt0["struct_map"]
    ct = spec["c_types"]
    null_fields = set(topo.get("null_fields", []))
    aliased = topo.get("aliased_children")
    root_null = bool(topo.get("root_null", False))
    heap_life = bool(rel.get("heap_lifecycle", False))

    # Assign logical buffer offsets for every scalar field across root + nested children
    layout = []
    offset = 0
    def assign(node_map, prefix: str):
        nonlocal offset
        for sf in node_map["scalars"]:
            w = _width(sf["type"])
            layout.append({"path": prefix + sf["c_field"], "c_field": sf["c_field"], "rust_field": sf["rust_field"], "type": sf["type"], "rust_nominal": sf["rust_nominal"], "offset": offset, "width": w})
            offset += w
        for cp in node_map["child_ptrs"]:
            assign(cp["child_map"], prefix + cp["c_field"] + ".")

    assign(smap, "")
    # Reserve presence byte per nullable child + root
    pres_offset = offset
    pres_count = 1 + len(smap["child_ptrs"])
    total_bytes = max(1, pres_offset + pres_count)

    # C adapter
    pre = '#include <stdint.h>\n#include <stdbool.h>\n#include <stdlib.h>\n#include <stddef.h>\n#include ' + json.dumps(str(cpath)) + '\n'
    cinit = []
    cfinal = []
    cfree = []
    c_vars = {}

    def build_c_node(node_map, var: str, prefix: str, use_malloc: bool):
        ctype = node_map["c_type"]
        if use_malloc:
            cinit.append(f'{ctype} *{var} = ({ctype}*)malloc(sizeof({ctype})); if (!{var}) return 0;')
            acc = f'{var}->'
        else:
            cinit.append(f'{ctype} {var}_val; {ctype} *{var} = &{var}_val;')
            acc = f'{var}->'
        for sf in node_map["scalars"]:
            item = next(x for x in layout if x["path"] == prefix + sf["c_field"])
            if sf["type"] == "bool":
                cinit.append(f'{acc}{sf["c_field"]} = (logical[{item["offset"]}] & 1) != 0;')
            else:
                cinit.append(f'__builtin_memcpy(&{acc}{sf["c_field"]}, logical + {item["offset"]}, {item["width"]});')
        child_vars = []
        for ci, cp in enumerate(node_map["child_ptrs"]):
            cname = f'{var}_c{ci}'
            if cp["c_field"] in null_fields:
                cinit.append(f'{ctype} *{cname}_unused = 0; (void){cname}_unused;')
                cinit.append(f'{acc}{cp["c_field"]} = NULL;')
                child_vars.append((cp, None))
            elif aliased and ci == aliased[1]:
                ref_var = child_vars[aliased[0]][1]
                cinit.append(f'{acc}{cp["c_field"]} = {ref_var};')
                child_vars.append((cp, ref_var))
            else:
                build_c_node(cp["child_map"], cname, prefix + cp["c_field"] + ".", use_malloc)
                cinit.append(f'{acc}{cp["c_field"]} = {cname};')
                child_vars.append((cp, cname))
        c_vars[var] = (node_map, child_vars)

    if root_null:
        cinit.append(f'{smap["c_type"]} *root0 = NULL;')
    else:
        build_c_node(smap, "root0", "", heap_life)

    c_call_map = {rt0["c_arg"]: "root0"}
    for i, p in enumerate(spec["c_scalar"]):
        c_call_map[p["name"]] = f"arg{i}"
    ccall = f'{c["name"]}(' + ", ".join(c_call_map[p["name"]] for p in c["params"]) + ")"
    if rel["return"]["kind"] == "void":
        cstmt = f'{ccall}; uint64_t answer = 0;'
    else:
        cstmt = f'uint64_t answer = (uint64_t)({ccall});'

    # Observe post-state if not consumed/freed
    if not rt0.get("owned", False) and not root_null:
        cfinal.append(f'logical[{pres_offset}] = (root0 != NULL) ? 1 : 0;')
        def obs_c(node_map, expr: str, prefix: str, p_idx_base: int):
            for sf in node_map["scalars"]:
                item = next(x for x in layout if x["path"] == prefix + sf["c_field"])
                if sf["type"] == "bool":
                    cfinal.append(f'logical[{item["offset"]}] = ({expr}->{sf["c_field"]}) ? 1 : 0;')
                else:
                    cfinal.append(f'__builtin_memcpy(logical + {item["offset"]}, &{expr}->{sf["c_field"]}, {item["width"]});')
            for ci, cp in enumerate(node_map["child_ptrs"]):
                cfinal.append(f'logical[{p_idx_base + ci}] = ({expr}->{cp["c_field"]} != NULL) ? 1 : 0;')
                cfinal.append(f'if ({expr}->{cp["c_field"]} != NULL) {{')
                obs_c(cp["child_map"], f'({expr}->{cp["c_field"]})', prefix + cp["c_field"] + ".", p_idx_base + len(node_map["child_ptrs"]))
                cfinal.append('}')
        obs_c(smap, "root0", "", pres_offset + 1)
        if heap_life:
            # Free non-aliased malloc'd nodes cleanly
            freed = set()
            def emit_free(var: str):
                _, cvars = c_vars[var]
                for _, cv in cvars:
                    if cv and cv not in freed:
                        emit_free(cv)
                if var not in freed:
                    freed.add(var)
                    cfree.append(f'free({var});')
            emit_free("root0")

    cps = ["uint8_t *logical"] + [f"{C_CANONICAL[t]} arg{i}" for i, t in enumerate(ct)]
    ctext = pre + "uint64_t automatch_entry(" + ", ".join(cps) + ") {\n" + "\n".join(cinit) + "\n" + cstmt + "\n" + "\n".join(cfinal) + "\n" + "\n".join(cfree) + "\nreturn answer;\n}\n"

    # Rust adapter
    rinit = []
    rfinal = []
    rdrop = []
    is_raw_rust = rt0["rust_form"] == "raw"

    def build_r_expr(node_map, var: str, prefix: str, raw_mode: bool):
        field_inits = []
        for sf in node_map["scalars"]:
            item = next(x for x in layout if x["path"] == prefix + sf["c_field"])
            off, w, ty, nom = item["offset"], item["width"], item["type"], item["rust_nominal"]
            if ty == "bool":
                expr = f"(bytes[{off}] & 1) != 0"
            elif ty == "f64":
                expr = f"f64::from_bits(u64::from_le_bytes(bytes[{off}..{off+8}].try_into().unwrap()))"
            else:
                expr = f"({ty}::from_le_bytes(bytes[{off}..{off+w}].try_into().unwrap()) as {nom})"
            field_inits.append(f"{sf['rust_field']}: {expr}")
        c_local_vars = []
        for ci, cp in enumerate(node_map["child_ptrs"]):
            cname = f"{var}_c{ci}"
            if cp["c_field"] in null_fields:
                if cp["rust_form"].startswith("raw_"):
                    c_expr = "core::ptr::null_mut()" if cp["rust_form"] == "raw_mut" else "core::ptr::null()"
                else:
                    c_expr = "None"
                c_local_vars.append((cp, None))
            elif aliased and ci == aliased[1]:
                ref_c = c_local_vars[aliased[0]][1]
                c_expr = ref_c
                c_local_vars.append((cp, ref_c))
            else:
                build_r_expr(cp["child_map"], cname, prefix + cp["c_field"] + ".", cp["rust_form"].startswith("raw_"))
                if cp["rust_form"] == "box":
                    c_expr = f"Box::new({cname})"
                elif cp["rust_form"] == "option_box":
                    c_expr = f"Some(Box::new({cname}))"
                elif cp["rust_form"] == "raw_mut":
                    c_expr = f"{cname}_ptr"
                else:
                    c_expr = f"{cname}_ptr as *const _"
                c_local_vars.append((cp, f"{cname}_ptr" if cp["rust_form"].startswith("raw_") else cname))
            field_inits.append(f"{cp['rust_field']}: {c_expr}")
        rinit.append(f"let mut {var} = {node_map['rust_type']} {{ " + ", ".join(field_inits) + " };")
        if raw_mode:
            if heap_life:
                rinit.append(f"let {var}_ptr = Box::into_raw(Box::new({var}));")
            else:
                rinit.append(f"let {var}_ptr: *mut {node_map['rust_type']} = &mut {var};")

    if root_null:
        if rt0["rust_form"] == "raw":
            rinit.append(f"let root0_arg: *{'mut' if rt0['mutable'] else 'const'} {smap['rust_type']} = core::ptr::null{'_mut' if rt0['mutable'] else ''}();")
        else:
            rinit.append(f"let mut root0_arg: Option<Box<{smap['rust_type']}>> = None;")
    else:
        build_r_expr(smap, "root0", "", is_raw_rust)
        if rt0["rust_form"] == "box":
            rinit.append("let root0_arg = Box::new(root0);")
        elif rt0["rust_form"] == "option_box":
            rinit.append("let root0_arg = Some(Box::new(root0));")
        elif rt0["rust_form"] == "ref_option_box":
            rinit.append("let mut root0_box = Some(Box::new(root0));")
            rinit.append(f"let root0_arg = &{'mut ' if rt0['mutable'] else ''}root0_box;")
        elif rt0["rust_form"] == "ref":
            rinit.append(f"let root0_arg = &{'mut ' if rt0['mutable'] else ''}root0;")
        elif rt0["rust_form"] == "option_ref":
            rinit.append(f"let root0_arg = Some(&{'mut ' if rt0['mutable'] else ''}root0);")
        else:
            rinit.append(f"let root0_arg = root0_ptr{' as *const _' if not rt0['mutable'] else ''};")

    r_call_map = {rt0["rust_arg"]: "root0_arg"}
    for p, j in zip(spec["r_scalar"], spec["permutation"]):
        r_call_map[p["name"]] = f"arg{j}" + (f" as {p['type']}" if p["type"] in {"usize", "isize"} else "")
    target = r["qualified_name"] if r.get("scope_kinds") == ["impl"] else r["name"]
    rcall = f"{target}(" + ", ".join(r_call_map[p["name"]] for p in r["params"]) + ")"
    if rel["return"]["kind"] == "void":
        rstmt = f"{'unsafe { ' + rcall + ' }' if is_raw_rust else rcall}; let answer = 0u64;"
    else:
        rstmt = f"let answer = ({'unsafe { ' + rcall + ' }' if is_raw_rust else rcall}) as u64;"

    if not rt0.get("owned", False) and not root_null:
        rfinal.append(f"bytes[{pres_offset}] = 1;")
        def obs_r(node_map, expr: str, prefix: str, p_idx_base: int, raw_mode: bool):
            for sf in node_map["scalars"]:
                item = next(x for x in layout if x["path"] == prefix + sf["c_field"])
                off, w, ty = item["offset"], item["width"], item["type"]
                facc = f"unsafe {{ (*{expr}).{sf['rust_field']} }}" if raw_mode else f"{expr}.{sf['rust_field']}"
                if ty == "bool":
                    rfinal.append(f"bytes[{off}] = if {facc} {{ 1 }} else {{ 0 }};")
                elif ty == "f64":
                    rfinal.append(f"bytes[{off}..{off+8}].copy_from_slice(&({facc}).to_bits().to_le_bytes());")
                else:
                    rfinal.append(f"bytes[{off}..{off+w}].copy_from_slice(&(({facc}) as {ty}).to_le_bytes());")
            for ci, cp in enumerate(node_map["child_ptrs"]):
                facc = f"unsafe {{ (*{expr}).{cp['rust_field']} }}" if raw_mode else f"{expr}.{cp['rust_field']}"
                if cp["rust_form"] == "box":
                    rfinal.append(f"bytes[{p_idx_base + ci}] = 1;")
                    obs_r(cp["child_map"], f"(*{facc})", prefix + cp["c_field"] + ".", p_idx_base + len(node_map["child_ptrs"]), False)
                elif cp["rust_form"] == "option_box":
                    rfinal.append(f"if let Some(ref ch_{ci}) = {facc} {{ bytes[{p_idx_base + ci}] = 1;")
                    obs_r(cp["child_map"], f"(**ch_{ci})", prefix + cp["c_field"] + ".", p_idx_base + len(node_map["child_ptrs"]), False)
                    rfinal.append(f"}} else {{ bytes[{p_idx_base + ci}] = 0; }}")
                else:
                    rfinal.append(f"if !({facc}).is_null() {{ bytes[{p_idx_base + ci}] = 1;")
                    obs_r(cp["child_map"], f"({facc})", prefix + cp["c_field"] + ".", p_idx_base + len(node_map["child_ptrs"]), True)
                    rfinal.append(f"}} else {{ bytes[{p_idx_base + ci}] = 0; }}")
        root_expr = "root0_ptr" if is_raw_rust else ("(**root0_box.as_ref().unwrap())" if rt0["rust_form"] == "ref_option_box" else "root0")
        obs_r(smap, root_expr, "", pres_offset + 1, is_raw_rust)

    scalar_params = [f"arg{i}: {t}" for i, t in enumerate(ct)]
    scalar_names = [f"arg{i}" for i in range(len(ct))]
    safe = f"pub fn {NAME}(" + ", ".join([f"mut bytes: [u8; {total_bytes}]"] + scalar_params) + f") -> (u64, [u8; {total_bytes}]) {{\n" + "\n".join(rinit) + "\n" + rstmt + "\n" + "\n".join(rfinal) + "\n" + "\n".join(rdrop) + "\n(answer, bytes)\n}\n"
    outer = f'#[no_mangle]\npub extern "C" fn automatch_entry(' + ", ".join(["logical: *mut u8"] + scalar_params) + ") -> u64 {\n"
    outer += f"let bytes = unsafe {{ core::ptr::read_unaligned(logical.cast::<[u8; {total_bytes}]>()) }};\n"
    outer += f"let (answer, bytes) = subject::{NAME}(" + ", ".join(["bytes"] + scalar_names) + ");\n"
    outer += f"unsafe {{ core::ptr::write_unaligned(logical.cast::<[u8; {total_bytes}]>(), bytes) }}; answer\n}}\n"
    standalone = "mod subject {\ninclude!(" + json.dumps(str(rpath)) + ");\n" + safe + "}\n" + outer
    spec["allocations"] = [{"bytes": total_bytes, "elements": total_bytes, "element": "u8", "mutable": True}]
    spec["external"] = {"safe_bridge": safe, "outer_bridge": outer}
    return ctext, standalone, spec


def adapters(c: dict, r: dict, cpath: Path, rpath: Path, rel: dict, topo: dict, crate_context: bool):
    """Generate layout-independent C & Rust adapters for bounded linked-list, tree, and nested heap graphs."""
    if rel["graph_kind"] == "nested_heap":
        return _nested_adapters(c, r, cpath, rpath, rel, topo, crate_context)

    from .verify import C_CANONICAL
    from .external_crate import NAME

    spec = plan(c, r, rel, crate_context)
    ct = spec["c_types"]
    roots = rel["roots"]
    smap = roots[0]["struct_map"]
    gkind = rel["graph_kind"]
    n_nodes = topo["nodes"]
    edges = topo["edges"]
    root_nodes = topo["root_nodes"]
    scalars = smap["scalars"]
    self_ptrs = smap["self_ptrs"]
    n_ptrs = len(self_ptrs)
    ret_kind = rel["return"]["kind"]
    is_raw = any(rt["rust_form"] == "raw" for rt in roots) or any(sp["rust_form"].startswith("raw_") for sp in self_ptrs)
    use_heap = bool(rel.get("heap_lifecycle", False)) and not is_raw
    c_type = smap["c_type"]
    r_type = smap["rust_type"]

    # Logical buffer layout:
    # For each initial node i in 0..n_nodes-1: scalar bytes + n_ptrs edge tag bytes
    # Plus for graph_ptr returns (or post-state chain traversal): (max_nodes + 1) observation slots (1 presence + scalar bytes)
    node_scalar_bytes = sum(_width(sf["type"]) for sf in scalars)
    per_node_bytes = node_scalar_bytes + n_ptrs
    obs_slots = rel["max_nodes"] + 1 if ret_kind == "graph_ptr" else 0
    per_obs_slot = 1 + node_scalar_bytes
    safe_bt_bfs = (gkind == "binary_tree" and len(roots) == 1 and not is_raw and not any(rt["owned"] for rt in roots) and ret_kind != "graph_ptr" and n_nodes > 0)
    node_area_slots = max(n_nodes, 7) if safe_bt_bfs else n_nodes
    total_bytes = max(1, node_area_slots * per_node_bytes + obs_slots * per_obs_slot)

    def node_sf_offset(ni: int, si: int) -> int:
        return ni * per_node_bytes + sum(_width(scalars[k]["type"]) for k in range(si))

    def node_edge_offset(ni: int, pi: int) -> int:
        return ni * per_node_bytes + node_scalar_bytes + pi

    def obs_slot_offset(slot: int) -> int:
        return node_area_slots * per_node_bytes + slot * per_obs_slot

    # Build edge lookup (ni, pi) -> target_ni | None
    edge_map = {(ni, pi): tgt for ni, pi, tgt in edges}

    # ── C ADAPTER ───────────────────────────────────────────────────────────
    pre = '#include <stdint.h>\n#include <stdbool.h>\n#include <stdlib.h>\n#include <stddef.h>\n#include ' + json.dumps(str(cpath)) + '\n'
    cinit = []
    cfinal = []
    cfree = []
    if n_nodes > 0:
        if use_heap:
            for i in range(n_nodes):
                cinit.append(f'{c_type} *n{i} = ({c_type}*)malloc(sizeof({c_type})); if (!n{i}) return 0;')
        else:
            for i in range(n_nodes):
                cinit.append(f'{c_type} n{i}_s; {c_type} *n{i} = &n{i}_s;')
        for i in range(n_nodes):
            for si, sf in enumerate(scalars):
                off = node_sf_offset(i, si)
                w = _width(sf["type"])
                if sf["type"] == "bool":
                    cinit.append(f'n{i}->{sf["c_field"]} = (logical[{off}] & 1) != 0;')
                else:
                    cinit.append(f'__builtin_memcpy(&n{i}->{sf["c_field"]}, logical + {off}, {w});')
            for pi, sp in enumerate(self_ptrs):
                tgt = edge_map.get((i, pi))
                cinit.append(f'n{i}->{sp["c_field"]} = {"NULL" if tgt is None else f"n{tgt}"};')
    c_call_map = {}
    for ri, (rt, rnode) in enumerate(zip(roots, root_nodes)):
        c_call_map[rt["c_arg"]] = "NULL" if rnode is None else f"n{rnode}"
    for i, p in enumerate(spec["c_scalar"]):
        c_call_map[p["name"]] = f"arg{i}"
    ccall = f'{c["name"]}(' + ", ".join(c_call_map[p["name"]] for p in c["params"]) + ")"
    if ret_kind == "void":
        cstmt = f'{ccall}; uint64_t answer = 0;'
    elif ret_kind == "scalar":
        cstmt = f'uint64_t answer = (uint64_t)({ccall});'
    else:
        cstmt = f'{c_type} *ret_head = {ccall}; uint64_t answer = (ret_head != NULL) ? 1 : 0;'

    if ret_kind == "graph_ptr":
        # Observe returned bounded list/tree chain up to max_nodes + 1 nodes
        if gkind in {"singly_linked_list", "doubly_linked_list"}:
            next_f = self_ptrs[-1]["c_field"]
            cfinal.append(f'{c_type} *cur_c = ret_head;')
            for slot in range(obs_slots):
                base_o = obs_slot_offset(slot)
                cfinal.append(f'if (cur_c != NULL) {{ logical[{base_o}] = 1;')
                so = base_o + 1
                for sf in scalars:
                    w = _width(sf["type"])
                    if sf["type"] == "bool":
                        cfinal.append(f'  logical[{so}] = cur_c->{sf["c_field"]} ? 1 : 0;')
                    else:
                        cfinal.append(f'  __builtin_memcpy(logical + {so}, &cur_c->{sf["c_field"]}, {w});')
                    so += w
                cfinal.append(f'  {c_type} *nxt_c = cur_c->{next_f};')
                if use_heap:
                    cfinal.append('  free(cur_c);')
                cfinal.append('  cur_c = nxt_c;')
                cfinal.append(f'}} else {{ __builtin_memset(logical + {base_o}, 0, {per_obs_slot}); }}')
        else:
            # Binary tree return: observe root, left, right, left->left
            lf, rf = self_ptrs[0]["c_field"], self_ptrs[1]["c_field"]
            cfinal.append(f'{c_type} *t_slots[4]; t_slots[0] = ret_head;')
            cfinal.append(f't_slots[1] = t_slots[0] ? t_slots[0]->{lf} : NULL;')
            cfinal.append(f't_slots[2] = t_slots[0] ? t_slots[0]->{rf} : NULL;')
            cfinal.append(f't_slots[3] = t_slots[1] ? t_slots[1]->{lf} : NULL;')
            for slot in range(min(4, obs_slots)):
                base_o = obs_slot_offset(slot)
                cfinal.append(f'if (t_slots[{slot}] != NULL) {{ logical[{base_o}] = 1;')
                so = base_o + 1
                for sf in scalars:
                    w = _width(sf["type"])
                    if sf["type"] == "bool":
                        cfinal.append(f'  logical[{so}] = t_slots[{slot}]->{sf["c_field"]} ? 1 : 0;')
                    else:
                        cfinal.append(f'  __builtin_memcpy(logical + {so}, &t_slots[{slot}]->{sf["c_field"]}, {w});')
                    so += w
                cfinal.append(f'}} else {{ __builtin_memset(logical + {base_o}, 0, {per_obs_slot}); }}')
            if use_heap:
                for slot in reversed(range(min(4, obs_slots))):
                    cfinal.append(f'if (t_slots[{slot}]) free(t_slots[{slot}]);')
    elif not any(rt["owned"] for rt in roots):
        # Observe post-state scalar fields + canonical pointer edges for every node
        if is_raw:
            def ptr_tag_expr(pexpr: str) -> str:
                e = f'(({pexpr}) == NULL ? (uint8_t)0'
                for k in range(n_nodes):
                    e += f' : ({pexpr}) == n{k} ? (uint8_t){k + 1}'
                e += ' : (uint8_t)254)'
                return e
            for i in range(n_nodes):
                for si, sf in enumerate(scalars):
                    off = node_sf_offset(i, si)
                    w = _width(sf["type"])
                    if sf["type"] == "bool":
                        cfinal.append(f'logical[{off}] = n{i}->{sf["c_field"]} ? 1 : 0;')
                    else:
                        cfinal.append(f'__builtin_memcpy(logical + {off}, &n{i}->{sf["c_field"]}, {w});')
                for pi, sp in enumerate(self_ptrs):
                    sp_cf = sp["c_field"]
                    cfinal.append(f'logical[{node_edge_offset(i, pi)}] = {ptr_tag_expr(f"n{i}->{sp_cf}")};')
        else:
            # Safe owned/borrowed Option<Box<T>> traversal from root(s) to match layout-independent Rust traversal
            def emit_c_obs_tree(r_expr: str, node_ids: list[int]):
                if gkind == "singly_linked_list":
                    nf = self_ptrs[0]["c_field"]
                    cfinal.append(f'{c_type} *obs_cur = {r_expr};')
                    for idx_k, ni in enumerate(node_ids):
                        cfinal.append(f'if (obs_cur != NULL) {{')
                        for si, sf in enumerate(scalars):
                            off = node_sf_offset(ni, si)
                            w = _width(sf["type"])
                            if sf["type"] == "bool":
                                cfinal.append(f'  logical[{off}] = obs_cur->{sf["c_field"]} ? 1 : 0;')
                            else:
                                cfinal.append(f'  __builtin_memcpy(logical + {off}, &obs_cur->{sf["c_field"]}, {w});')
                        cfinal.append(f'  logical[{node_edge_offset(ni, 0)}] = (obs_cur->{nf} != NULL) ? 1 : 0;')
                        cfinal.append(f'  obs_cur = obs_cur->{nf};')
                        cfinal.append('} else {')
                        cfinal.append(f'  __builtin_memset(logical + {ni * per_node_bytes}, 0, {per_node_bytes});')
                        cfinal.append('}')
                elif gkind == "binary_tree":
                    lf, rf = self_ptrs[0]["c_field"], self_ptrs[1]["c_field"]
                    # Canonical 7-slot depth-2 BFS traversal: (0=root, 1=L, 2=R, 3=LL, 4=LR, 5=RL, 6=RR)
                    # Handles arbitrary in-place structural mutations such as tree_mirror / rotations!
                    cfinal.append(f'{c_type} *bt_0 = {r_expr};')
                    cfinal.append(f'{c_type} *bt_1 = bt_0 ? bt_0->{lf} : NULL;')
                    cfinal.append(f'{c_type} *bt_2 = bt_0 ? bt_0->{rf} : NULL;')
                    cfinal.append(f'{c_type} *bt_3 = bt_1 ? bt_1->{lf} : NULL;')
                    cfinal.append(f'{c_type} *bt_4 = bt_1 ? bt_1->{rf} : NULL;')
                    cfinal.append(f'{c_type} *bt_5 = bt_2 ? bt_2->{lf} : NULL;')
                    cfinal.append(f'{c_type} *bt_6 = bt_2 ? bt_2->{rf} : NULL;')
                    for ni in range(7):
                        ex = f"bt_{ni}"
                        cfinal.append(f'if ({ex} != NULL) {{')
                        for si, sf in enumerate(scalars):
                            off = node_sf_offset(ni, si)
                            w = _width(sf["type"])
                            if sf["type"] == "bool":
                                cfinal.append(f'  logical[{off}] = {ex}->{sf["c_field"]} ? 1 : 0;')
                            else:
                                cfinal.append(f'  __builtin_memcpy(logical + {off}, &{ex}->{sf["c_field"]}, {w});')
                        cfinal.append(f'  logical[{node_edge_offset(ni, 0)}] = ({ex}->{lf} != NULL) ? 1 : 0;')
                        cfinal.append(f'  logical[{node_edge_offset(ni, 1)}] = ({ex}->{rf} != NULL) ? 1 : 0;')
                        cfinal.append('} else {')
                        cfinal.append(f'  __builtin_memset(logical + {ni * per_node_bytes}, 0, {per_node_bytes});')
                        cfinal.append('}')
            if len(roots) == 1 and root_nodes[0] is not None:
                emit_c_obs_tree(f"n{root_nodes[0]}", list(range(n_nodes)))
            elif len(roots) == 2:
                # Observe each node directly for disjoint 2-root safe graphs
                for i in range(n_nodes):
                    for si, sf in enumerate(scalars):
                        off = node_sf_offset(i, si)
                        w = _width(sf["type"])
                        if sf["type"] == "bool":
                            cfinal.append(f'logical[{off}] = n{i}->{sf["c_field"]} ? 1 : 0;')
                        else:
                            cfinal.append(f'__builtin_memcpy(logical + {off}, &n{i}->{sf["c_field"]}, {w});')
                    for pi, sp in enumerate(self_ptrs):
                        cfinal.append(f'logical[{node_edge_offset(i, pi)}] = (n{i}->{sp["c_field"]} != NULL) ? 1 : 0;')
        if use_heap:
            for i in range(n_nodes):
                cfree.append(f'free(n{i});')

    cps = ["uint8_t *logical"] + [f"{C_CANONICAL[t]} arg{i}" for i, t in enumerate(ct)]
    ctext = pre + "uint64_t automatch_entry(" + ", ".join(cps) + ") {\n" + "\n".join(cinit) + "\n" + cstmt + "\n" + "\n".join(cfinal) + "\n" + "\n".join(cfree) + "\nreturn answer;\n}\n"

    # ── RUST ADAPTER ────────────────────────────────────────────────────────
    rinit = []
    rfinal = []
    rdrop = []

    def r_scalar_read(ni: int, si: int, sf: dict) -> str:
        off, w, ty, nom = node_sf_offset(ni, si), _width(sf["type"]), sf["type"], sf["rust_nominal"]
        if ty == "bool":
            return f"(bytes[{off}] & 1) != 0"
        if ty == "f64":
            return f"f64::from_bits(u64::from_le_bytes(bytes[{off}..{off+8}].try_into().unwrap()))"
        return f"({ty}::from_le_bytes(bytes[{off}..{off+w}].try_into().unwrap()) as {nom})"

    if is_raw:
        # Raw pointer Rust graph (doubly linked lists, shared tails, aliased roots/subtrees)
        for i in range(n_nodes):
            inits = [f"{sf['rust_field']}: {r_scalar_read(i, si, sf)}" for si, sf in enumerate(scalars)]
            for sp in self_ptrs:
                inits.append(f"{sp['rust_field']}: {'core::ptr::null_mut()' if sp['rust_form'] == 'raw_mut' else 'core::ptr::null()'}")
            rinit.append(f"let mut n{i}_s = {r_type} {{ " + ", ".join(inits) + " };")
            rinit.append(f"let n{i}: *mut {r_type} = &mut n{i}_s;")
        for i in range(n_nodes):
            for pi, sp in enumerate(self_ptrs):
                tgt = edge_map.get((i, pi))
                if tgt is not None:
                    rhs = f"n{tgt}" + (" as *const _" if sp["rust_form"] == "raw_const" else "")
                    rinit.append(f"unsafe {{ (*n{i}).{sp['rust_field']} = {rhs}; }}")
        r_call_map = {}
        for rt, rnode in zip(roots, root_nodes):
            if rnode is None:
                r_call_map[rt["rust_arg"]] = f"core::ptr::null{'_mut' if rt['mutable'] else ''}()"
            else:
                r_call_map[rt["rust_arg"]] = f"n{rnode}" + (" as *const _" if not rt["mutable"] else "")
    else:
        # Safe idiomatic Option<Box<T>> / &Option<Box<T>> / &mut Option<Box<T>> / Option<&T>
        # Build nodes bottom-up so every child Option<Box<T>> is ready before its parent!
        built_order = list(reversed(range(n_nodes)))
        for i in built_order:
            inits = [f"{sf['rust_field']}: {r_scalar_read(i, si, sf)}" for si, sf in enumerate(scalars)]
            for pi, sp in enumerate(self_ptrs):
                tgt = edge_map.get((i, pi))
                inits.append(f"{sp['rust_field']}: {'None' if tgt is None else f'Some(b{tgt})'}")
            rinit.append(f"let b{i} = Box::new({r_type} {{ " + ", ".join(inits) + " });")
        r_call_map = {}
        for ri, (rt, rnode) in enumerate(zip(roots, root_nodes)):
            vname = f"root_opt_{ri}"
            rinit.append(f"let mut {vname}: Option<Box<{r_type}>> = {'None' if rnode is None else f'Some(b{rnode})'};")
            if rt["rust_form"] == "option_box":
                r_call_map[rt["rust_arg"]] = vname
            elif rt["rust_form"] == "ref_option_box":
                r_call_map[rt["rust_arg"]] = f"&{'mut ' if rt['mutable'] else ''}{vname}"
            elif rt["rust_form"] == "option_ref":
                r_call_map[rt["rust_arg"]] = f"{vname}.as_deref{'_mut' if rt['mutable'] else ''}()"
            elif rt["rust_form"] == "ref":
                r_call_map[rt["rust_arg"]] = f"&{'mut ' if rt['mutable'] else ''}**{vname}.as_{'mut' if rt['mutable'] else 'ref'}().unwrap()"
            else:
                r_call_map[rt["rust_arg"]] = f"{vname}.unwrap()"

    for p, j in zip(spec["r_scalar"], spec["permutation"]):
        r_call_map[p["name"]] = f"arg{j}" + (f" as {p['type']}" if p["type"] in {"usize", "isize"} else "")
    target = r["qualified_name"] if r.get("scope_kinds") == ["impl"] else r["name"]
    rcall = f"{target}(" + ", ".join(r_call_map[p["name"]] for p in r["params"]) + ")"
    call_wrapped = f"unsafe {{ {rcall} }}" if is_raw else rcall
    if ret_kind == "void":
        rstmt = f"{call_wrapped}; let answer = 0u64;"
    elif ret_kind == "scalar":
        rstmt = f"let answer = ({call_wrapped}) as u64;"
    else:
        if is_raw:
            rstmt = f"let ret_head = {call_wrapped}; let answer = if !ret_head.is_null() {{ 1u64 }} else {{ 0u64 }};"
        else:
            rstmt = f"let mut ret_head = {call_wrapped}; let answer = if ret_head.is_some() {{ 1u64 }} else {{ 0u64 }};"

    # Rust post-state observation + non-recursive Box peel cleanup
    def emit_r_scalar_write(expr: str, off: int, sf: dict, raw_deref: bool):
        facc = f"unsafe {{ (*{expr}).{sf['rust_field']} }}" if raw_deref else f"{expr}.{sf['rust_field']}"
        w, ty = _width(sf["type"]), sf["type"]
        if ty == "bool":
            return f"bytes[{off}] = if {facc} {{ 1 }} else {{ 0 }};"
        if ty == "f64":
            return f"bytes[{off}..{off+8}].copy_from_slice(&({facc}).to_bits().to_le_bytes());"
        return f"bytes[{off}..{off+w}].copy_from_slice(&(({facc}) as {ty}).to_le_bytes());"

    if ret_kind == "graph_ptr":
        if is_raw:
            if gkind in {"singly_linked_list", "doubly_linked_list"}:
                nf = self_ptrs[-1]["rust_field"]
                rfinal.append("let mut cur_r = ret_head;")
                for slot in range(obs_slots):
                    base_o = obs_slot_offset(slot)
                    rfinal.append(f"if !cur_r.is_null() {{ bytes[{base_o}] = 1;")
                    so = base_o + 1
                    for sf in scalars:
                        rfinal.append("  " + emit_r_scalar_write("cur_r", so, sf, True))
                        so += _width(sf["type"])
                    rfinal.append(f"  cur_r = unsafe {{ (*cur_r).{nf} }};")
                    rfinal.append(f"}} else {{ bytes[{base_o}..{base_o + per_obs_slot}].fill(0); }}")
        else:
            if gkind == "singly_linked_list":
                nf = self_ptrs[0]["rust_field"]
                rfinal.append("let mut cur_r = ret_head;")
                for slot in range(obs_slots):
                    base_o = obs_slot_offset(slot)
                    rfinal.append(f"if let Some(b_slot) = cur_r {{ let node_val = *b_slot; bytes[{base_o}] = 1;")
                    so = base_o + 1
                    for sf in scalars:
                        rfinal.append("  " + emit_r_scalar_write("node_val", so, sf, False))
                        so += _width(sf["type"])
                    rfinal.append(f"  cur_r = node_val.{nf};")
                    rfinal.append(f"}} else {{ bytes[{base_o}..{base_o + per_obs_slot}].fill(0); cur_r = None; }}")
                rfinal.append("core::mem::forget(cur_r);")
            elif gkind == "binary_tree":
                lf, rf = self_ptrs[0]["rust_field"], self_ptrs[1]["rust_field"]
                # Explicitly peel up to 4 slots (root, left, right, left->left) with zero recursive drop_glue!
                rfinal.append("if let Some(b0) = ret_head { let n0_v = *b0;")
                b0 = obs_slot_offset(0)
                rfinal.append(f"  bytes[{b0}] = 1;")
                so = b0 + 1
                for sf in scalars:
                    rfinal.append("  " + emit_r_scalar_write("n0_v", so, sf, False)); so += _width(sf["type"])
                b1, b2, b3 = obs_slot_offset(1), obs_slot_offset(2), obs_slot_offset(3)
                rfinal.append(f"  if let Some(b1) = n0_v.{lf} {{ let n1_v = *b1; bytes[{b1}] = 1;")
                so = b1 + 1
                for sf in scalars:
                    rfinal.append("    " + emit_r_scalar_write("n1_v", so, sf, False)); so += _width(sf["type"])
                rfinal.append(f"    if let Some(b3) = n1_v.{lf} {{ let n3_v = *b3; bytes[{b3}] = 1;")
                so = b3 + 1
                for sf in scalars:
                    rfinal.append("      " + emit_r_scalar_write("n3_v", so, sf, False)); so += _width(sf["type"])
                rfinal.append(f"      core::mem::forget((n3_v.{lf}, n3_v.{rf}));")
                rfinal.append(f"    }} else {{ bytes[{b3}..{b3 + per_obs_slot}].fill(0); }}")
                rfinal.append(f"    core::mem::forget(n1_v.{rf});")
                rfinal.append(f"  }} else {{ bytes[{b1}..{b1 + per_obs_slot}].fill(0); bytes[{b3}..{b3 + per_obs_slot}].fill(0); }}")
                rfinal.append(f"  if let Some(b2) = n0_v.{rf} {{ let n2_v = *b2; bytes[{b2}] = 1;")
                so = b2 + 1
                for sf in scalars:
                    rfinal.append("    " + emit_r_scalar_write("n2_v", so, sf, False)); so += _width(sf["type"])
                rfinal.append(f"    core::mem::forget((n2_v.{lf}, n2_v.{rf}));")
                rfinal.append(f"  }} else {{ bytes[{b2}..{b2 + per_obs_slot}].fill(0); }}")
                rfinal.append(f"}} else {{ bytes[{b0}..{b0 + obs_slots * per_obs_slot}].fill(0); }}")
    elif is_raw:
        def r_ptr_tag(pexpr: str) -> str:
            e = f"if ({pexpr}).is_null() {{ 0u8 }}"
            for k in range(n_nodes):
                e += f" else if ({pexpr}) as *const {r_type} == n{k} as *const {r_type} {{ {k + 1}u8 }}"
            e += " else { 254u8 }"
            return e
        for i in range(n_nodes):
            for si, sf in enumerate(scalars):
                rfinal.append(emit_r_scalar_write(f"n{i}", node_sf_offset(i, si), sf, True))
            for pi, sp in enumerate(self_ptrs):
                sp_rf = sp["rust_field"]
                rfinal.append(f"bytes[{node_edge_offset(i, pi)}] = {r_ptr_tag(f'unsafe {{ (*n{i}).{sp_rf} }}')};")
    elif not any(rt["owned"] for rt in roots):
        # Safe Option<Box<T>> post-state observation + non-recursive peel drop!
        if gkind == "singly_linked_list" and len(roots) == 1:
            nf = self_ptrs[0]["rust_field"]
            rfinal.append("let mut obs_r = root_opt_0;")
            for ni in range(n_nodes):
                rfinal.append("if let Some(b_obs) = obs_r { let nv = *b_obs;")
                for si, sf in enumerate(scalars):
                    rfinal.append("  " + emit_r_scalar_write("nv", node_sf_offset(ni, si), sf, False))
                rfinal.append(f"  bytes[{node_edge_offset(ni, 0)}] = if nv.{nf}.is_some() {{ 1 }} else {{ 0 }};")
                rfinal.append(f"  obs_r = nv.{nf};")
                rfinal.append(f"}} else {{ bytes[{ni * per_node_bytes}..{(ni + 1) * per_node_bytes}].fill(0); obs_r = None; }}")
            rfinal.append("core::mem::forget(obs_r);")
        elif gkind == "binary_tree" and len(roots) == 1:
            lf, rf = self_ptrs[0]["rust_field"], self_ptrs[1]["rust_field"]
            if n_nodes > 0:
                # Canonical 7-slot depth-2 BFS peel: (0=root, 1=L, 2=R, 3=LL, 4=LR, 5=RL, 6=RR)
                rfinal.append(f"bytes[0..{7 * per_node_bytes}].fill(0);")
                def emit_r_bt_slot(opt_var: str, slot: int, left_slot, right_slot, indent: str):
                    rfinal.append(f"{indent}if let Some(b_{slot}) = {opt_var} {{ let nv_{slot} = *b_{slot};")
                    for si, sf in enumerate(scalars):
                        rfinal.append(indent + "  " + emit_r_scalar_write(f"nv_{slot}", node_sf_offset(slot, si), sf, False))
                    rfinal.append(f"{indent}  bytes[{node_edge_offset(slot, 0)}] = if nv_{slot}.{lf}.is_some() {{ 1 }} else {{ 0 }};")
                    rfinal.append(f"{indent}  bytes[{node_edge_offset(slot, 1)}] = if nv_{slot}.{rf}.is_some() {{ 1 }} else {{ 0 }};")
                    if left_slot is not None:
                        ll = 3 if left_slot == 1 else None
                        lr = 4 if left_slot == 1 else None
                        emit_r_bt_slot(f"nv_{slot}.{lf}", left_slot, ll, lr, indent + "  ")
                    else:
                        rfinal.append(f"{indent}  core::mem::forget(nv_{slot}.{lf});")
                    if right_slot is not None:
                        rl = 5 if right_slot == 2 else None
                        rr = 6 if right_slot == 2 else None
                        emit_r_bt_slot(f"nv_{slot}.{rf}", right_slot, rl, rr, indent + "  ")
                    else:
                        rfinal.append(f"{indent}  core::mem::forget(nv_{slot}.{rf});")
                    rfinal.append(f"{indent}}}")
                emit_r_bt_slot("root_opt_0", 0, 1, 2, "")
        else:
            # 2-root safe disjoint peel
            for ri in range(len(roots)):
                nf = self_ptrs[0]["rust_field"]
                rfinal.append(f"let mut p_{ri} = root_opt_{ri};")
                if gkind == "singly_linked_list":
                    # Peel up to 2 nodes per root
                    chain_ids = []
                    cur = root_nodes[ri]
                    while cur is not None:
                        chain_ids.append(cur)
                        cur = edge_map.get((cur, 0))
                    for ni in chain_ids:
                        rfinal.append(f"if let Some(b_obs) = p_{ri} {{ let nv = *b_obs;")
                        for si, sf in enumerate(scalars):
                            rfinal.append("  " + emit_r_scalar_write("nv", node_sf_offset(ni, si), sf, False))
                        rfinal.append(f"  bytes[{node_edge_offset(ni, 0)}] = if nv.{nf}.is_some() {{ 1 }} else {{ 0 }};")
                        rfinal.append(f"  p_{ri} = nv.{nf};")
                        rfinal.append(f"}} else {{ p_{ri} = None; }}")
                    rfinal.append(f"core::mem::forget(p_{ri});")
                else:
                    lf, rf = self_ptrs[0]["rust_field"], self_ptrs[1]["rust_field"]
                    ni = root_nodes[ri]
                    if ni is not None:
                        rfinal.append(f"if let Some(b_obs) = p_{ri} {{ let nv = *b_obs;")
                        for si, sf in enumerate(scalars):
                            rfinal.append("  " + emit_r_scalar_write("nv", node_sf_offset(ni, si), sf, False))
                        rfinal.append(f"  bytes[{node_edge_offset(ni, 0)}] = if nv.{lf}.is_some() {{ 1 }} else {{ 0 }};")
                        rfinal.append(f"  bytes[{node_edge_offset(ni, 1)}] = if nv.{rf}.is_some() {{ 1 }} else {{ 0 }};")
                        rfinal.append(f"  core::mem::forget((nv.{lf}, nv.{rf}));")
                        rfinal.append("}")

    scalar_params = [f"arg{i}: {t}" for i, t in enumerate(ct)]
    scalar_names = [f"arg{i}" for i in range(len(ct))]
    safe = f"pub fn {NAME}(" + ", ".join([f"mut bytes: [u8; {total_bytes}]"] + scalar_params) + f") -> (u64, [u8; {total_bytes}]) {{\n" + "\n".join(rinit) + "\n" + rstmt + "\n" + "\n".join(rfinal) + "\n" + "\n".join(rdrop) + "\n(answer, bytes)\n}\n"
    outer = f'#[no_mangle]\npub extern "C" fn automatch_entry(' + ", ".join(["logical: *mut u8"] + scalar_params) + ") -> u64 {\n"
    outer += f"let bytes = unsafe {{ core::ptr::read_unaligned(logical.cast::<[u8; {total_bytes}]>()) }};\n"
    outer += f"let (answer, bytes) = subject::{NAME}(" + ", ".join(["bytes"] + scalar_names) + ");\n"
    outer += f"unsafe {{ core::ptr::write_unaligned(logical.cast::<[u8; {total_bytes}]>(), bytes) }}; answer\n}}\n"
    standalone = "mod subject {\ninclude!(" + json.dumps(str(rpath)) + ");\n" + safe + "}\n" + outer
    spec["allocations"] = [{"bytes": total_bytes, "elements": total_bytes, "element": "u8", "mutable": True}]
    spec["external"] = {"safe_bridge": safe, "outer_bridge": outer}
    return ctext, standalone, spec


def verify(c: dict, r: dict, rel: dict, croot: Path, rroot: Path, out: Path, timeout_s: float = 60, c_flags=None, crate_config=None) -> dict:
    from .verify import verify_pair, _write, _tree_hashes
    from .diagnostics import diagnose

    out = Path(out).resolve()
    result = {
        "status": "UNKNOWN",
        "backend": "bounded-heap-graph-llvm-smt",
        "candidate": {"c": c, "rust": r, "argument_mapping": rel},
        "coverage_discharged": False,
    }
    if out.exists() and any(out.iterdir()):
        return {**result, "reason": "nonempty output directory"}
    out.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    before = None
    try:
        plan(c, r, rel, crate_config is not None or (Path(rroot) / "Cargo.toml").is_file())
        from .finite_contracts import validate_sources
        validate_sources(c,r,croot,rroot,c_flags)
        if rel not in proposals(c,r,croot,rroot,limit=96,loop_bound=rel["loop_bound"],
                                c_flags=c_flags or (),max_nodes=rel["max_nodes"]):
            raise ValueError("unvalidated graph ownership, shape or field relation")
        result["observation_contract"] = contract(rel)
        topos = topologies(rel)
        if not topos or len({t["label"] for t in topos})!=len(topos):
            raise ValueError("empty or duplicate heap obligations")
        result["scope"] = f"Bounded {rel['graph_kind']} heap-graph equivalence across {len(topos)} topologies (max_nodes={rel['max_nodes']}); return value, reachable node scalar fields, canonical graph edges, and memory safety verified"
        result["excludes"] = result["observation_contract"]["excludes"]
        before = [_tree_hashes(Path(p)) for p in [croot, rroot]]
        records = []
        result["topology_obligations_required"] = len(topos)
        for idx, topo in enumerate(topos):
            remaining = timeout_s - (time.monotonic() - start)
            if remaining <= 0:
                raise ValueError("heap graph obligation timeout")
            subdir = f"topo-{idx:02d}-{topo['label']}"
            checked = verify_pair(
                c, r, rel, croot, rroot, out / subdir, remaining,
                c_flags=c_flags, crate_config=crate_config,
                _heap_graph_obligation={"topology": topo, "relation": rel},
            )
            rec_item = {
                "topology": topo["label"],
                "topology_mode": topo["mode"],
                "nodes": topo.get("nodes"),
                "status": checked["status"],
                "reason": checked.get("reason"),
                "artifacts": subdir,
                "native_validation": checked.get("native_validation"),
                "diagnosis": checked.get("diagnosis"),
                "query_replay": checked.get("query_replay"),
                "safety": checked.get("solver", {}).get("memory_safety_query"),
            }
            if checked.get("safety_violations") or checked.get("solver", {}).get("safety_violations"):
                rec_item["safety_violations"] = checked.get("safety_violations") or checked.get("solver", {}).get("safety_violations")
            rec_item['summary_reuses']=(checked.get('solver') or {}).get('summary_reuses',[])
            if checked['status']=='PROVED_SCOPED' and not (
                    checked.get('native_validation',{}).get('all_agree') and
                    checked.get('query_replay',{}).get('matches')):
                raise ValueError("missing topology validation")
            records.append(rec_item)
            result["extent_results"] = records
            if checked["status"] == "DIFFERENT":
                ce = {**checked["counterexample"], "topology": topo["label"], "topology_mode": topo["mode"], "graph_kind": rel["graph_kind"]}
                if "summary" in ce:
                    ce["summary"] = f"[{rel['graph_kind']}:{topo['label']}] {ce['summary']}"
                result.update(status="DIFFERENT", counterexample=ce)
                break
        else:
            if records and len(records)==len(topos) and all(x["status"] == "PROVED_SCOPED" for x in records):
                result.update(
                    status="PROVED_SCOPED",
                    native_validation={"all_agree": True, "topologies_validated": len(records), "final_memory_compared": True},
                    query_replay={"matches": True, "scope": f"safety/termination and equivalence across all {len(records)} bounded {rel['graph_kind']} topologies"},
                )
            else:
                all_viols = [v for x in records for v in (x.get("safety_violations") or [])]
                if all_viols:
                    result["safety_violations"] = all_viols
                result["reason"] = "heap graph obligations unresolved: " + "; ".join(sorted({x["reason"] or "unknown" for x in records if x["status"] != "PROVED_SCOPED"}))
    except (ValueError, TypeError, KeyError, OSError) as exc:
        result["reason"] = str(exc)
    finally:
        if before is not None:
            try:
                unchanged = before == [_tree_hashes(Path(p)) for p in [croot, rroot]]
            except OSError:
                unchanged = False
            result["source_inputs_unchanged"] = unchanged
            if not unchanged:
                result.update(status="UNKNOWN", reason="source inputs changed during heap graph verification")
        result["diagnosis"] = diagnose(result)
        result["seconds"] = round(time.monotonic() - start, 3)
        _write(out / "result.json", result)
    return result
