"""Call-graph analysis, bottom-up scheduling, and formal function summaries for v1.2.

A function summary S(f_C, f_R) is generated ONLY after (f_C, f_R) achieves a full
PROVED_SCOPED verdict (SMT safety UNSAT, SMT equivalence UNSAT, native replay
agreement, and archived query replay). Unverified functions are never summarized.
Summaries are invalidated transitively whenever source hashes or contracts change.
"""
from __future__ import annotations

from collections import defaultdict
import copy
import hashlib
import json
from pathlib import Path
import re


INTRINSIC_CALLEES = {
    "__assert_rtn",
    "__builtin_expect",
    "__builtin_object_size",
    "__builtin___memcpy_chk",
    "__builtin___memmove_chk",
    "__builtin___memset_chk",
    "__builtin_huge_val",
    "__builtin_huge_valf",
    "__builtin_nan",
    "__builtin_nanf",
    "__builtin_inf",
    "__builtin_inff",
    "__error",
    "__errno_location",
}

RUST_BUILTIN_CALLEES = {
    "Some", "None", "Ok", "Err", "Box::new", "Vec::new", "Vec::with_capacity",
    "is_some", "is_none", "is_ok", "is_err", "unwrap", "unwrap_or", "unwrap_or_default",
    "expect", "as_ref", "as_mut", "take", "replace", "clone", "copied", "into", "from",
    "len", "is_empty", "push", "pop", "clear", "min", "max", "abs", "cmp", "partial_cmp",
    "saturating_sub", "wrapping_add", "wrapping_sub", "wrapping_mul", "checked_add",
    "checked_sub", "checked_mul", "to_le_bytes", "from_le_bytes", "to_ne_bytes",
    "from_ne_bytes", "to_bits", "from_bits", "try_into", "iter", "iter_mut", "enumerate",
    "drop", "std::mem::swap", "core::mem::swap",
}


def _fn_id(fn: dict) -> str:
    from .correspondence import identity
    return fn.get("id") or fn.get("stable_id") or identity(fn)


def _body_hash(fn: dict) -> str:
    return hashlib.sha256((fn.get("body") or "").encode("utf-8", errors="replace")).hexdigest()


class CallGraph:
    """Directed program call graph with Tarjan SCC and bottom-up topological depth."""

    def __init__(self, inventory: list[dict], language: str):
        self.language = language
        self.nodes: dict[str, dict] = {}
        self.by_name: dict[str, list[dict]] = defaultdict(list)
        self.by_local: dict[tuple[str, str], list[dict]] = defaultdict(list)
        self.by_qualified: dict[str, list[dict]] = defaultdict(list)

        for fn in inventory:
            fid = _fn_id(fn)
            self.nodes[fid] = fn
            self.by_name[fn["name"]].append(fn)
            self.by_local[(fn["file"], fn["name"])].append(fn)
            qname = fn.get("qualified_name") or fn["name"]
            self.by_qualified[qname].append(fn)

        self.edges: dict[str, list[str]] = {fid: [] for fid in self.nodes}
        self.callers_of: dict[str, list[str]] = {fid: [] for fid in self.nodes}
        self.unresolved_callees: dict[str, list[str]] = {fid: [] for fid in self.nodes}

        for fid, fn in self.nodes.items():
            resolved = []
            unresolved = []
            for raw_callee in fn.get("callees", []):
                if raw_callee in INTRINSIC_CALLEES:
                    continue
                if language == "rust" and raw_callee in RUST_BUILTIN_CALLEES:
                    continue
                target = self.resolve_callee(fn, raw_callee)
                if target is not None:
                    tid = _fn_id(target)
                    if tid not in resolved:
                        resolved.append(tid)
                else:
                    if raw_callee not in unresolved:
                        unresolved.append(raw_callee)
            self.edges[fid] = sorted(resolved)
            self.unresolved_callees[fid] = sorted(unresolved)
            for tid in self.edges[fid]:
                if fid not in self.callers_of[tid]:
                    self.callers_of[tid].append(fid)

        for tid in self.callers_of:
            self.callers_of[tid].sort()

        self.sccs, self.recursive = self._compute_sccs()
        self.topo_depth = self._compute_depths()

    def resolve_callee(self, caller: dict, callee_name: str) -> dict | None:
        qcaller = caller.get("qualified_name") or caller["name"]
        scope_parts = qcaller.split("::")[:-1]

        # Handle Rust `Self::method` inside an impl block.
        if callee_name.startswith("Self::") and scope_parts:
            rewritten = "::".join([*scope_parts, callee_name[len("Self::"):]])
            choices = self.by_qualified.get(rewritten, [])
            if len(choices) == 1:
                return choices[0]

        if "::" in callee_name:
            choices = self.by_qualified.get(callee_name, [])
            if len(choices) == 1:
                return choices[0]
            tail = callee_name.split("::")[-1]
            # Try module-relative suffix match if unique.
            suffix_matches = [
                fn for qn, fns in self.by_qualified.items()
                if qn.endswith("::" + tail) or qn == tail
                for fn in fns
            ]
            if len(suffix_matches) == 1:
                return suffix_matches[0]
            return None

        # 1. Same file + enclosing lexical/impl scope.
        local = self.by_local.get((caller["file"], callee_name), [])
        cur_scope = list(scope_parts)
        while cur_scope:
            candidate_qname = "::".join([*cur_scope, callee_name])
            exact = [f for f in local if (f.get("qualified_name") or f["name"]) == candidate_qname]
            if len(exact) == 1:
                return exact[0]
            if exact:
                return None
            cur_scope.pop()

        if len(local) == 1:
            return local[0]
        if len(local) > 1:
            return None

        # 2. Project-wide unique symbol name.
        global_choices = self.by_name.get(callee_name, [])
        if len(global_choices) == 1:
            return global_choices[0]
        return None

    def _compute_sccs(self) -> tuple[list[list[str]], set[str]]:
        index = 0
        indices: dict[str, int] = {}
        lowlink: dict[str, int] = {}
        stack: list[str] = []
        on_stack: set[str] = set()
        sccs: list[list[str]] = []
        recursive: set[str] = set()

        def strongconnect(v: str):
            nonlocal index
            indices[v] = index
            lowlink[v] = index
            index += 1
            stack.append(v)
            on_stack.add(v)
            for w in self.edges.get(v, []):
                if w not in indices:
                    strongconnect(w)
                    lowlink[v] = min(lowlink[v], lowlink[w])
                elif w in on_stack:
                    lowlink[v] = min(lowlink[v], indices[w])
            if lowlink[v] == indices[v]:
                comp = []
                while True:
                    w = stack.pop()
                    on_stack.remove(w)
                    comp.append(w)
                    if w == v:
                        break
                comp.sort()
                sccs.append(comp)
                if len(comp) > 1 or (len(comp) == 1 and comp[0] in self.edges.get(comp[0], [])):
                    recursive.update(comp)

        for node_id in sorted(self.nodes):
            if node_id not in indices:
                strongconnect(node_id)
        return sccs, recursive

    def _compute_depths(self) -> dict[str, int]:
        depths: dict[str, int] = {}
        visiting: set[str] = set()

        def depth(v: str) -> int:
            if v in depths:
                return depths[v]
            if v in self.recursive or v in visiting:
                return 50
            visiting.add(v)
            callees = [w for w in self.edges.get(v, []) if w != v]
            if not callees:
                d = 0
            else:
                d = 1 + max(depth(w) for w in callees)
            visiting.remove(v)
            depths[v] = d
            return d

        for fid in sorted(self.nodes):
            depths[fid] = depth(fid)
        return depths

    def topological_order(self) -> list[str]:
        return sorted(
            self.nodes,
            key=lambda fid: (
                self.topo_depth[fid],
                self.nodes[fid].get("file", ""),
                self.nodes[fid].get("line", 0),
                fid,
            ),
        )

    def to_dict(self) -> dict:
        return {
            "language": self.language,
            "function_count": len(self.nodes),
            "edge_count": sum(len(v) for v in self.edges.values()),
            "recursive_functions": sorted(self.recursive),
            "nodes": {
                fid: {
                    "name": fn["name"],
                    "qualified_name": fn.get("qualified_name") or fn["name"],
                    "file": fn["file"],
                    "line": fn["line"],
                    "topo_depth": self.topo_depth[fid],
                    "recursive": fid in self.recursive,
                    "internal_callees": self.edges[fid],
                    "internal_callers": self.callers_of[fid],
                    "unresolved_callees": self.unresolved_callees[fid],
                }
                for fid, fn in sorted(self.nodes.items())
            },
        }


def build_call_graphs(c_inventory: list[dict], rust_inventory: list[dict]) -> tuple[CallGraph, CallGraph]:
    return CallGraph(c_inventory, "c"), CallGraph(rust_inventory, "rust")


def _extract_entry_ir(ir_text: str, symbol: str = "automatch_entry") -> str | None:
    match = re.search(
        r"^define [^\n]*@" + re.escape(symbol) + r"\([^\n]*\)[^\n]*\{\n.*?^\}",
        ir_text,
        re.M | re.S,
    )
    return match.group(0) if match else None


def _analyze_ir_memory_effects(ir_text: str | None, c_name: str, ptr_count: int) -> dict:
    """Extract conservative read, write, allocation, and deallocation effects from verified C LLVM IR."""
    effects = {
        "reads": [],
        "writes": [],
        "allocates": [],
        "deallocates": [],
        "return_pointer": {"kind": "none", "param_index": None},
    }
    if not ir_text:
        return effects
    # Inspect the target C function definition if present, else automatch_entry
    target_match = re.search(
        r"^define [^\n]*@" + re.escape(c_name) + r"\(([^\n]*)\)[^\n]*\{\n(.*?)^\}",
        ir_text,
        re.M | re.S,
    ) or re.search(
        r"^define [^\n]*@automatch_entry\(([^\n]*)\)[^\n]*\{\n(.*?)^\}",
        ir_text,
        re.M | re.S,
    )
    if not target_match:
        return effects
    header, body = target_match.group(1), target_match.group(2)
    from .vendor.verify_ir import split_args
    params = split_args(header) if header.strip() else []
    ptr_syms = {}
    pidx = 0
    for arg in params:
        if arg.startswith("ptr "):
            m = re.search(r"(%[-\w.$]+)$", arg.strip())
            if m:
                ptr_syms[m.group(1)] = pidx
                if "readonly" not in arg and "readnone" not in arg:
                    pass
                pidx += 1
    # Propagate simple GEP / bitcast / phi aliases to track which pointer params are read/written/freed
    derived = {sym: {idx} for sym, idx in ptr_syms.items()}
    reads, writes, deallocs = set(), set(), set()
    allocs = []
    for raw in body.splitlines():
        line = raw.split(";")[0].strip()
        if not line:
            continue
        gep_m = re.match(r"(%[-\w.$]+)\s*=\s*getelementptr[^,]+,\s*ptr\s+(%[-\w.$]+)", line)
        if gep_m and gep_m.group(2) in derived:
            derived[gep_m.group(1)] = set(derived[gep_m.group(2)])
        sel_m = re.match(r"(%[-\w.$]+)\s*=\s*select\s+i1\s+[^,]+,\s*ptr\s+(%[-\w.$]+|null),\s*ptr\s+(%[-\w.$]+|null)", line)
        if sel_m:
            s_set = derived.get(sel_m.group(2), set()) | derived.get(sel_m.group(3), set())
            if s_set:
                derived[sel_m.group(1)] = set(s_set)
        load_m = re.search(r"\bload\s+[^,]+,\s*ptr\s+(%[-\w.$]+)", line)
        if load_m and load_m.group(1) in derived:
            reads.update(derived[load_m.group(1)])
        store_m = re.search(r"\bstore\s+[^,]+,\s*ptr\s+(%[-\w.$]+)", line)
        if store_m and store_m.group(1) in derived:
            writes.update(derived[store_m.group(1)])
        mc_m = re.search(r"@llvm\.(?:memcpy|memmove)\.[^\(]+\(ptr\s+[^%]*?(%[-\w.$]+),\s*ptr\s+[^%]*?(%[-\w.$]+)", line)
        if mc_m:
            if mc_m.group(1) in derived:
                writes.update(derived[mc_m.group(1)])
            if mc_m.group(2) in derived:
                reads.update(derived[mc_m.group(2)])
        ms_m = re.search(r"@llvm\.memset\.[^\(]+\(ptr\s+[^%]*?(%[-\w.$]+)", line)
        if ms_m and ms_m.group(1) in derived:
            writes.update(derived[ms_m.group(1)])
        free_m = re.search(r"call\s+void\s+@free\(ptr\s+(?:[^%]*?\s+)?(%[-\w.$]+)\)", line)
        if free_m and free_m.group(1) in derived:
            deallocs.update(derived[free_m.group(1)])
        mal_m = re.search(r"call\s+[^\n]*ptr\s+@malloc\(i64\s+(?:noundef\s+)?(\d+)\)", line)
        if mal_m:
            allocs.append({"bytes": int(mal_m.group(1)), "alignment": 16, "zeroed": False})
        cal_m = re.search(r"call\s+[^\n]*ptr\s+@calloc\(i64\s+(?:noundef\s+)?(\d+),\s*i64\s+(?:noundef\s+)?(\d+)\)", line)
        if cal_m:
            allocs.append({"bytes": int(cal_m.group(1)) * int(cal_m.group(2)), "alignment": 16, "zeroed": True})
    effects["reads"] = sorted(reads)
    effects["writes"] = sorted(writes)
    effects["allocates"] = allocs
    effects["deallocates"] = sorted(deallocs)
    ret_m = re.search(r"\bret\s+ptr\s+(?:(?:noundef|nonnull)\s+)*(%[-\w.$]+|null)", body)
    if ret_m:
        rsym = ret_m.group(1)
        if rsym in derived and len(derived[rsym]) == 1:
            effects["return_pointer"] = {"kind": "alias_param", "param_index": next(iter(derived[rsym]))}
        elif allocs:
            effects["return_pointer"] = {"kind": "fresh_heap", "param_index": None}
        elif rsym == "null":
            effects["return_pointer"] = {"kind": "null", "param_index": None}
        else:
            effects["return_pointer"] = {"kind": "pointer", "param_index": None}
    return effects


def build_function_summary(
    c_fn: dict,
    r_fn: dict,
    mapping: list | dict,
    verification: dict,
    artifact_dir: Path | str,
    used_summaries: list[dict] | None = None,
) -> dict:
    """Create a formal memory-aware summary from a PROVED_SCOPED verification outcome.

    Raises ValueError if the outcome is not PROVED_SCOPED or lacks required
    contract/validation evidence.
    """
    if not isinstance(verification, dict) or verification.get("status") != "PROVED_SCOPED":
        raise ValueError("Cannot generate a formal summary for an unverified function pair")
    if not verification.get("native_validation", {}).get("all_agree"):
        raise ValueError("Summary generation requires native replay validation agreement")
    if not verification.get("query_replay", {}).get("matches"):
        raise ValueError("Summary generation requires archived SMT query replay confirmation")

    obs_contract = verification.get("observation_contract") or {}
    contract_info = verification.get("contract") or {}
    contract_sha = obs_contract.get("sha256")
    if not contract_sha:
        contract_sha = hashlib.sha256(json.dumps(obs_contract, sort_keys=True).encode()).hexdigest()

    rel_kind = mapping.get("kind", "scalar") if isinstance(mapping, dict) else "scalar"
    c_inputs = list(contract_info.get("inputs_in_c_parameter_order") or [])
    perm = list(contract_info.get("rust_argument_indices") or range(len(c_inputs)))
    output_ty = contract_info.get("output", "i32")

    # Extract formal scalar/enum preconditions
    input_ranges = []
    if isinstance(obs_contract.get("inputs"), dict) and "ranges" in obs_contract["inputs"]:
        input_ranges = copy.deepcopy(obs_contract["inputs"]["ranges"])
    enum_domains = []
    if rel_kind == "finite_interface" and isinstance(mapping, dict):
        for idx, inp in enumerate(mapping.get("inputs", [])):
            if inp.get("kind", "").startswith("enum"):
                enum_domains.append({
                    "arg_index": idx,
                    "values": [v["value"] for v in inp.get("variants", [])],
                    "count": len(inp.get("variants", [])),
                })
            elif inp.get("kind") == "success_range":
                input_ranges.append({
                    "arg_index": idx,
                    "min": inp["min"],
                    "max": inp["max"],
                })

    allocations = contract_info.get("allocations") or []
    memory_policy = obs_contract.get("memory", {}).get("policy", "no_observable_access")
    artifact_path = Path(artifact_dir)

    # Extract v1.3 memory-aware pointer preconditions, aliasing contract, and verified topology templates
    pointer_params = []
    aliasing_contract = {"mode": "none", "allowed_alias_pairs": [], "disjoint_required_pairs": []}
    topology_templates = {}
    sample_ir_text = None

    if rel_kind == "bounded_memory" and isinstance(mapping, dict):
        buffers = mapping.get("buffers", [])
        for idx, b in enumerate(buffers):
            pointer_params.append({
                "arg_index": idx,
                "c_arg": b["c_arg"],
                "rust_arg": b["rust_arg"],
                "element": b["element"],
                "mutable": bool(b["mutable"]),
                "nullable": bool(b.get("nullable", False)),
                "rust_form": b["rust_form"],
                "max_elements": mapping.get("max_elements", 1),
            })
        verified_alias_pairs = set()
        for er in verification.get("extent_results") or []:
            if er.get("status") != "PROVED_SCOPED":
                continue
            topo_lbl = er.get("topology", "disjoint")
            if er.get("topology_mode") == "aliased" and topo_lbl.startswith("aliased_"):
                parts = topo_lbl.split("_")[1:]
                if len(parts) == 2 and all(x.isdigit() for x in parts):
                    verified_alias_pairs.add((int(parts[0]), int(parts[1])))
            sub = er.get("artifacts")
            if sub:
                sub_dir = artifact_path / sub
                c_ll = sub_dir / "c.ll"
                res_j = sub_dir / "result.json"
                if c_ll.is_file() and res_j.is_file():
                    ir_txt = c_ll.read_text()
                    if sample_ir_text is None:
                        sample_ir_text = ir_txt
                    sub_res = json.loads(res_j.read_text())
                    sub_contract = sub_res.get("contract") or {}
                    t_allocs = sub_contract.get("allocations") or []
                    t_pmap = sub_contract.get("pointer_map") or [{"kind": "allocation", "allocation": i} for i in range(len(t_allocs))]
                    if len(topology_templates) < 16:
                        topology_templates[sub] = {
                            "topology": topo_lbl,
                            "topology_mode": er.get("topology_mode", "disjoint"),
                            "elements": er.get("elements"),
                            "allocations": t_allocs,
                            "pointer_map": t_pmap,
                            "c_ir": ir_txt,
                        }
        allowed_pairs = sorted([list(p) for p in verified_alias_pairs])
        disjoint_req = []
        for i in range(len(buffers)):
            for j in range(i + 1, len(buffers)):
                if (i, j) not in verified_alias_pairs:
                    disjoint_req.append([i, j])
        aliasing_contract = {
            "mode": "alias_aware" if allowed_pairs else ("disjoint_only" if len(buffers) >= 2 else "single_pointer"),
            "allowed_alias_pairs": allowed_pairs,
            "disjoint_required_pairs": disjoint_req,
        }
    elif rel_kind == "logical_state" and isinstance(mapping, dict):
        recs = mapping.get("records", [])
        for idx, rec in enumerate(recs):
            pointer_params.append({
                "arg_index": idx,
                "c_arg": rec["c_arg"],
                "rust_arg": rec["rust_arg"],
                "element": rec["c_record"]["type"],
                "mutable": bool(rec.get("rust_mutable", False)),
                "nullable": False,
                "rust_form": "record_ref",
            })
        disjoint_req = [[i, j] for i in range(len(recs)) for j in range(i + 1, len(recs))]
        aliasing_contract = {
            "mode": "disjoint_only" if len(recs) >= 2 else "single_pointer",
            "allowed_alias_pairs": [],
            "disjoint_required_pairs": disjoint_req,
        }
    elif rel_kind == "bounded_heap_graph" and isinstance(mapping, dict):
        roots = mapping.get("roots", [])
        for idx, rt in enumerate(roots):
            pointer_params.append({
                "arg_index": idx,
                "c_arg": rt["c_arg"],
                "rust_arg": rt["rust_arg"],
                "element": rt.get("node_type", "node"),
                "mutable": bool(rt.get("mutable", False)),
                "nullable": bool(rt.get("nullable", True)),
                "rust_form": rt.get("rust_form", "heap_graph"),
            })
        alias_ok = bool(mapping.get("allow_aliasing", False))
        aliasing_contract = {
            "mode": "alias_aware" if alias_ok else ("disjoint_only" if len(roots) >= 2 else "single_pointer"),
            "allowed_alias_pairs": [[i, j] for i in range(len(roots)) for j in range(i + 1, len(roots))] if alias_ok else [],
            "disjoint_required_pairs": [] if alias_ok else [[i, j] for i in range(len(roots)) for j in range(i + 1, len(roots))],
        }

    elif rel_kind == "composite_contract" and isinstance(mapping, dict):
        # Record non-null pointer arity for verified composite callees (e.g. callback_observer, argv_state)
        c_ptrs = [p for p in c_fn.get("params", []) if "*" in p.get("type", "") or "(*)" in p.get("desugared_type", "")]
        for idx, cp in enumerate(c_ptrs):
            pointer_params.append({
                "arg_index": idx,
                "c_arg": cp["name"],
                "rust_arg": cp["name"],
                "element": "u8",
                "mutable": "const" not in cp.get("type", ""),
                "nullable": True,
                "rust_form": "composite",
                "max_elements": mapping.get("max_length", 4),
            })
        aliasing_contract = {"mode": "alias_aware" if len(c_ptrs) >= 2 else "single_pointer", "allowed_alias_pairs": [], "disjoint_required_pairs": []}

    elif rel_kind == "bounded_c_string_slice" and isinstance(mapping, dict):
        bregs = mapping.get("byte_regions", [])
        for idx, b in enumerate(bregs):
            pointer_params.append({
                "arg_index": idx,
                "c_arg": b["c_arg"],
                "rust_arg": b["rust_arg"],
                "element": "u8",
                "mutable": bool(b.get("mutable", False)),
                "nullable": bool(b.get("nullable", False)),
                "rust_form": b.get("rust_form", "u8_slice"),
                "max_elements": mapping.get("max_length", 3),
            })
        disjoint_req = [[i, j] for i in range(len(bregs)) for j in range(i + 1, len(bregs)) if bregs[i].get("mutable") or bregs[j].get("mutable")]
        aliasing_contract = {
            "mode": "disjoint_only" if disjoint_req else ("alias_aware" if len(bregs) >= 2 else "single_pointer"),
            "allowed_alias_pairs": [[i, j] for i in range(len(bregs)) for j in range(i + 1, len(bregs)) if [i, j] not in disjoint_req],
            "disjoint_required_pairs": disjoint_req,
        }
        for tr in verification.get("topology_results") or []:
            if tr.get("status") != "PROVED_SCOPED":
                continue
            sub = tr.get("artifacts")
            if sub:
                sub_dir = artifact_path / sub
                c_ll = sub_dir / "c.ll"
                if c_ll.is_file() and sample_ir_text is None:
                    sample_ir_text = c_ll.read_text()
                    break

    if sample_ir_text is None and (artifact_path / "c.ll").is_file():
        sample_ir_text = (artifact_path / "c.ll").read_text()
    if sample_ir_text is None and artifact_path.is_dir():
        for sub_ll in sorted(artifact_path.glob("*/c.ll")):
            sample_ir_text = sub_ll.read_text()
            break

    mem_effects_summary = _analyze_ir_memory_effects(sample_ir_text, c_fn["name"], len(pointer_params))
    if rel_kind == "bounded_memory" and isinstance(mapping, dict):
        for idx, b in enumerate(mapping.get("buffers", [])):
            if b.get("mutable") and idx not in mem_effects_summary["writes"]:
                # Preserve IR-observed writes; if IR didn't match c_name directly, mark conservatively
                if not mem_effects_summary["writes"] and not mem_effects_summary["reads"]:
                    mem_effects_summary["writes"].append(idx)
        mem_effects_summary["writes"] = sorted(set(mem_effects_summary["writes"]))
    if rel_kind == "record_return" and isinstance(mapping, dict) and mapping.get("c_return_heap_pointer"):
        mem_effects_summary["return_pointer"] = {"kind": "fresh_heap", "param_index": None}

    is_pure = (
        memory_policy in {"no_observable_access", "readonly_single_byte_buffer"}
        and not mem_effects_summary["writes"]
        and not mem_effects_summary["allocates"]
        and not mem_effects_summary["deallocates"]
    ) or (
        rel_kind in {"scalar", "plain_char_bits", "finite_interface"}
        and not any(a.get("mutable", False) for a in allocations)
    )

    c_entry_ir = None
    if is_pure and "ptr" not in c_inputs and (artifact_path / "c.ll").is_file():
        c_entry_ir = (artifact_path / "c.ll").read_text()

    used = list(used_summaries or [])
    comp_depth = 0 if not used else 1 + max(int(s.get("composition_depth", 0)) for s in used)

    effects_kind = (
        "pure" if is_pure else
        "heap_alloc_or_free" if (mem_effects_summary["allocates"] or mem_effects_summary["deallocates"]) else
        "bounded_heap_graph_mutation" if rel_kind == "bounded_heap_graph" else
        "bounded_state_mutation"
    )
    mem_effects_sha = hashlib.sha256(
        json.dumps({"aliasing": aliasing_contract, "pointer_params": pointer_params, "effects": mem_effects_summary}, sort_keys=True).encode()
    ).hexdigest()

    payload = {
        "schema_version": 2,
        "c_entry": _fn_id(c_fn),
        "c_name": c_fn["name"],
        "c_file": c_fn["file"],
        "c_source_sha256": c_fn.get("source_sha256", ""),
        "c_body_sha256": _body_hash(c_fn),
        "rust_entry": _fn_id(r_fn),
        "rust_name": r_fn["name"],
        "rust_qualified_name": r_fn.get("qualified_name") or r_fn["name"],
        "rust_file": r_fn["file"],
        "rust_source_sha256": r_fn.get("source_sha256", ""),
        "rust_body_sha256": _body_hash(r_fn),
        "relation_kind": rel_kind,
        "argument_mapping": copy.deepcopy(mapping),
        "contract_sha256": contract_sha,
        "memory_effects_sha256": mem_effects_sha,
        "preconditions": {
            "domain": contract_info.get("domain", "all C-defined inputs"),
            "c_input_types": c_inputs,
            "rust_argument_indices": perm,
            "input_ranges": input_ranges,
            "enum_domains": enum_domains,
            "memory_policy": memory_policy,
            "nonnull_pointers": bool(obs_contract.get("memory", {}).get("nonnull", True)),
            "pointer_params": pointer_params,
            "aliasing_contract": aliasing_contract,
            "requires_live_heap": list(mem_effects_summary["deallocates"]),
        },
        "postconditions": {
            "output_type": output_ty,
            "return_relation": "exact_bitvector_equality",
            "memory_effects": effects_kind,
            "memory_effects_summary": mem_effects_summary,
            "allocations": copy.deepcopy(allocations),
            "observations": list(obs_contract.get("observations", ["return"])),
            "canonical_entry_ir": c_entry_ir,
            "topology_templates": topology_templates,
        },
        "used_summaries": [s["summary_id"] for s in used],
        "composition_depth": comp_depth,
        "solver_seconds": float(verification.get("solver", {}).get("seconds") or verification.get("seconds") or 0.0),
        "artifact_directory": str(artifact_dir),
    }
    summary_id = hashlib.sha256(
        json.dumps(
            {
                k: v for k, v in payload.items()
                if k not in {"solver_seconds", "artifact_directory"}
            },
            sort_keys=True,
        ).encode()
    ).hexdigest()[:24]
    return {"summary_id": summary_id, **payload}


class SummaryStore:
    """In-memory and JSON-serializable store of verified function summaries with transitive invalidation."""

    def __init__(self):
        self.summaries: dict[str, dict] = {}
        self.by_pair: dict[tuple[str, str], str] = {}
        self.by_c_entry: dict[str, list[str]] = defaultdict(list)
        self.dependents: dict[str, set[str]] = defaultdict(set)
        self.invalidated_history: list[dict] = []

    def register(self, summary: dict) -> dict:
        if not isinstance(summary, dict) or not summary.get("summary_id"):
            raise ValueError("Invalid summary object")
        if "status" in summary and summary["status"] != "PROVED_SCOPED":
            raise ValueError("Cannot register summary with non-PROVED_SCOPED status")
        if not summary.get("contract_sha256") or not isinstance(summary.get("preconditions"), dict) or not isinstance(summary.get("postconditions"), dict):
            raise ValueError("Summary missing required formal contract/precondition/postcondition fields")
        for dep_id in summary.get("used_summaries", []):
            if dep_id not in self.summaries:
                raise ValueError(f"Cannot register summary with missing/invalidated dependency {dep_id}")
        sid = summary["summary_id"]
        expected=hashlib.sha256(json.dumps({k:v for k,v in summary.items()
            if k not in {"summary_id","solver_seconds","artifact_directory"}},sort_keys=True).encode()).hexdigest()[:24]
        if sid!=expected:
            raise ValueError("Summary digest does not bind the supplied postcondition")
        self.summaries[sid] = copy.deepcopy(summary)
        pair = (summary["c_entry"], summary["rust_entry"])
        self.by_pair[pair] = sid
        if sid not in self.by_c_entry[summary["c_entry"]]:
            self.by_c_entry[summary["c_entry"]].append(sid)
        for dep_id in summary.get("used_summaries", []):
            self.dependents[dep_id].add(sid)
        return summary

    def get_pair(self, c_entry: str, rust_entry: str) -> dict | None:
        sid = self.by_pair.get((c_entry, rust_entry))
        return self.summaries.get(sid) if sid else None

    def get_for_c(self, c_entry: str) -> list[dict]:
        return [self.summaries[sid] for sid in self.by_c_entry.get(c_entry, []) if sid in self.summaries]

    def invalidate_summary(self, summary_id: str, reason: str) -> list[str]:
        """Invalidate a summary and transitively invalidate all caller summaries depending on it."""
        if summary_id not in self.summaries:
            return []
        removed: list[str] = []
        queue = [summary_id]
        visited = set()
        while queue:
            cur = queue.pop(0)
            if cur in visited or cur not in self.summaries:
                continue
            visited.add(cur)
            entry = self.summaries.pop(cur)
            pair = (entry["c_entry"], entry["rust_entry"])
            if self.by_pair.get(pair) == cur:
                self.by_pair.pop(pair, None)
            if cur in self.by_c_entry.get(entry["c_entry"], []):
                self.by_c_entry[entry["c_entry"]].remove(cur)
            removed.append(cur)
            self.invalidated_history.append({
                "summary_id": cur,
                "c_entry": entry["c_entry"],
                "c_name": entry["c_name"],
                "rust_entry": entry["rust_entry"],
                "rust_name": entry["rust_name"],
                "reason": reason if cur == summary_id else f"transitive dependency on invalidated summary {summary_id} ({reason})",
            })
            for child_id in sorted(self.dependents.get(cur, ())):
                if child_id in self.summaries:
                    queue.append(child_id)
        return removed

    def validate_against_inventories(
        self,
        c_inventory: list[dict],
        rust_inventory: list[dict],
        contract_overrides: dict[tuple[str, str], str] | None = None,
    ) -> list[str]:
        """Invalidate any summary whose C/Rust source, body, or contract hash has changed."""
        c_map = {_fn_id(f): f for f in c_inventory}
        r_map = {_fn_id(f): f for f in rust_inventory}
        invalidated: list[str] = []
        for sid, s in list(self.summaries.items()):
            if sid not in self.summaries:
                continue
            cf = c_map.get(s["c_entry"])
            rf = r_map.get(s["rust_entry"])
            if cf is None or rf is None:
                invalidated.extend(self.invalidate_summary(sid, "function removed from inventory"))
                continue
            if cf.get("source_sha256", "") != s["c_source_sha256"] or _body_hash(cf) != s["c_body_sha256"]:
                invalidated.extend(self.invalidate_summary(sid, "C callee source or body modified"))
                continue
            if rf.get("source_sha256", "") != s["rust_source_sha256"] or _body_hash(rf) != s["rust_body_sha256"]:
                invalidated.extend(self.invalidate_summary(sid, "Rust callee source or body modified"))
                continue
            if contract_overrides and (s["c_entry"], s["rust_entry"]) in contract_overrides:
                if contract_overrides[(s["c_entry"], s["rust_entry"])] != s["contract_sha256"]:
                    invalidated.extend(self.invalidate_summary(sid, "callee contract modified"))
                    continue
            # Validate internal memory-effect hash consistency
            if "memory_effects_sha256" in s:
                expected_msha = hashlib.sha256(
                    json.dumps({
                        "aliasing": s.get("preconditions", {}).get("aliasing_contract", {}),
                        "pointer_params": s.get("preconditions", {}).get("pointer_params", []),
                        "effects": s.get("postconditions", {}).get("memory_effects_summary", {}),
                    }, sort_keys=True).encode()
                ).hexdigest()
                if expected_msha != s["memory_effects_sha256"]:
                    invalidated.extend(self.invalidate_summary(sid, "callee memory-effect or aliasing contract modified"))
                    continue
        return invalidated

    def resolve_caller_dependencies(
        self,
        c_fn: dict,
        r_fn: dict,
        c_graph: CallGraph,
        r_graph: CallGraph,
    ) -> dict:
        """Identify verified callee summaries and unverified callee dependencies for (c_fn, r_fn)."""
        cid = _fn_id(c_fn)
        rid = _fn_id(r_fn)
        c_callees = c_graph.edges.get(cid, [])
        r_callees = set(r_graph.edges.get(rid, []))

        matched_summaries = []
        unverified_c_callees = []

        for c_callee_id in c_callees:
            if c_callee_id == cid:
                continue  # Self-recursion is not a compositional helper dependency
            c_summaries = self.get_for_c(c_callee_id)
            if not c_summaries:
                callee_fn = c_graph.nodes.get(c_callee_id, {})
                unverified_c_callees.append({
                    "c_entry": c_callee_id,
                    "c_name": callee_fn.get("name", c_callee_id),
                    "reason": "callee has no verified summary",
                })
                continue
            # Prefer a summary whose Rust callee is directly in r_fn's call neighborhood
            preferred = [s for s in c_summaries if s["rust_entry"] in r_callees]
            selected = preferred[0] if preferred else c_summaries[0]
            matched_summaries.append(selected)

        # Also check if r_fn calls an internal Rust helper that corresponds to r_fn itself
        # (e.g. wrapper function `quadtree_node_isleaf` calling `Node::is_leaf`)
        for r_callee_id in sorted(r_callees):
            if r_callee_id == rid:
                continue
            direct = self.get_pair(cid, r_callee_id)
            if direct and all(s["summary_id"] != direct["summary_id"] for s in matched_summaries):
                matched_summaries.append(direct)

        # Expand transitively so multi-level summary transfer templates have all nested summaries
        seen_sids = {s["summary_id"] for s in matched_summaries}
        queue = list(matched_summaries)
        while queue:
            cur = queue.pop(0)
            for used in cur.get("used_summaries", []):
                usid = used.get("summary_id") if isinstance(used, dict) else used
                if usid in self.summaries and usid not in seen_sids:
                    seen_sids.add(usid)
                    matched_summaries.append(self.summaries[usid])
                    queue.append(self.summaries[usid])

        return {
            "c_entry": cid,
            "rust_entry": rid,
            "c_internal_callees": c_callees,
            "rust_internal_callees": sorted(r_callees),
            "c_unresolved_external_callees": c_graph.unresolved_callees.get(cid, []),
            "verified_callee_summaries": matched_summaries,
            "unverified_c_callees": unverified_c_callees,
            "all_internal_c_callees_verified": len(unverified_c_callees) == 0,
        }

    def to_dict(self) -> dict:
        return {
            "schema_version": 2,
            "total_summaries": len(self.summaries),
            "independent_summaries": sum(1 for s in self.summaries.values() if s["composition_depth"] == 0),
            "composed_summaries": sum(1 for s in self.summaries.values() if s["composition_depth"] > 0),
            "invalidated_count": len(self.invalidated_history),
            "invalidated_history": list(self.invalidated_history),
            "summaries": [self.summaries[k] for k in sorted(self.summaries)],
        }

    @classmethod
    def from_dict(cls, data: dict) -> "SummaryStore":
        store = cls()
        ordered = sorted(
            data.get("summaries", []),
            key=lambda s: (int(s.get("composition_depth", 0)), str(s.get("summary_id", ""))),
        )
        for entry in ordered:
            store.register(dict(entry))
        return store
