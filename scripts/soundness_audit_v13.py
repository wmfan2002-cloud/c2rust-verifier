#!/usr/bin/env python3
"""Independent executable red-team soundness audit for C-to-Rust Verifier v1.3.

Executes 10 adversarial soundness probes against the live v1.3 implementation and
records machine-readable evidence in outputs/v13/soundness_audit_v13.json.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import time

V13_ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = V13_ROOT.parents[1]
sys.path.insert(0, str(V13_ROOT))

import cvc5
from automatch.compositional import SummaryStore, build_function_summary
from automatch.extract import extract_pair
from automatch.memory import proposals as memory_proposals
from automatch.pipeline import main as pipeline_main
from automatch.vendor.memory_ir import verify_memory
from automatch.verify import _ADVANCED_MEMORY_CTX, _CALLEE_SUMMARIES_CTX, verify_pair


def _write(root: Path, files: dict[str, str]) -> Path:
    root.mkdir(parents=True, exist_ok=True)
    for rel, txt in files.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(txt)
    return root


def probe_1_forged_summaries() -> dict:
    store = SummaryStore()
    caught = []
    try:
        store.register({"summary_id": "bad1", "c_entry": "c:a", "rust_entry": "rust:a", "status": "UNKNOWN", "composition_depth": 0})
    except ValueError as e:
        caught.append(f"non_proved_status: {e}")
    try:
        store.register({"summary_id": "bad2", "c_entry": "c:a", "rust_entry": "rust:a", "composition_depth": 0})
    except ValueError as e:
        caught.append(f"missing_contract_fields: {e}")
    try:
        build_function_summary(
            {"id": "c:a", "name": "a", "file": "a.c", "source_sha256": "a" * 64, "params": [], "return_type": "int"},
            {"id": "rust:a", "name": "a", "file": "a.rs", "source_sha256": "b" * 64, "params": [], "return_type": "i32"},
            [],
            {"status": "PROVED_SCOPED", "native_validation": {"all_agree": False}, "query_replay": {"matches": True}},
            Path("/nonexistent"),
        )
    except ValueError as e:
        caught.append(f"missing_native_validation: {e}")
    try:
        build_function_summary(
            {"id": "c:a", "name": "a", "file": "a.c", "source_sha256": "a" * 64, "params": [], "return_type": "int"},
            {"id": "rust:a", "name": "a", "file": "a.rs", "source_sha256": "b" * 64, "params": [], "return_type": "i32"},
            [],
            {"status": "PROVED_SCOPED", "native_validation": {"all_agree": True}, "query_replay": {"matches": False}},
            Path("/nonexistent"),
        )
    except ValueError as e:
        caught.append(f"missing_query_replay: {e}")
    return {"id": "P01_forged_summary_rejection", "passed": len(caught) == 4, "evidence": caught}


def probe_2_transitive_invalidation() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root = _write(t / "c", {"m.c": "#include <stdint.h>\n__attribute__((noinline))\nuint32_t h(uint32_t *p){ *p += 1u; return *p; }\nuint32_t g(uint32_t *p){ h(p); return h(p); }\n"})
        r_root = _write(t / "rust", {"lib.rs": "#[inline(never)]\npub fn h(p: &mut u32) -> u32 { *p = (*p).wrapping_add(1); *p }\npub fn g(p: &mut u32) -> u32 { h(p); h(p) }\n"})
        out = t / "out"
        pipeline_main(["--project", "audit_inv", "--c-root", str(c_root), "--rust-root", str(r_root), "--out", str(out), "--k", "1", "--rounds", "1", "--permutations", "2", "--memory-max-elements", "1", "--timeout", "30"])
        c_inv = json.loads((out / "inventory-c.json").read_text())
        r_inv = json.loads((out / "inventory-rust.json").read_text())
        raw = json.loads((out / "function-summaries.json").read_text())
        # Tamper memory_effects_sha256 on callee
        s1 = SummaryStore.from_dict(raw)
        next(s for s in s1.summaries.values() if s["c_name"] == "h")["memory_effects_sha256"] = "0" * 64
        rem1 = s1.validate_against_inventories(c_inv, r_inv)
        # Tamper c_source_sha256 on callee
        s2 = SummaryStore.from_dict(raw)
        next(s for s in s2.summaries.values() if s["c_name"] == "h")["c_source_sha256"] = "f" * 64
        rem2 = s2.validate_against_inventories(c_inv, r_inv)
        ok = len(rem1) == 2 and len(s1.summaries) == 0 and len(rem2) == 2 and len(s2.summaries) == 0
        return {"id": "P02_transitive_effect_and_source_invalidation", "passed": ok, "evidence": {"effect_tamper_removed": len(rem1), "source_tamper_removed": len(rem2)}}


def probe_3_aliasing_precondition() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root = _write(t / "c", {"a.c": "#include <stdint.h>\n__attribute__((noinline))\nuint32_t d(uint32_t *x, uint32_t *y){ *x+=1u; *y+=2u; return *x+*y; }\nuint32_t bad(uint32_t *p){ return d(p, p); }\n"})
        r_root = _write(t / "rust", {"lib.rs": "#[inline(never)]\npub fn d(x: &mut u32, y: &mut u32) -> u32 { *x=(*x).wrapping_add(1); *y=(*y).wrapping_add(2); (*x).wrapping_add(*y) }\npub unsafe fn bad(p: *mut u32) -> u32 { *p=(*p).wrapping_add(3); (*p).wrapping_mul(2) }\n"})
        cs, rs = extract_pair(c_root, r_root)
        cb = {f.name: {**f.to_dict(), "id": f"c:{f.name}"} for f in cs}
        rb = {f.name: {**f.to_dict(), "id": f"rust:{f.name}"} for f in rs}
        tok_m = _ADVANCED_MEMORY_CTX.set(True)
        try:
            cm = memory_proposals(cb["d"], rb["d"], 1, 4, 16, advanced_memory=True)[0]
            cres = verify_pair(cb["d"], rb["d"], cm, c_root, r_root, t / "c1", timeout_s=30)
            csum = build_function_summary(cb["d"], rb["d"], cm, cres, t / "c1")
            km = memory_proposals(cb["bad"], rb["bad"], 1, 4, 16, advanced_memory=True)[0]
            tok_s = _CALLEE_SUMMARIES_CTX.set([csum])
            try:
                kres = verify_pair(cb["bad"], rb["bad"], km, c_root, r_root, t / "c2", timeout_s=30)
            finally:
                _CALLEE_SUMMARIES_CTX.reset(tok_s)
        finally:
            _ADVANCED_MEMORY_CTX.reset(tok_m)
        ok = kres["status"] == "UNKNOWN" and "callee_aliasing_precondition_violation" in kres.get("reason", "")
        return {"id": "P03_disjoint_callee_aliasing_violation_rejected", "passed": ok, "evidence": {"status": kres["status"], "reason": kres.get("reason"), "category": kres.get("diagnosis", {}).get("category")}}


def probe_4_nullability_precondition() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root = _write(t / "c", {"n.c": "#include <stdint.h>\n__attribute__((noinline))\nuint32_t rn(const uint32_t *p){ return *p + 5u; }\nuint32_t badn(const uint32_t *p){ return rn(p) + 1u; }\n"})
        r_root = _write(t / "rust", {"lib.rs": "#[inline(never)]\npub fn rn(p: &u32) -> u32 { (*p).wrapping_add(5) }\npub fn badn(p: Option<&u32>) -> u32 { match p { Some(r) => rn(r).wrapping_add(1), None => 0 } }\n"})
        cs, rs = extract_pair(c_root, r_root)
        cb = {f.name: {**f.to_dict(), "id": f"c:{f.name}"} for f in cs}
        rb = {f.name: {**f.to_dict(), "id": f"rust:{f.name}"} for f in rs}
        tok_m = _ADVANCED_MEMORY_CTX.set(True)
        try:
            cm = memory_proposals(cb["rn"], rb["rn"], 1, 4, 16, advanced_memory=True)[0]
            cres = verify_pair(cb["rn"], rb["rn"], cm, c_root, r_root, t / "c1", timeout_s=30)
            csum = build_function_summary(cb["rn"], rb["rn"], cm, cres, t / "c1")
            km = memory_proposals(cb["badn"], rb["badn"], 1, 4, 16, advanced_memory=True)[0]
            tok_s = _CALLEE_SUMMARIES_CTX.set([csum])
            try:
                kres = verify_pair(cb["badn"], rb["badn"], km, c_root, r_root, t / "c2", timeout_s=30)
            finally:
                _CALLEE_SUMMARIES_CTX.reset(tok_s)
        finally:
            _ADVANCED_MEMORY_CTX.reset(tok_m)
        ok = kres["status"] == "UNKNOWN" and "callee_nullability_precondition_violation" in kres.get("reason", "")
        return {"id": "P04_nonnull_callee_nullability_violation_rejected", "passed": ok, "evidence": {"status": kres["status"], "reason": kres.get("reason"), "category": kres.get("diagnosis", {}).get("category")}}


def probe_5_heap_elision_and_memory_safety() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root = _write(t / "c", {"h.c": """
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
uint32_t df(uint32_t x){ uint32_t *p=malloc(4); if(!p)return 0; *p=x+1u; uint32_t v=*p; free(p); free(p); return v; }
uint32_t uaf(uint32_t x){ uint32_t *p=malloc(4); if(!p)return 0; *p=x+2u; free(p); return *p; }
uint32_t uninit(uint32_t x){ uint32_t *p=malloc(4); if(!p)return 0; uint32_t v; memcpy(&v,p,4); free(p); return v+x; }
typedef struct { uint32_t *a; uint32_t *b; } Pair;
void leaky(Pair *p){ free(p->a); free(p); }
"""})
        r_root = _write(t / "rust", {"lib.rs": """
pub fn df(x: u32) -> u32 { x.wrapping_add(1) }
pub fn uaf(x: u32) -> u32 { x.wrapping_add(2) }
pub fn uninit(x: u32) -> u32 { x }
pub struct Pair { pub a: Box<u32>, pub b: Box<u32> }
pub fn leaky(p: Box<Pair>) { drop(p); }
"""})
        cs, rs = extract_pair(c_root, r_root)
        cb = {f.name: f.to_dict() for f in cs}
        rb = {f.name: f.to_dict() for f in rs}
        tok = _ADVANCED_MEMORY_CTX.set(True)
        ev = {}
        try:
            for name in ("df", "uaf", "uninit"):
                res = verify_pair(cb[name], rb[name], [{"c_arg": "x", "rust_arg": "x"}], c_root, r_root, t / name, timeout_s=30)
                ev[name] = {"status": res["status"], "reason": res.get("reason"), "category": res.get("diagnosis", {}).get("category")}
        finally:
            _ADVANCED_MEMORY_CTX.reset(tok)
        ok = (
            ev["df"]["status"] == "UNKNOWN" and "double_free" in ev["df"]["reason"]
            and ev["uaf"]["status"] == "UNKNOWN" and "use_after_free" in ev["uaf"]["reason"]
            and ev["uninit"]["status"] == "UNKNOWN" and "uninitialized_read" in ev["uninit"]["reason"]
        )
        return {"id": "P05_compiler_heap_elision_closed_uaf_df_uninit", "passed": ok, "evidence": ev}


def probe_6_cyclic_list_and_recursion_cutoff() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        cyc_ir = """
define i32 @walk(ptr %head) {
entry:
  br label %loop
loop:
  %cur = phi ptr [ %head, %entry ], [ %nxt, %body ]
  %acc = phi i32 [ 0, %entry ], [ %acc2, %body ]
  %isnull = icmp eq ptr %cur, null
  br i1 %isnull, label %done, label %body
body:
  %v = load i32, ptr %cur, align 4
  %acc2 = add i32 %acc, %v
  %np = getelementptr inbounds i8, ptr %cur, i64 8
  %nxt = load ptr, ptr %np, align 8
  br label %loop
done:
  ret i32 %acc
}
"""
        allocs = [{"bytes": 16, "elements": 16, "element": "u8", "mutable": True}]
        hg = {"nodes": [{"aid": 0, "size": 16, "ptr_fields": [{"offset": 8, "target_aid": 0}]}], "observable_nodes": [0]}
        res = verify_memory(cyc_ir, cyc_ir, "walk", allocs, 15000, t / "cyc.smt2", loop_bound=4, advanced_memory=True, heap_graph=hg)
        ok = res["status"] == "UNKNOWN" and "loop_bound_cutoff" in res.get("reason", "")
        return {"id": "P06_cyclic_list_cutoff_rejected", "passed": ok, "evidence": {"status": res["status"], "reason": res.get("reason")}}


def probe_7_nan_payload_store_fail_closed() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        ir = """
define i32 @f(ptr %out, double %x, double %y) {
entry:
  %s = fadd double %x, %y
  store double %s, ptr %out, align 8
  ret i32 0
}
"""
        allocs = [{"bytes": 8, "elements": 1, "element": "f64", "mutable": True}]
        res = verify_memory(ir, ir, "f", allocs, 15000, t / "nan.smt2", advanced_memory=True)
        ok = res["status"] == "UNKNOWN" and "NaN-payload policy" in res.get("reason", "")
        return {"id": "P07_computed_fp_store_nan_policy_fail_closed", "passed": ok, "evidence": {"status": res["status"], "reason": res.get("reason")}}


def probe_8_forged_inttoptr_rejected() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        ir = """
define i32 @f(ptr %out, i64 %raw) {
entry:
  %p = inttoptr i64 %raw to ptr
  %v = load i32, ptr %p, align 4
  store i32 %v, ptr %out, align 4
  ret i32 %v
}
"""
        allocs = [{"bytes": 4, "elements": 1, "element": "u32", "mutable": True}]
        res = verify_memory(ir, ir, "f", allocs, 15000, t / "i2p.smt2", advanced_memory=True)
        ok = res["status"] == "UNKNOWN" and "unsupported instruction" in res.get("reason", "")
        return {"id": "P08_forged_arbitrary_inttoptr_rejected", "passed": ok, "evidence": {"status": res["status"], "reason": res.get("reason")}}


def probe_9_shared_tail_aliasing_bug_caught() -> dict:
    # Verify from live Set D artifacts if available, else run fresh
    run_path = PROJECT_ROOT / "outputs" / "v13" / "runs" / "set_d_synth_v13" / "v1.3" / "heap_graph_suite" / "results.json"
    if run_path.is_file():
        rows = {r["c_name"]: r for r in json.loads(run_path.read_text())}
        row = rows.get("slist_shared_tail_bug")
        if row and row["status"] == "CANDIDATE_DIFFERENCES":
            att = next((a for a in row["attempts"] if a["verification"]["status"] == "DIFFERENT"), None)
            topo = att["verification"].get("counterexample", {}).get("topology") if att else None
            return {"id": "P09_shared_tail_aliasing_bug_caught", "passed": topo == "shared_tail_3", "evidence": {"source": str(run_path), "topology": topo, "confirmed": att["verification"]["counterexample"]["confirmed"]}}
    return {"id": "P09_shared_tail_aliasing_bug_caught", "passed": False, "evidence": "missing run artifact"}


def probe_10_independent_sha256_and_cvc5_replay() -> dict:
    # Pick a real v1.3 proof artifact (quadtree_bounds_new or heap_graph_suite slist_sum) and independently verify every SHA-256 & replay SMT2
    cand_dirs = [
        PROJECT_ROOT / "outputs" / "v13" / "runs" / "set_d_synth_v13" / "v1.3" / "heap_graph_suite" / "checks" / "00001" / "topo-03-len_3",
        PROJECT_ROOT / "outputs" / "v13" / "runs" / "set_b_real9" / "v1.3" / "quadtree" / "checks" / "00001",
    ]
    target = next((d for d in cand_dirs if (d / "artifact-sha256.json").is_file() and (d / "query.smt2").is_file()), None)
    if target is None:
        return {"id": "P10_independent_sha256_and_smt2_replay", "passed": False, "evidence": "no check artifact found"}
    manifest = json.loads((target / "artifact-sha256.json").read_text())
    mismatches = []
    for rel, expected_sha in manifest.items():
        p = target / rel
        if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest() != expected_sha:
            mismatches.append(rel)
    replayed = {}
    for qname in ("memory-safety.smt2", "query.smt2"):
        qp = target / qname
        if qp.is_file():
            tm = cvc5.TermManager()
            solver = cvc5.Solver(tm)
            parser = cvc5.InputParser(solver)
            parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, qp.read_text(), qname)
            sm = parser.getSymbolManager()
            res_str = None
            while True:
                cmd = parser.nextCommand()
                if cmd.isNull():
                    break
                out = cmd.invoke(solver, sm)
                if out and out.strip():
                    res_str = out.strip()
            replayed[qname] = res_str
    ok = (len(mismatches) == 0) and all(v == "unsat" for v in replayed.values()) and ("query.smt2" in replayed)
    return {"id": "P10_independent_sha256_and_smt2_replay", "passed": ok, "evidence": {"artifact_dir": str(target), "files_verified": len(manifest), "sha256_mismatches": mismatches, "cvc5_replay": replayed}}


def main():
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (PROJECT_ROOT / "outputs" / "v13" / "soundness_audit_v13.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    probes = [
        probe_1_forged_summaries,
        probe_2_transitive_invalidation,
        probe_3_aliasing_precondition,
        probe_4_nullability_precondition,
        probe_5_heap_elision_and_memory_safety,
        probe_6_cyclic_list_and_recursion_cutoff,
        probe_7_nan_payload_store_fail_closed,
        probe_8_forged_inttoptr_rejected,
        probe_9_shared_tail_aliasing_bug_caught,
        probe_10_independent_sha256_and_cvc5_replay,
    ]
    results = []
    for fn in probes:
        t0 = time.monotonic()
        r = fn()
        r["seconds"] = round(time.monotonic() - t0, 3)
        results.append(r)
        print(f"  [{'PASS' if r['passed'] else 'FAIL'}] {r['id']} ({r['seconds']}s)", flush=True)
    report = {
        "schema_version": 1,
        "version": "1.3.0",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_probes": len(results),
        "passed_probes": sum(1 for r in results if r["passed"]),
        "all_passed": all(r["passed"] for r in results),
        "probes": results,
    }
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Soundness audit: {report['passed_probes']}/{report['total_probes']} passed -> {out_path}")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
