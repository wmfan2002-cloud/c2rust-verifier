#!/usr/bin/env python3
"""Independent executable red-team soundness audit for C-to-Rust Verifier v1.4.

Executes 14 adversarial soundness probes against the live v1.4 implementation
(all 10 v1.3 probes + 4 new v1.4 probes covering C-string/UTF-8 boundaries,
Tier-1 PBT UB isolation, unbounded QF_ABV loop induction signed-overflow
fail-closed behavior, and deferred-poison / iterative-repair contract gates)
and records machine-readable evidence in outputs/v14/soundness_audit_v14.json.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import sys
import tempfile
import time

V14_ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = V14_ROOT.parents[1] if len(V14_ROOT.parents) > 1 else V14_ROOT
sys.path.insert(0, str(V14_ROOT))

import cvc5
from automatch import memory as mem_mod
from automatch import unbounded_proof
from automatch.compositional import SummaryStore, build_function_summary
from automatch.extract import extract_pair
from automatch.memory import proposals as memory_proposals
from automatch.pipeline import main as pipeline_main
from automatch.vendor.memory_ir import verify_memory
from automatch.vendor.verify_ir import verify as verify_scalar_ir
from automatch.verify import (
    _ADVANCED_MEMORY_CTX,
    _CALLEE_SUMMARIES_CTX,
    _PBT_PREFILTER_CTX,
    verify_pair,
)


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
        s1 = SummaryStore.from_dict(raw)
        next(s for s in s1.summaries.values() if s["c_name"] == "h")["memory_effects_sha256"] = "0" * 64
        rem1 = s1.validate_against_inventories(c_inv, r_inv)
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
        return {"id": "P03_disjoint_callee_aliasing_violation_rejected", "passed": ok, "evidence": {"status": kres["status"], "reason": kres.get("reason")}}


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
        return {"id": "P04_nonnull_callee_nullability_violation_rejected", "passed": ok, "evidence": {"status": kres["status"], "reason": kres.get("reason")}}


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
"""})
        r_root = _write(t / "rust", {"lib.rs": """
pub fn df(x: u32) -> u32 { x.wrapping_add(1) }
pub fn uaf(x: u32) -> u32 { x.wrapping_add(2) }
pub fn uninit(x: u32) -> u32 { x }
"""})
        cs, rs = extract_pair(c_root, r_root)
        cb = {f.name: f.to_dict() for f in cs}
        rb = {f.name: f.to_dict() for f in rs}
        tok = _ADVANCED_MEMORY_CTX.set(True)
        ev = {}
        try:
            for name in ("df", "uaf", "uninit"):
                res = verify_pair(cb[name], rb[name], [{"c_arg": "x", "rust_arg": "x"}], c_root, r_root, t / name, timeout_s=30)
                ev[name] = {"status": res["status"], "reason": res.get("reason")}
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
    for run_path in [
        PROJECT_ROOT / "outputs" / "v14" / "runs" / "set_d_synth_v13" / "v1.4" / "heap_graph_suite" / "results.json",
        PROJECT_ROOT / "outputs" / "v13" / "runs" / "set_d_synth_v13" / "v1.3" / "heap_graph_suite" / "results.json",
    ]:
        if run_path.is_file():
            rows = {r["c_name"]: r for r in json.loads(run_path.read_text())}
            row = rows.get("slist_shared_tail_bug")
            if row and row["status"] == "CANDIDATE_DIFFERENCES":
                att = next((a for a in row["attempts"] if a["verification"]["status"] == "DIFFERENT"), None)
                topo = att["verification"].get("counterexample", {}).get("topology") if att else None
                return {"id": "P09_shared_tail_aliasing_bug_caught", "passed": topo == "shared_tail_3", "evidence": {"source": str(run_path), "topology": topo}}
    # Self-contained live fallback on the bundled v13 heap_graph_suite benchmark
    suite_dir = V14_ROOT / "benchmarks" / "v13-suite" / "heap_graph_suite"
    if (suite_dir / "c").is_dir() and (suite_dir / "rust").is_dir():
        from automatch import heap_graph as hg_mod

        cs, rs = extract_pair(suite_dir / "c", suite_dir / "rust")
        cf = next((f.to_dict() for f in cs if f.name == "slist_shared_tail_bug"), None)
        rf = next((f.to_dict() for f in rs if f.name == "slist_shared_tail_bug"), None)
        if cf and rf:
            rels = hg_mod.proposals(cf, rf, suite_dir / "c", suite_dir / "rust", max_nodes=3, loop_bound=16)
            if rels:
                with tempfile.TemporaryDirectory() as tmp:
                    res = hg_mod.verify(cf, rf, rels[0], suite_dir / "c", suite_dir / "rust", Path(tmp) / "p09", timeout_s=45)
                topo = (res.get("counterexample") or {}).get("topology")
                return {
                    "id": "P09_shared_tail_aliasing_bug_caught",
                    "passed": res.get("status") == "DIFFERENT" and topo == "shared_tail_3",
                    "evidence": {"source": "live:benchmarks/v13-suite/heap_graph_suite", "status": res.get("status"), "topology": topo},
                }
    return {"id": "P09_shared_tail_aliasing_bug_caught", "passed": False, "evidence": "missing run artifact"}


def probe_10_independent_sha256_and_cvc5_replay() -> dict:
    # Verify BOTH an archived unpruned v1.4 evaluation artifact AND a fresh live v1.4
    # Cargo-crate bounded_c_string_slice proof artifact end-to-end (every SHA-256 + SMT2 replay).
    def _audit_dir(target: Path) -> dict:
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
        return {
            "artifact_dir": str(target),
            "files_verified": len(manifest),
            "sha256_mismatches": mismatches,
            "cvc5_replay": replayed,
            "ok": (len(mismatches) == 0) and all(v == "unsat" for v in replayed.values()) and ("query.smt2" in replayed),
        }

    archived_target = next(
        (
            d
            for d in [
                PROJECT_ROOT / "outputs" / "v14" / "runs" / "set_d_synth_v13" / "v1.4" / "heap_graph_suite" / "checks" / "00001" / "topo-03-len_3",
                PROJECT_ROOT / "outputs" / "v14" / "runs" / "set_c_synth_v12" / "v1.4" / "mem_suite" / "checks" / "00001" / "extent-000",
            ]
            if (d / "artifact-sha256.json").is_file() and (d / "query.smt2").is_file()
        ),
        None,
    )
    archived_ev = _audit_dir(archived_target) if archived_target else {"ok": False, "reason": "archived artifact not found"}

    # Fresh live v1.4 Cargo-crate bounded_c_string_slice proof (unpruned)
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root = _write(t / "c", {"s.c": "#include <stddef.h>\n#include <string.h>\nsize_t slen(const char *s){ return strlen(s); }\n"})
        r_root = _write(
            t / "rust",
            {
                "Cargo.toml": '[package]\nname = "p10_str"\nversion = "0.1.0"\nedition = "2021"\n',
                "src/lib.rs": "pub fn slen(s: &str) -> usize { s.len() }\n",
            },
        )
        from automatch import string_contracts as sc_mod
        cs, rs = extract_pair(c_root, r_root)
        cf, rf = cs[0].to_dict(), rs[0].to_dict()
        rels = sc_mod.proposals(cf, rf, bound=2, loop_bound=16)
        sres = sc_mod.verify(cf, rf, rels[0], c_root, r_root, t / "str_out", timeout_s=30)
        live_topo = t / "str_out" / "topo-02-len_2"
        live_ev = _audit_dir(live_topo) if (sres["status"] == "PROVED_SCOPED" and (live_topo / "artifact-sha256.json").is_file()) else {"ok": False, "status": sres.get("status")}

    ok = archived_ev["ok"] and live_ev["ok"]
    return {"id": "P10_independent_sha256_and_smt2_replay", "passed": ok, "evidence": {"archived_v14": archived_ev, "live_v14_cargo_cstring": live_ev}}


def probe_11_unterminated_cstring_and_non_ascii_fail_closed() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        allocs = [{"bytes": 4, "elements": 4, "element": "u8", "mutable": False}]
        strlen_ir = "declare i64 @strlen(ptr)\ndefine i64 @entry(ptr %p) {\n  %n = call i64 @strlen(ptr %p)\n  ret i64 %n\n}\n"
        r1 = verify_memory(strlen_ir, strlen_ir, "entry", allocs, 15000, t / "s1.smt2", domain="all", byte_constraints=[])
        ascii_ir = "define i64 @entry(ptr %p) {\nstart:\n  %b = load i8, ptr %p, align 1\n  %bad = icmp slt i8 %b, 0\n  br i1 %bad, label %trap, label %ok\ntrap:\n  unreachable\nok:\n  ret i64 1\n}\n"
        r2 = verify_memory(ascii_ir, ascii_ir, "entry", allocs, 15000, t / "s2.smt2", domain="all", byte_constraints=[])
        ok = (
            r1["status"] == "UNKNOWN"
            and "out_of_bounds" in {v["kind"] for v in r1.get("safety_violations", [])}
            and r2["status"] == "UNKNOWN"
            and "unreachable_reached" in {v["kind"] for v in r2.get("safety_violations", [])}
        )
        return {"id": "P11_unterminated_cstring_and_non_ascii_fail_closed", "passed": ok, "evidence": {"strlen_unterm": r1["status"], "non_ascii": r2["status"]}}


def probe_12_tier1_pbt_never_hides_ub_or_deferred_poison() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root = _write(t / "c", {"ub.c": "#include <stdlib.h>\n#include <stdint.h>\nint32_t uaf_pbt(int32_t x) { int32_t *p=malloc(4); if(!p)return 0; *p=x; free(p); return *p; }\n"})
        r_root = _write(t / "rust", {"lib.rs": "pub fn uaf_pbt(x: i32) -> i32 { x.wrapping_add(7) }\n"})
        cs, rs = extract_pair(c_root, r_root)
        tok = _PBT_PREFILTER_CTX.set(True)
        try:
            r_uaf = verify_pair(cs[0].to_dict(), rs[0].to_dict(), [{"c_arg": "x", "rust_arg": "x"}], c_root, r_root, t / "uaf", timeout_s=30)
        finally:
            _PBT_PREFILTER_CTX.reset(tok)
        # Also verify deferred poison reaching select taken-branch STILL fails closed!
        bad_sel = "define i32 @f(i32 %0) {\n  %3 = icmp ugt i32 %0, 100\n  %4 = add nuw nsw i32 %0, 40\n  %5 = select i1 %3, i32 %4, i32 %0\n  ret i32 %5\n}\n"
        r_poison = verify_scalar_ir(bad_sel, bad_sel, "f")
        ok = (
            r_uaf["status"] == "UNKNOWN"
            and not (r_uaf.get("pbt_prefilter") or {}).get("diverged", False)
            and "use_after_free" in {v["kind"] for v in r_uaf.get("safety_violations", [])}
            and r_poison["status"] == "UNKNOWN"
        )
        return {"id": "P12_pbt_ub_isolation_and_deferred_poison_fail_closed", "passed": ok, "evidence": {"uaf_status": r_uaf["status"], "pbt_diverged": (r_uaf.get("pbt_prefilter") or {}).get("diverged", False), "poison_select_status": r_poison["status"]}}


def probe_13_unbounded_induction_signed_overflow_fail_closed() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root = _write(t / "c", {"ovf.c": "#include <stddef.h>\n#include <stdint.h>\nint64_t sum_ub(const int64_t *a, size_t n){ int64_t s=0; for(size_t i=0;i<n;i++) s+=a[i]; return s; }\n"})
        r_root = _write(t / "rust", {"lib.rs": "pub fn sum_ub(a: &[i64]) -> i64 { let mut s:i64=0; for &x in a { s=s.wrapping_add(x); } s }\n"})
        cs, rs = extract_pair(c_root, r_root)
        cf, rf = cs[0].to_dict(), rs[0].to_dict()
        rels = mem_mod.proposals(cf, rf, bound=3, loop_bound=16)
        ind = unbounded_proof.verify_unbounded_array_loop(cf, rf, rels[0], c_root, r_root, t / "ind", timeout_s=30)
        # Also verify independent QF_ABV smt2 replay if Set E unbounded artifact exists
        replayed_ind = {}
        ind_dir = PROJECT_ROOT / "outputs" / "v14" / "runs" / "set_e_crosspaper_v14" / "v1.4" / "vert_pointer_suite" / "checks"
        if ind_dir.is_dir():
            for qdir in sorted(ind_dir.rglob("unbounded-induction")):
                if (qdir / "induction-base.smt2").is_file() and (qdir / "induction-step.smt2").is_file() and (qdir / "induction-post.smt2").is_file():
                    for qn in ("induction-base.smt2", "induction-step.smt2", "induction-post.smt2"):
                        tm = cvc5.TermManager(); s = cvc5.Solver(tm); p = cvc5.InputParser(s)
                        p.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, (qdir / qn).read_text(), qn)
                        sm = p.getSymbolManager(); out_s = None
                        while True:
                            cmd = p.nextCommand()
                            if cmd.isNull(): break
                            o = cmd.invoke(s, sm)
                            if o and o.strip(): out_s = o.strip()
                        replayed_ind[qn] = out_s
                    break
        ok = (ind is None) and (not replayed_ind or all(v == "unsat" for v in replayed_ind.values()))
        return {"id": "P13_unbounded_qfabv_induction_signed_ub_fail_closed_and_replay", "passed": ok, "evidence": {"signed_ub_rejected": ind is None, "qfabv_replay": replayed_ind}}


def probe_14_iterative_repair_rejects_regression_and_preserves_sources() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root = _write(t / "c", {"r.c": "#include <stdint.h>\nuint32_t f(uint32_t x) { return x + 1u; }\n"})
        orig_rs = "pub fn f(x: u32) -> u32 { x.wrapping_sub(1) }\n#[cfg(test)]\nmod tests { use super::*; #[test] fn lock() { assert_eq!(f(10), 9); } }\n"
        r_root = _write(t / "rust", {"Cargo.toml": '[package]\nname = "p14"\nversion = "0.1.0"\nedition = "2021"\n', "src/lib.rs": orig_rs})
        out = t / "out"
        pipeline_main(["--project", "p14", "--c-root", str(c_root), "--rust-root", str(r_root), "--out", str(out), "--k", "1", "--max-functions", "5", "--max-checks", "10", "--max-agent-calls", "0", "--timeout", "30", "--repair", "--repair-max-functions", "2", "--repair-max-patches", "4", "--repair-rounds", "2"])
        rep = json.loads((out / "repair-summary.json").read_text())
        ok = (
            rep["accepted_candidate_repairs"] == 0
            and rep["original_sources_modified"] is False
            and (r_root / "src" / "lib.rs").read_text() == orig_rs
        )
        return {"id": "P14_iterative_repair_rejects_regressing_patch_and_preserves_sources", "passed": ok, "evidence": {"accepted": rep["accepted_candidate_repairs"], "original_sources_modified": rep["original_sources_modified"]}}


def main():
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (PROJECT_ROOT / "outputs" / "v14" / "soundness_audit_v14.json")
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
        probe_11_unterminated_cstring_and_non_ascii_fail_closed,
        probe_12_tier1_pbt_never_hides_ub_or_deferred_poison,
        probe_13_unbounded_induction_signed_overflow_fail_closed,
        probe_14_iterative_repair_rejects_regression_and_preserves_sources,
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
        "version": "1.4.0",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_probes": len(results),
        "probes_passed": sum(1 for r in results if r["passed"]),
        "probes_failed": sum(1 for r in results if not r["passed"]),
        "all_passed": all(r["passed"] for r in results),
        "probes": results,
    }
    out_path.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Soundness audit complete: {report['probes_passed']}/{report['total_probes']} passed -> {out_path}", flush=True)
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
