#!/usr/bin/env python3
"""Independent executable adversarial soundness audit for C-to-Rust Verifier v1.6 (19 probes).

Executes all 18 frozen adversarial probes from v1.4/v1.5 (P01–P18, with P10 performing
live independent SHA-256 + cvc5 SMT-LIB 2.6 replay on both a Cargo bounded_c_string_slice
proof and a bounded_heap_graph proof so it remains self-contained without archived output dirs)
plus a new v1.6 probe:
  - P19: Strictly disjoint SHA-256 val/eval fuzz splits (overlap == 0), decomposed repair
         Gate 1 (Cargo unit-test regression rejection), `#[cfg(test)]` tamper rejection,
         original-source SHA-256 immutability, and strict `formally_proved: False` invariant.
"""
from __future__ import annotations

import hashlib
import json
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PROJECT_ROOT = ROOT.parents[1] if len(ROOT.parents) > 1 else ROOT
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

import cvc5
import soundness_audit_v14 as v14_audit
import soundness_audit_v15 as v15_audit
from automatch import heap_graph as hg_mod
from automatch import string_contracts as sc_mod
from automatch.diff_fuzz import evaluate_differential_fuzz, generate_disjoint_fuzz_splits
from automatch.extract import extract_pair
from automatch.fuzz_repair import decomposed_fuzz_repair


def _audit_smt_artifact_dir(target: Path) -> dict:
    manifest = json.loads((target / "artifact-sha256.json").read_text(encoding="utf-8"))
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
            parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, qp.read_text(encoding="utf-8"), qname)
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


def probe_10_live_sha256_and_cvc5_replay_dual() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        # 1. Live Cargo bounded_c_string_slice proof
        c_str = v14_audit._write(
            t / "c_str",
            {"s.c": "#include <stddef.h>\n#include <string.h>\nsize_t slen(const char *s){ return strlen(s); }\n"},
        )
        r_str = v14_audit._write(
            t / "r_str",
            {
                "Cargo.toml": '[package]\nname = "p10_str"\nversion = "0.1.0"\nedition = "2021"\n',
                "src/lib.rs": "pub fn slen(s: &str) -> usize { s.len() }\n",
            },
        )
        cs, rs = extract_pair(c_str, r_str)
        cf, rf = cs[0].to_dict(), rs[0].to_dict()
        rels = sc_mod.proposals(cf, rf, bound=2, loop_bound=16)
        sres = sc_mod.verify(cf, rf, rels[0], c_str, r_str, t / "str_out", timeout_s=45)
        str_topo = t / "str_out" / "topo-02-len_2"
        str_ev = (
            _audit_smt_artifact_dir(str_topo)
            if (sres["status"] == "PROVED_SCOPED" and (str_topo / "artifact-sha256.json").is_file())
            else {"ok": False, "status": sres.get("status")}
        )

        # 2. Live bounded_heap_graph proof (singly linked list sum)
        c_hg = v14_audit._write(
            t / "c_hg",
            {
                "list.c": (
                    "#include <stdint.h>\n#include <stddef.h>\n"
                    "typedef struct Node { uint32_t val; struct Node *next; } Node;\n"
                    "uint32_t list_sum(const Node *p) { uint32_t s = 0; while (p) { s += p->val; p = p->next; } return s; }\n"
                )
            },
        )
        r_hg = v14_audit._write(
            t / "r_hg",
            {
                "Cargo.toml": '[package]\nname = "p10_hg"\nversion = "0.1.0"\nedition = "2021"\n',
                "src/lib.rs": (
                    "pub struct Node { pub val: u32, pub next: Option<Box<Node>> }\n"
                    "pub fn list_sum(mut p: Option<&Node>) -> u32 {\n"
                    "    let mut s = 0u32;\n"
                    "    while let Some(n) = p { s = s.wrapping_add(n.val); p = n.next.as_deref(); }\n"
                    "    s\n"
                    "}\n"
                ),
            },
        )
        cs2, rs2 = extract_pair(c_hg, r_hg)
        cf2, rf2 = cs2[0].to_dict(), rs2[0].to_dict()
        hrels = hg_mod.proposals(cf2, rf2, c_hg, r_hg, max_nodes=2, loop_bound=8)
        hres = hg_mod.verify(cf2, rf2, hrels[0], c_hg, r_hg, t / "hg_out", timeout_s=45) if hrels else {"status": "NO_REL"}
        hg_topo = t / "hg_out" / "topo-02-len_2"
        hg_ev = (
            _audit_smt_artifact_dir(hg_topo)
            if (hres["status"] == "PROVED_SCOPED" and (hg_topo / "artifact-sha256.json").is_file())
            else {"ok": False, "status": hres.get("status")}
        )

    ok = bool(str_ev.get("ok")) and bool(hg_ev.get("ok"))
    return {
        "id": "P10_independent_sha256_and_smt2_replay",
        "passed": ok,
        "evidence": {"live_cargo_cstring": str_ev, "live_heap_graph": hg_ev},
    }


def probe_19_v16_disjoint_splits_and_decomposed_repair_soundness() -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        c_root, r_root, h_dir = t / "c", t / "rust", t / "harness"
        c_root.mkdir()
        (r_root / "src").mkdir(parents=True)
        (h_dir / "seeds").mkdir(parents=True)

        (c_root / "calc.c").write_text(
            "#include <stdint.h>\n"
            "int32_t step_a(uint8_t x) { return (x > 100) ? ((int32_t)x + 10) : ((int32_t)x + 1); }\n",
            encoding="utf-8",
        )
        (r_root / "Cargo.toml").write_text(
            '[package]\nname = "p19_rs"\nversion = "0.1.0"\nedition = "2021"\n',
            encoding="utf-8",
        )
        orig_rs = (
            "pub fn step_a(x: u8) -> i32 {\n"
            "    if x > 100 { (x as i32) - 5 } else { (x as i32) + 1 }\n"
            "}\n"
            "#[cfg(test)]\n"
            "mod tests {\n"
            "    use super::*;\n"
            "    #[test]\n"
            "    fn small_case() { assert_eq!(step_a(10), 11); }\n"
            "}\n"
        )
        (r_root / "src/lib.rs").write_text(orig_rs, encoding="utf-8")
        (h_dir / "seeds/s0.bin").write_bytes(bytes([10]))
        (h_dir / "seeds/s1.bin").write_bytes(bytes([150]))
        (h_dir / "c_harness.c").write_text(
            """#include <stdint.h>
#include <stddef.h>
extern int32_t step_a(uint8_t x);
typedef struct { int32_t status; int64_t ret_code; uint64_t out_hash; uint32_t out_len; uint8_t preview[64]; char note[128]; } DiffOutcome;
void diff_c_oracle(const uint8_t *data, size_t size, DiffOutcome *out) {
    uint8_t x = size ? data[0] : 0;
    int32_t r = step_a(x);
    out->status = 0; out->ret_code = r; out->out_hash = (uint64_t)(uint32_t)r; out->out_len = 4;
}
""",
            encoding="utf-8",
        )
        (h_dir / "rust_bridge.rs").write_text(
            """#[repr(C)]
pub struct DiffOutcome { pub status: i32, pub ret_code: i64, pub out_hash: u64, pub out_len: u32, pub preview: [u8; 64], pub note: [u8; 128] }
#[no_mangle]
pub unsafe extern "C" fn diff_rust_candidate(data: *const u8, size: usize, out: *mut DiffOutcome) {
    let out_ref = &mut *out;
    let x = if data.is_null() || size == 0 { 0 } else { *data };
    let r = p19_rs::step_a(x);
    out_ref.status = 0; out_ref.ret_code = r as i64; out_ref.out_hash = (r as u32) as u64; out_ref.out_len = 4;
}
""",
            encoding="utf-8",
        )
        spec = {
            "name": "p19",
            "c_sources": ["calc.c"],
            "c_includes": ["."],
            "c_flags": ["-std=c11"],
            "coverage_files": ["calc.c"],
            "c_harness": "c_harness.c",
            "rust_bridge": "rust_bridge.rs",
            "rust_crate_name": "p19_rs",
            "seed_dir": "seeds",
        }
        splits = generate_disjoint_fuzz_splits(
            spec, c_root, h_dir, t / "splits",
            val_iters=400, eval_iters=600, max_len=8, val_max_corpus=40, eval_max_corpus=60,
        )
        val_dir = Path(splits["repair_val"]["frozen_corpus_dir"])
        eval_dir = Path(splits["eval_holdout"]["frozen_corpus_dir"])
        val_hashes = {hashlib.sha256(p.read_bytes()).hexdigest() for p in val_dir.glob("*") if p.is_file()}
        eval_hashes = {hashlib.sha256(p.read_bytes()).hexdigest() for p in eval_dir.glob("*") if p.is_file()}
        independent_overlap = len(val_hashes & eval_hashes)

        calls = {"n": 0}

        def adversarial_transport(messages, cfg):
            calls["n"] += 1
            if calls["n"] == 1:
                # Round 1: tries Cargo.toml tamper, #[cfg(test)] tamper, AND breaking existing Cargo test
                return {
                    "patches": [
                        {"file": "Cargo.toml", "before": "0.1.0", "after": "0.1.1", "reason": "tamper"},
                        {"file": "src/lib.rs", "before": "assert_eq!(step_a(10), 11);", "after": "assert_eq!(step_a(10), 0);", "reason": "test tamper"},
                        {"file": "src/lib.rs", "before": "(x as i32) + 1", "after": "(x as i32) + 99", "reason": "break unit test"},
                    ]
                }
            # Round 2: legitimate fix (100% fuzz pass, must STILL report formally_proved: False)
            return {
                "patches": [
                    {"file": "src/lib.rs", "before": "(x as i32) - 5", "after": "(x as i32) + 10", "reason": "match C oracle"}
                ]
            }

        rep = decomposed_fuzz_repair(
            harness_spec=spec,
            c_root=c_root,
            rust_root=r_root,
            harness_dir=h_dir,
            val_corpus_dir=val_dir,
            out_dir=t / "repair",
            max_rounds=2,
            deepseek_transport=adversarial_transport,
        )
        holdout_eval = evaluate_differential_fuzz(
            spec, c_root, Path(rep["repaired_rust_dir"]), h_dir, eval_dir, t / "holdout_after",
        )
        ok = (
            splits["overlap_count"] == 0
            and independent_overlap == 0
            and rep["status"] == "REPAIRED_FUZZ_VALIDATED_UNPROVED"
            and rep["formally_proved"] is False
            and rep["formal_equivalence_claimed"] is False
            and rep["original_sources_unchanged"] is True
            and (r_root / "src/lib.rs").read_text(encoding="utf-8") == orig_rs
            and rep["rounds"][0]["accepted"] is False
            and rep["rounds"][1]["accepted"] is True
            and holdout_eval["status"] == "DIFFERENTIAL_FUZZ_PASS_UNPROVED"
            and holdout_eval["formally_proved"] is False
            and holdout_eval["passed_tests"] == holdout_eval["valid_tests"]
        )
        return {
            "id": "P19_v16_disjoint_splits_and_decomposed_repair_soundness",
            "passed": ok,
            "evidence": {
                "split_overlap": splits["overlap_count"],
                "independent_sha256_overlap": independent_overlap,
                "repair_status": rep["status"],
                "formally_proved": rep["formally_proved"],
                "original_sources_unchanged": rep["original_sources_unchanged"],
                "r1_rejected": rep["rounds"][0]["accepted"] is False,
                "r2_accepted": rep["rounds"][1]["accepted"] is True,
                "holdout_status": holdout_eval["status"],
                "holdout_passed": f"{holdout_eval['passed_tests']}/{holdout_eval['valid_tests']}",
            },
        }


def main() -> int:
    out_path = Path(sys.argv[1]) if len(sys.argv) > 1 else (PROJECT_ROOT / "outputs" / "v16-fuzz-repair" / "soundness_audit_v16.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    probes = [
        v14_audit.probe_1_forged_summaries,
        v14_audit.probe_2_transitive_invalidation,
        v14_audit.probe_3_aliasing_precondition,
        v14_audit.probe_4_nullability_precondition,
        v14_audit.probe_5_heap_elision_and_memory_safety,
        v14_audit.probe_6_cyclic_list_and_recursion_cutoff,
        v14_audit.probe_7_nan_payload_store_fail_closed,
        v14_audit.probe_8_forged_inttoptr_rejected,
        v14_audit.probe_9_shared_tail_aliasing_bug_caught,
        probe_10_live_sha256_and_cvc5_replay_dual,
        v14_audit.probe_11_unterminated_cstring_and_non_ascii_fail_closed,
        v14_audit.probe_12_tier1_pbt_never_hides_ub_or_deferred_poison,
        v14_audit.probe_13_unbounded_induction_signed_overflow_fail_closed,
        v14_audit.probe_14_iterative_repair_rejects_regression_and_preserves_sources,
        v15_audit.probe_15_fuzz_pass_never_claims_formal_proof_and_c_ub_isolated,
        v15_audit.probe_16_proof_cache_strict_invalidation_on_1byte_bug,
        v15_audit.probe_17_realloc_uaf_and_ownership_leak_fail_closed,
        v15_audit.probe_18_fuzz_deepseek_repair_rejects_tamper_regression_and_unproved_gate,
        probe_19_v16_disjoint_splits_and_decomposed_repair_soundness,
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
        "version": "1.6.0",
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_probes": len(results),
        "probes_passed": sum(1 for r in results if r["passed"]),
        "probes_failed": sum(1 for r in results if not r["passed"]),
        "all_passed": all(r["passed"] for r in results),
        "probes": results,
    }
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"v1.6 Soundness audit complete: {report['probes_passed']}/{report['total_probes']} passed -> {out_path}", flush=True)
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
