"""Rebuild missing feasibility queries from pinned worker inputs and both LLVM modules.
Never infer feasibility from an UNSAT counterexample query. No native code is loaded.
"""
from pathlib import Path
import json,hashlib,time
from .portfolio import replay_z3
from .borrowed_heap import replay,require
from .vendor.memory_ir import verify_memory

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def recover(folder, dest, timeout=60):
    folder,dest=Path(folder),Path(dest)
    dest.mkdir(parents=True,exist_ok=False)
    manifest=folder/'artifact-sha256.json'
    digest=sha(manifest)
    meta=json.loads(manifest.read_bytes())
    keys=['worker-input.json','c.ll','rust.ll','memory-safety.smt2','query.smt2','source-sha256.json']
    require(all(sha(folder/k)==meta[k] for k in keys),'artifact digest')
    require('domain.smt2' not in meta,'already explicit')
    spec=json.loads((folder/'worker-input.json').read_bytes())
    scalar='memory_allocations' not in spec
    regions=spec.get('memory_allocations',[])
    domain='all'
    if spec.get('input_ranges'):
        require(scalar,'unexpected memory ranges')
        domain={'ranges':spec['input_ranges'],'types':spec['function']['inputs']}
    # Recompile symbolic semantics without importing any callee axioms.
    proof=verify_memory(*[(folder/k).read_text() for k in ('c.ll','rust.ll')],spec['symbol'],
             regions,timeout*1000,dest/'query.smt2',spec['loop_bound'],domain=domain,
             subject=spec.get('subject'),advanced_memory=spec.get('advanced_memory',True),
             pointer_map=spec.get('pointer_map') or None,heap_graph=spec.get('heap_graph'),
             check_no_heap_leak=bool(spec.get('check_no_heap_leak')),byte_constraints=spec.get('byte_constraints') or None)
    require(proof['status']=='PROVED_SCOPED' and not proof.get('summary_reuses'),
            proof.get('reason','failed independent reconstruction'))
    queries={}
    for k,polarity in [('domain.smt2','sat'),('memory-safety.smt2','unsat'),('query.smt2','unsat')]:
        q=dest/k
        rec=replay_z3(q.read_bytes(),timeout_ms=timeout*1000)
        answer=replay(q,time.monotonic()+timeout)
        require(answer==polarity==rec['answer'],'replayed obligation '+k)
        queries[k]=dict(sha256=sha(q),z3=rec['answer'],cvc5=answer)
    require(sha(manifest)==digest and all(sha(folder/k)==meta[k] for k in keys),'artifact changed')
    return dict(artifact_sha256=digest,queries=queries,exact=all(queries[k]['sha256']==meta[k] for k in ('memory-safety.smt2','query.smt2')))


def reconstruct(folder):
    """Replay only the precondition builder. Keep immutable table axioms verbatim."""
    from .vendor.memory_ir import MemoryEngine
    import re,tempfile
    meta=json.loads((folder/'artifact-sha256.json').read_bytes())
    keys=['worker-input.json','worker-result.json','memory-safety.smt2','query.smt2']
    require(all(sha(folder/k)==meta[k] for k in keys),'domain dependency digest')
    spec,worker=(json.loads((folder/k).read_bytes()) for k in keys[:2])
    proof=worker['solver']
    require(worker['status']==proof['status']=='PROVED_SCOPED' and
            all(x.get('reuse_mode')=='checked_interprocedural_execution' for x in proof.get('summary_reuses',[])),
            'incomplete proof or callee assumptions')
    require(not spec.get('input_ranges') and not spec.get('heap_graph'),'unsupported contract grammar')
    inputs=spec['function']['inputs']
    types=[re.sub('^u','i',k) for k in inputs]
    regions=spec.get('memory_allocations',[])
    eng=MemoryEngine(regions,10000,spec['loop_bound'],pointer_map=spec.get('pointer_map') or None,
                     byte_constraints=spec.get('byte_constraints'))
    require(types==proof['input_types'] and regions==proof['allocations'] and eng.pointer_map==proof['pointer_map']
            and eng.byte_constraints==(proof.get('byte_constraints') or []),'inconsistent domain parameters')
    for i,t in enumerate(types):
        require(t in ('ptr','i8','i16','i32','i64'),'unsupported ABI')
        eng.input(t,i)
    require(eng.flat_types==proof['flat_types'] and len(eng.initial)==len(regions),'allocation mismatch')
    with tempfile.TemporaryDirectory() as tmp:
        dest=Path(tmp)/'domain.smt2'
        eng.dump_query(eng.precondition('all'),dest)
        body=dest.read_text().splitlines()
    def prefix(name):
        lines=(folder/name).read_text().splitlines()
        require(lines[-1]=='(check-sat)' and lines[-2].startswith('(assert '),'invalid archived SMT')
        return lines[:-2]
    before=prefix('query.smt2')
    require(before==prefix('memory-safety.smt2') and before[:len(body)-2]==body[:-2],'input declarations changed')
    for cmd in before[len(body)-2:]:
        require(re.fullmatch(r'\(declare-fun const_tbl_\w+ \(\) \(Array \(_ BitVec 64\) \(_ BitVec 8\)\)\)',cmd)
             or re.fullmatch(r'\(assert \(= #b[01]{8} \(select const_tbl_\w+ #b[01]{64}\)\)\)',cmd),
             'unknown table constraint')
    return ('\n'.join(before+body[-2:])+'\n').encode()
