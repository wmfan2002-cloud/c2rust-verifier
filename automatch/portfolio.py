"""Independent, hash-bound replay. A disagreement or a timeout is never a proof."""
from hashlib import sha256
from pathlib import Path
import re
import time


def replay_z3(document, timeout_ms=10000, *, bitblast=False):
    import z3
    if not isinstance(document,bytes) or not 1<=timeout_ms<=300000:
        raise ValueError('bad replay arguments')
    src=document.decode('utf-8')
    program=re.sub(r';[^\n]*','',src).replace('(set-option :produce-models true)','')
    if (len(re.findall(r'\(check-sat\)',program))!=1 or
            re.search(r'\((?:push|pop|reset|include|check-sat-assuming|set-option|exit)\b', program)
            or not re.search(r'\(check-sat\)\s*$',program)):
        raise ValueError('replay requires one terminal check-sat')
    expr=program.replace('(set-logic ALL)','')
    if bitblast and re.search(r'\b(Int|Real|Array|forall|exists)\b',expr):
        raise ValueError('bit-vector fallback on a non-BV problem')
    ctx=z3.Context()
    engine=z3.SolverFor('QF_BV',ctx=ctx) if bitblast else z3.Solver(ctx=ctx)
    engine.set(timeout=timeout_ms)
    tick=time.monotonic()
    engine.from_string(expr)
    answer=str(engine.check())
    details=dict(solver='z3',strategy='QF_BV' if bitblast else 'auto',version=z3.get_version_string(),answer=answer,
                 sha256=sha256(document).hexdigest(),seconds=round(time.monotonic()-tick,5))
    if answer=='unknown':
        details['reason']=engine.reason_unknown()
    return details


def replay_ledger(root,ledger,timeout_ms=10000):
    """One solve per distinct formula in this run. Rehash every artifact on disk."""
    cache={}
    for entry in ledger['functions']:
        for proof in entry['proofs']:
            for rel,expected,want in proof['queries']:
                path=(Path(root)/rel).resolve()
                if not path.is_relative_to(Path(root).resolve()):raise ValueError('query path')
                raw=path.read_bytes()
                if sha256(raw).hexdigest()!=want:raise ValueError('changed SMT input '+rel)
                if expected!=('sat' if path.name.startswith('domain') else 'unsat'):
                    raise ValueError('unexpected obligation polarity '+rel)
                shared=want in cache
                if not shared:
                    try:
                        cache[want]=replay_z3(raw,timeout_ms)
                    except (ValueError,RuntimeError) as err:
                        cache[want]=dict(sha256=want,answer='unknown',reason=str(err))
                yield dict(**cache[want],expected=expected,matched=cache[want]['answer']==expected,
                           file=rel,reused_in_run=shared,result=proof['result'],repo=entry['repo'],id=entry['id'])

