"""Product transition validation for scans and paired tree descent.

Reconstruct the two sides from the actual per-path LLVM interpreter traces,
not solver answers or model-supplied transition relations. This is a second
check in addition to the per-side layout, memory and return obligations.
A CHC proof never upgrades the underlying observation contract.
"""
import json
import re
import time
from pathlib import Path
from hashlib import sha256
from .borrowed_heap import require, replay
from .advisory import validate_shape


def _system(trace,form):
    import z3 as z
    A,O=z.And,z.Or
    x,y,u,v,n,h=z.Ints('cx rx cx1 rx1 n height')
    # Fresh record data at each visit over-approximates any immutable array.
    vals={k:z.Int(k) for k in ('n','m','cap','i','q','v','length','previous','qlen')}
    vals['same']=z.Bool('same')
    def term(s,idx,integer=False):
        s=re.sub(r'(?<![\w(])-(\d+)\b',r'(- \1)',s)
        tmp=z.Int('parsed_term')
        source='(= parsed_term '+s+')' if integer else s
        a,=z.parse_smt2_string('(assert '+source+')',decls=dict(vals,parsed_term=tmp))
        return z.substitute(a.arg(1) if integer else a,(vals['i'],idx))
    states=trace['traces']
    bad=[[],[]];move=[[],[]];exits=[[],[]]
    if form=='ordered_descent':
        kind='descent'
        cap,m=vals['cap'],vals['m']
        cell=A(n>=1,n<=65535,m>=1,m<=65535,cap>=0,cap<2**63)
        for stage,tag in enumerate(('root','step')):
            for phase in (['empty'] if not stage else []) + [tag+'_leaf',tag+'_internal']:
                left,right=states[phase]
                expected='absent' if phase=='empty' else 'continue' if phase.endswith('internal') else 'return'
                ht=h if not stage else x
                # A nonempty leaf has height 0. For a selected paired
                # child allow ANY smaller nonnegative height on each step.
                g=A(cell,ht>0 if expected=='continue' else ht==0)
                for side in (left,right):
                    bad[stage].extend(A(g,term(s,x)) for s in side['unsafe'])
                    bad[stage].append(A(g,z.Not(O(*[term(s,x) for s,*_ in side['results']]))))
                for p,e,a,b in left['results']:
                    for q,f,c,d in right['results']:
                        valid=A(g,term(p,x),term(q,y))
                        bad[stage].append(A(valid,O(e!=expected,f!=expected,term(a,x,True)!=term(c,y,True),
                                                      term(b,x,True)!=term(d,y,True))))
                        if e==f=='continue':
                            move[stage].append(A(valid,u==v,u>=0,u<ht))
                        else:exits[stage].append(valid)
        side_conditions=A(x==y,x>=0)
        templates=dict(paired=x==y,nonnegative=A(x>=0,y>=0),same_root=x==h,
                       leaf_only=A(x==0,y==0),nonempty_only=A(x>0,y>0))
        rank,rank1=x,u
        # The subtrees have their own unrelated counts and capacities.
        # Neither root arity nor incoming record fields are threaded.
        params=[x,y,h];succ=[u,v,h]
    else:
        require(form in ('first_equal','last_prefix'),'no product grammar for scan')
        kind='scan'
        c=trace['c'];r=trace['rust']
        dom=A(n>=0,n<=c['extent'],vals['q']>=0,vals['q']<2**32,vals['v']>=0,vals['v']<2**32,
              vals['qlen']>=0,vals['qlen']<2**63-1,
              *[A(vals[a]>=0,vals[a]<c['bound']) for a in ('length','previous')])
        def output(ev,off,d,side):
            if ev=='none':return ('none',z.IntVal(0),z.BoolVal(True))
            if ev=='next':return ('next',off,z.BoolVal(True))
            if ev=='text':return ('borrow',off,A(off>=0,off<n))
            require(ev in ('text_offset','item'),'unsupported exit in product')
            offset=off-((d['array'] if side=='c' else 0)+(d['payload'] if ev=='text_offset' else 0))
            return ('borrow',offset/d['stride'],A(offset%d['stride']==0,offset>=0,offset<n*d['stride']))
        for stage,tag in enumerate(('entry','step')):
            paths=[]
            for side,d,idx in [('c',c,x),('rust',r,y)]:
                idx=idx if stage else z.IntVal(0)
                evs=states[side+'-'+tag]
                bad[stage].extend(A(dom,term(s,idx)) for s in evs['bad'])
                steps=[(term(s,idx),*output(ev,term(off,idx,True),d,side)) for s,ev,off in evs['paths']]
                bad[stage].append(A(dom,z.Not(O(*[t[0] for t in steps]))))
                paths.append(steps)
            for p,e,a,sa in paths[0]:
                for q,f,b,sb in paths[1]:
                    g=A(dom,p,q)
                    bad[stage].append(A(g,O(e!=f,a!=b,z.Not(sa),z.Not(sb))))
                    if e==f=='next':move[stage].append(A(g,u==a,v==b))
                    else:exits[stage].append(g)
        side_conditions=A(x==y,x>0,x<n)
        templates=dict(paired=x==y,positive=A(x>0,y>0),before_end=A(x<n,y<n),
                       at_first=A(x==1,y==1),in_bounds=A(x>=0,x<n,y>=0,y<n),
                       always_empty=n==0,after_first=A(x>1,y>1))
        rank,rank1=n-x,n-u
        params=[x,y,n];succ=[u,v,n]
    start,step=[z.simplify(O(*moves)) for moves in move]
    failure=O(z.Not(side_conditions),O(*bad[1]),A(step,O(rank<=0,rank1<0,rank1>=rank)))
    return dict(kind=kind,params=params,succ=succ,start=start,step=step,base_bad=z.simplify(O(*bad[0])),
                failure=z.simplify(failure),exit=O(*exits[1]),templates=templates,rank=rank,rank1=rank1)

# Z3Py uses a shared context for the product vocabulary. Keep the entire
# lifetime of its ASTs within one critical section in threaded DAG waves.
from threading import Lock
_product_lock=Lock()

def validate_product(trace,form,out,deadline,proposal=None):
    require(_product_lock.acquire(timeout=max(0,deadline-time.monotonic())),'product queue timeout')
    try:
        return _validate_product(trace,form,out,deadline,proposal)
    finally:
        _product_lock.release()


def _validate_product(trace,form,out,deadline,proposal=None):
    """Houdini, countermodel refinement, CHC reachability and independent VCs."""
    import z3 as z
    out=Path(out)
    out.mkdir(exist_ok=False)
    m=_system(trace,form)
    kind=m['kind'];pool=m['templates']
    p=validate_shape(proposal)[kind] if proposal else {}
    names=list(dict.fromkeys(list(p.get('invariants',[]))+list(pool)))
    solver=z.Solver()
    def limit():
        rem=int(1000*(deadline-time.monotonic()))
        require(rem>0,'product proof timeout')
        return min(rem,15000)
    def counterexample(phi):
        solver.reset()
        solver.set(timeout=limit())
        solver.add(phi)
        answer=solver.check()
        require(answer!=z.unknown,'inconclusive invariant check')
        return solver.model() if answer==z.sat else None
    def inv(ids):return z.And(*[pool[x] for x in ids])
    def prime(a):return z.substitute(a,*list(zip(m['params'],m['succ'])))
    def mandatory(phi,name):
        require(counterexample(phi) is None,'unproved '+name)
    require(counterexample(m['start']) is not None,'vacuous product entry')
    mandatory(m['base_bad'],'entry safety or exit correspondence')
    # Houdini deletes every predicate falsified by an entry or step model.
    # Perform deletion to a fixed point before using any candidate.
    removed={}
    live=names[:]
    while live:
        changed=False
        for reason,premise in [('entry',m['start']),('step',z.And(inv(live),m['step']))]:
            model=counterexample(z.And(premise,z.Not(prime(inv(live)))))
            if model is not None:
                falsified=[s for s in live if z.is_false(model.eval(prime(pool[s]),model_completion=True))]
                require(falsified,'Houdini made no progress')
                for s in falsified:live.remove(s);removed[s]=reason
                changed=True
                break
        if not changed:break
    # CEGAR begins at true. A failing abstract state must be separated
    # by an inductive predicate, never by assuming away a concrete input.
    refinements=[];chosen=[]
    while True:
        bad=counterexample(z.And(inv(chosen),m['failure']))
        reason='safety'
        if bad is None:
            bad=counterexample(z.And(inv(chosen),m['step'],z.Not(prime(inv(chosen)))))
            reason='consecution'
        if bad is None:break
        refiner=next((k for k in live if k not in chosen and
                      z.is_false(bad.eval(pool[k],model_completion=True))),None)
        require(refiner is not None,'concrete difference or insufficient abstraction')
        chosen.append(refiner)
        refinements.append(dict(reason=reason,added=refiner,
            state=[str(bad.eval(s,model_completion=True)) for s in m['params']]))
    invariant=inv(chosen)
    reach=z.Function('Reach',*[s.sort() for s in m['params']],z.BoolSort())
    err=z.Bool('Error')
    fp=z.Fixedpoint()
    fp.set(engine='spacer',timeout=limit())
    fp.register_relation(reach,err.decl())
    clauses=[(reach(*m['succ']),m['start']),
             (reach(*m['succ']),z.And(reach(*m['params']),m['step'])),
             (err,m['base_bad']),(err,z.And(reach(*m['params']),m['failure']))]
    from z3.z3util import get_vars
    variables={a.decl().name():a for a in get_vars(z.And(*[z.Implies(body,head) for head,body in clauses])) if not a.eq(err)}
    fp.declare_var(*variables.values())
    for head,body in clauses:fp.rule(head,body)
    (out/'product.smt2').write_text(fp.sexpr()+'\n(query Error)\n')
    verdict=fp.query(err)
    require(verdict==z.unsat,'Horn product could not exclude error')
    (out/'spacer-answer.txt').write_text(str(fp.get_answer()))
    checks={'domain-init':m['start'],'domain-step':z.And(invariant,m['step']),
            'domain-exit':z.And(invariant,m['exit']),'entry':m['base_bad'],
            'init':z.And(m['start'],z.Not(prime(invariant))),
            'consecution':z.And(invariant,m['step'],z.Not(prime(invariant))),
            'safety-and-correspondence':z.And(invariant,m['failure']),
            'candidate-init':z.And(m['start'],z.Not(prime(inv(live)))),
            'candidate-step':z.And(inv(live),m['step'],z.Not(prime(inv(live))))}
    accepted=[];rejected=[]
    for group,correct in [('contract','full_frame'),('mapping','same_slot' if kind=='scan' else 'same_path')]:
        for suggestion in p.get(group,[]):
            (accepted if suggestion==correct else rejected).append(suggestion)
    for name in p.get('invariants',[]):
        (accepted if name in live else rejected).append(name)
    for lemma in p.get('lemmas',[]):
        claim=m['rank1']==m['rank'] if lemma=='unchanged_rank' else m['rank1']<m['rank']
        bad=z.And(invariant,m['step'],z.Not(claim))
        if counterexample(bad) is not None:rejected.append(lemma)
        else:
            accepted.append(lemma)
            checks['lemma-'+lemma]=bad
    stamps={}
    for name,formula in checks.items():
        is_domain=name.startswith('domain-')
        require((counterexample(formula) is not None)==is_domain,'invalid product VC '+name)
        solver2=z.Solver();solver2.add(formula)
        path=out/(name+'.smt2')
        path.write_text('(set-logic QF_LIA)\n'+solver2.to_smt2())
        outcome=replay(path,deadline)
        require(outcome==('sat' if is_domain else 'unsat'),'independent checker rejected '+name)
        stamps[name]=dict(answer=outcome,sha256=sha256(path.read_bytes()).hexdigest())
    record=dict(kind=kind,retained=live,eliminated=removed,refinements=refinements,
                invariant=chosen,spacer='unsat',advisory_supported=accepted,advisory_rejected=rejected,
                z3=z.get_version_string(),independent_cvc5=stamps,
                trace_sha256=sha256(json.dumps(trace,sort_keys=True).encode()).hexdigest(),
                horn_sha256=sha256((out/'product.smt2').read_bytes()).hexdigest(),
                scope='Additional inductive certificate conditional on the compiler layout, frame and transition checks. No independent coverage credit.')
    (out/'certificate.json').write_text(json.dumps(record,indent=2))
    return record

