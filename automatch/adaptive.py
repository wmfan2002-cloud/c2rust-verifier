"""Deterministic triage. Routing hints are never proof obligations or assumptions."""
import re

_OPPOSITES = (('encode','decode'),('compress','decompress'),('encrypt','decrypt'),
              ('serialize','deserialize'),('push','pop'),('next','prev'),
              ('min','max'),('insert','remove'),('alloc','free'),('free','bump'))

def role_conflict(left, right):
    def terms(s):
        return set(re.findall('[a-z]+',re.sub('([a-z])([A-Z])',r'\1_\2',s).lower()))
    a,b=terms(left),terms(right)
    for x,y in _OPPOSITES:
        if x in a-b and y in b-a:return [x,y]
        if y in a-b and x in b-a:return [y,x]
    return None


def route(c, row):
    """Report observed blockers separately from structural follow-up hypotheses."""
    body=c.get('body') or ''
    calls=set(c.get('callees') or ())
    types=' '.join(p.get('type','') for p in c.get('params',[]))
    if calls & {'fopen','fread','fwrite','fclose','fprintf','fgetc','fseek'} or re.search(r'\bFILE\b',types):
        strategy='external_io_trace'
    elif calls & {'calloc','malloc','free','realloc','strdup'}:
        strategy='allocation_and_ownership'
    elif c.get('name') in calls or re.search(r'->\w+\s*->|\*\s*\*',types+' '+body):
        strategy='recursive_heap'
    elif re.search(r'\(\s*\*\s*\w+\s*\)\s*\(|->\w+\s*\(',body+' '+types):
        strategy='callback_trace'
    elif re.search(r'\b(?:char|uint8_t)\s*(?:const\s*)?\*',types):
        strategy='byte_sequence'
    elif '*' in types or '->' in body:
        strategy='record_frame'
    elif re.search(r'\b(for|while|do)\b',body):
        strategy='loop_induction'
    else:
        strategy='scalar_or_summary'
    from collections import Counter
    failures=Counter()
    patterns=[
        ('loop_bound_cutoff|exceeded loop bound','loop_bound'),
        ('timeout|timed out|solver.*unknown|resource limit','solver_or_resource_limit'),
        ('path budget|explicit verification budget','resource_budget'),
        ('compilation|build failed|linker|cargo failed|compile failed|undefined symbols','build'),
        ('unverified callee|unresolved callee','callee_summary'),
        ('access outside declared allocations|bounded heap allocation','heap_or_global_model'),
        ('overflow|undefined behavior|domain unestablished|unsafe access|memory safety violation','safety_unestablished'),
        ('unsupported instruction|unsupported memory metadata','unsupported_ir')]
    def classify(text):
        for pattern,kind in patterns:
            if re.search(pattern,text.lower()):return kind
        return 'inconclusive_attempt'
    different=False
    for attempt in row.get('attempts',[]):
        v=attempt.get('verification',attempt)
        different |= 'different' in str(v.get('status','')).lower()
        nested=v.get('topology_results') or v.get('topologies') or []
        msg=next((t['reason'] for t in nested if t.get('reason')),None) or v.get('reason')
        if msg:failures[classify(str(msg))]+=1
    reason=str(row.get('reason') or '')
    if str(row.get('status','')).startswith('PROVED'):cause='scoped_proof'
    elif row.get('undefined_behavior'):cause='undefined_source_behavior'
    elif row.get('witness') or different or 'different' in str(row.get('status','')).lower():cause='candidate_difference'
    elif failures:cause=failures.most_common(1)[0][0]
    elif row.get('attempts') or (reason and not reason.startswith('No supported verified candidate')):cause=classify(reason)
    elif not row.get('candidates'):cause='no_retrieved_candidate'
    elif row.get('proposals'):cause='unverified_hypothesis'
    else:cause='no_admitted_contract'
    return dict(observed=cause,attempt_causes=dict(failures),suggested_strategy=strategy,heuristic_strategy=True,
                conflicting_roles=sum(bool(x.get('role_conflict')) for x in row.get('candidates',[])))

def schedule_wave(wave,graph,available,priorities,demand=None):
    """Order ready jobs by remaining fan-out and discharged prerequisites.
    Visibility of a summary affects priority only. It never proves a call.
    """
    from .correspondence import identity
    known=set(available)
    ranks={}
    for index,fn in wave:
        key=identity(fn)
        users=set(graph.callers_of.get(key,()))-{key}
        reached=set(graph.edges.get(key,())) & known
        unlock=sum(1 for k in users if not (set(graph.edges.get(k,()))-known-{key}))
        ranks[index]=(-priorities.get(key,0),-unlock,-(demand or {}).get(key,0),-len(users),-len(reached),index)
    return sorted(wave,key=lambda it:ranks[it[0]])

def transitive_users(graph, outstanding=None):
    """Count distinct open callers, collapsing cycles before propagation.

    Tarjan emits a dependency before any distinct caller component. Limit
    memory to a few MiB per pass by processing caller bits in batches.
    These counts are solely for work ordering.
    """
    units=graph.sccs
    owner={x:i for i,comp in enumerate(units) for x in comp}
    todo=set(owner) if outstanding is None else set(outstanding)&owner.keys()
    selected=sorted(todo)
    deps=[set() for _ in units]
    for x,i in owner.items():
        deps[i].update(owner[v] for v in graph.edges[x] if owner[v]!=i)
    counts=[0]*len(units)
    size=max(64,min(4096,32000000//max(1,len(units))))
    for j in range(0,len(selected),size):
        masks=[0]*len(units)
        for k,x in enumerate(selected[j:j+size]):masks[owner[x]]|=1<<k
        for i in reversed(range(len(units))):
            counts[i]+=masks[i].bit_count()
            for dep in deps[i]:
                if dep>=i:raise ValueError('inconsistent component order')
                masks[dep]|=masks[i]
    return {x:counts[i]-int(x in todo) for x,i in owner.items()}

def namespace_ties(c, pool, cg, rg):
    """Rank homonymous helpers by their resolved callers in this module.
    No extra proof credit and no changes to retrieval scores.
    """
    from .correspondence import identity
    groups={}
    for r in pool:groups.setdefault(r['name'],[]).append(r)
    near={cg.nodes[u]['name'] for u in cg.callers_of.get(identity(c),())}
    def strength(s,t):
        return len(t) if ('_'+t+'_') in ('_'+s+'_') else 0
    evidence={}
    for options in groups.values():
        if len(options)<2:continue
        for r in options:
            users=(rg.nodes[u] for u in rg.callers_of.get(identity(r),()))
            evidence[identity(r)]=max((strength(k,u['name']) for u in users
                                      if u['file']==r['file'] for k in near),default=0)
    return evidence

