"""Relational proof summaries with transitive invalidation.

The trust boundary is the caller's pinned ledger and independent solver run.
A graph is an index, never itself a proof. A lookup revalidates the live
artifacts, recorded contract, tool/model context and both source trees. It
provides an exact scoped theorem only. It cannot certify a weaker precondition,
substitute callee effects, promote a bounded theorem or infer correspondence.
External build inputs remain trusted as in the original compilation.

Name-based call edges are conservative *invalidation* edges only. Multiple
candidates and cycles can overinvalidate, but never discharge a proof goal.
Actual proof reuse as an axiom needs separately checked transfer conditions.
"""
from __future__ import annotations

from collections import Counter, defaultdict, deque
import hashlib
import json
from pathlib import Path
from typing import Mapping

from .proof_cache import _leaf_consistent, compute_checker_digest, compute_tree_fingerprint
from .verify import _tree_hashes


def _digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(',', ':'),
                                    allow_nan=False).encode()).hexdigest()


def _require(test, message):
    if not test:
        raise ValueError(message)


def _path(root, name):
    rel = Path(name)
    if rel.is_absolute() or '..' in rel.parts or str(rel) != name or not rel.parts:
        raise ValueError('noncanonical dependency path')
    path = root / rel
    if path.resolve(strict=True) != path:
        raise ValueError('symlink in dependency path')
    return path


def replay_answers(records):
    """Fold a trusted fresh replay by exact query hash. Fail closed on conflict."""
    answers = {}
    for rec in records:
        key = rec['sha256']
        result = rec['answer']
        if (rec.get('matched') is not True or result not in ('sat','unsat')
                or result != rec['expected'] or answers.get(key, result) != result):
            answers[key] = 'unknown'
        else:
            answers[key] = result
    return answers


def _tree(root, src):
    paths = {l: _path(root, src[l]) for l in ('c','rust')}
    for p in paths.values():
        _require(p.is_dir(), 'missing source tree')
        # The original manifest excludes generated outputs and non-source
        # configuration. Bind all additional project inputs on graph creation.
        for f in p.rglob('*'):
            rel = f.relative_to(p)
            if set(rel.parts).isdisjoint({'target', '.git', '__pycache__'}):
                _require(not f.is_symlink(), 'untracked symbolic source link')
    manifests = {l: _tree_hashes(p) for l,p in paths.items()}
    fp = {l: compute_tree_fingerprint(p, ()) for l,p in paths.items()}
    return manifests, _digest([src, manifests, fp])


def _certificate(root, repo, row, t, answers, trees):
    """Validate the entire set of case obligations, never just one positive leaf."""
    result = _path(root, t['result'])
    raw = result.read_bytes()
    _require(hashlib.sha256(raw).hexdigest()==t['result_sha256'], 'result digest')
    v = json.loads(raw)
    _require(v['status']=='PROVED_SCOPED' and v['query_replay']['matches'] is True
             and v.get('source_inputs_unchanged', True) is True, 'record status')
    _require(v['backend']==t['backend'] and t['contract'] and
             _digest(v['observation_contract'])==_digest(t['contract']), 'contract or backend')
    _require(isinstance(t['contract'],dict) and
             t['contract'].get('repository_equivalence','UNKNOWN')=='UNKNOWN',
             'unscoped contract')
    c, r = (v['candidate'][lang] for lang in ('c','rust'))
    _require(c['id']==row['id'] and c['name']==row['c'] and
             r['qualified_name']==t['rust'], 'candidate identity')
    manifest, tree_hash = trees
    for lang,fn in [('c',c),('rust',r)]:
        _require(fn['source_sha256'] and
                 manifest[lang].get(fn['file'])==fn['source_sha256'], 'source binding')

    leaves = defaultdict(dict)
    for name,expected,sha in t['queries']:
        q = _path(root, name)
        _require(q.is_relative_to(result.parent) and q.name.endswith('.smt2')
                 and q.name not in leaves[q.parent], 'invalid or duplicate query')
        _require(expected==('sat' if q.name.startswith('domain') else 'unsat'),
                 'unexpected answer specification')
        leaves[q.parent][q.name] = (expected,sha)
    _require(leaves, 'no obligations')
    cases = [('topologies','directory'), ('extent_results','artifacts'),
             ('topology_results','artifacts')]
    explicit = [(v[k],f) for k,f in cases if k in v]
    if explicit:
        for entries, field in explicit:
            _require(len(entries)==len(leaves) and
                     all(z['status']=='PROVED_SCOPED' for z in entries) and
                     {_path(result.parent,z[field]) for z in entries}==set(leaves),
                     'missing or inconsistent proof cases')
    else:
        _require(set(leaves)=={result.parent}, 'unexpected proof case layout')

    receipts, resources, blockers = {}, {}, set()
    recovery=dict(t.get('recovered_domains',{}))
    recovered_count=0
    for i,(folder,queries) in enumerate(leaves.items()):
        artifact = _path(folder, 'artifact-sha256.json')
        meta = artifact.read_bytes()
        files = json.loads(meta)
        resources[str(artifact.relative_to(root))] = hashlib.sha256(meta).hexdigest()
        required = {'adapter.c','adapter.rs','c.ll','rust.ll','source-sha256.json',
                    'memory-safety.smt2','query.smt2'}
        _require(required<=files.keys() and set(queries)==
                 {k for k in files if k.endswith('.smt2')}, 'incomplete query manifest')
        if not any(k.startswith('domain') for k in queries):
            label=str(folder.relative_to(root))
            side=recovery.pop(label,None)
            if side is None:
                blockers.add('no explicit domain certificate')
            else:
                from .domain_recovery import reconstruct
                target=_path(root,side['query'])
                raw=target.read_bytes()
                digest=hashlib.sha256(raw).hexdigest()
                _require(target.name=='domain.smt2' and side['sha256']==digest and
                         side['artifact']==resources[str(artifact.relative_to(root))] and
                         raw==reconstruct(folder),'recovered domain mismatch')
                _require(answers.get(digest)=='sat','recovered domain lacks independent SAT')
                resources[side['query']]=digest
                receipts[side['query']]=(digest,'sat','sat')
                recovered_count+=1
        # Older scalar workers did not serialize a domain answer. The
        # independent SAT receipt is accepted only for this identical query.
        if 'domain.smt2' in queries and answers.get(queries['domain.smt2'][1])!='sat':
            blockers.add('incomplete or conflicting replay')
        else:
            _require(_leaf_consistent(folder,files,domain_replay='domain.smt2' in queries),
                     'inconsistent worker result')
        if i==0:
            _require(t['source_manifest_sha256']==files['source-sha256.json'],
                     'source manifest digest')
        for name in sorted(files):
            # Cargo build intermediates, logs and native libraries are not
            # used as proof inputs. The full manifest is still committed above.
            if (name not in required and name not in queries and name!='unit.i' and
                    not name.endswith(('.json','.toml','.lock','.rs','.c','.h'))):
                continue
            path = _path(folder, name)
            raw = path.read_bytes()
            sha = hashlib.sha256(raw).hexdigest()
            _require(sha==files[name], 'artifact digest '+name)
            if name=='source-sha256.json':
                _require(json.loads(raw)==manifest, 'source manifest mismatch')
            if name in queries:
                expected, target = queries[name]
                _require(sha==target,'query digest')
                answer = answers.get(sha)
                if answer != expected:
                    blockers.add('incomplete or conflicting replay')
                receipts[str(path.relative_to(root))] = (sha,expected,answer)
    if v['backend']=='relational-source-induction-smt':
        _require(len(leaves)==1 and 'unit.i' in files and t['contract'].get('dependencies'),'missing transitive source dependencies')
        if t['contract'].get('form')=='packed_output':
            for key in ('auxiliary.json','linked-library.so'):
                path=result.parent/key
                _require(key in files and hashlib.sha256(path.read_bytes()).hexdigest()==files[key],'missing linked unit')
                resources[str(path.relative_to(root))]=files[key]
        for label,definition in t['contract']['dependencies'].items():
            lang=label.split(' ',1)[0]
            _require(manifest[lang].get(definition['file'])==definition['source'],'stale transitive definition')
    # No trust transfer from proof assumptions whose producers have not
    # themselves been mechanically certified under the caller's premises.
    comp = v.get('compositional') or {}
    if comp.get('used_summaries') or comp.get('ir_summary_reuses') or comp.get('ir_reuse_count'):
        blockers.add('separate callee transfer proof required')
    _require(not recovery,'unmatched domain supplement')
    candidate = v['candidate']
    inputs = t['contract'].get('inputs')
    if 'no explicit domain certificate' not in blockers:
        domain = 'reconstructed SMT domain' if recovered_count else 'explicit SMT domain'
    elif t['backend']=='original-source-scalar-llvm-smt' and inputs=='all_c_defined':
        domain = 'implicit scalar domain, all C-defined inputs'
    elif isinstance(inputs,str) and inputs.startswith('all bit patterns'):
        domain = 'implicit field domain, canonical Booleans'
    elif isinstance(inputs,str) and inputs.startswith('all byte patterns satisfying'):
        domain = 'implicit constrained byte domain'
    else:
        domain = 'other implicit domain'
    record = dict(domain=domain, repo=repo,c_id=row['id'],c=c['name'],rust=t['rust'],
                  result_sha256=t['result_sha256'],backend=t['backend'],
                  candidate_sha256=_digest(candidate),contract_sha256=_digest(t['contract']),
                  source_sha256=tree_hash,artifacts_sha256=_digest(resources),
                  certificate_sha256=_digest(receipts),query_count=len(receipts),
                  blockers=sorted(blockers))
    return record, candidate


def _closure(initial, edges):
    """Reachability with SCCs handled by a visited set, without circular assumptions."""
    seen = set(initial)
    todo = deque(seen)
    while todo:
        for target in edges.get(todo.popleft(), ()):
            if target not in seen:
                seen.add(target)
                todo.append(target)
    return seen


def invalidated(graph, changed):
    """Return all direct and transitive consumers of the changed result paths."""
    reverse = defaultdict(set)
    for path,node in graph['nodes'].items():
        for dep in node['dependencies']:
            reverse[dep].add(path)
    return sorted(_closure(changed, reverse))


def build_graph(root, ledger, answers: Mapping | None = None, *, context=None):
    """Build a pure-JSON graph over an immutable snapshot. Missing replay never hits.

    answers maps query content SHA256 to the independently observed 'sat' or
    'unsat'. context should bind solver versions and additional external models.
    """
    root = Path(root).resolve(strict=True)
    checker = compute_checker_digest(force_refresh=True)
    world = _digest([checker,context,ledger.get('focus',{}).get('verifier_sha256')])
    nodes, trees, candidates = {}, {}, {}
    named = defaultdict(set)
    for row in ledger['functions']:
        repo = row['repo']
        for t in row['proofs']:
            name = t['result']
            _require(name not in nodes, 'duplicate proof path')
            try:
                if repo not in trees:
                    trees[repo] = _tree(root, ledger['source_roots'][repo])
                n, candidate = _certificate(root,repo,row,t,answers or {},trees[repo])
                candidates[name] = candidate
                for l in ('c','rust'):
                    named[repo,l,candidate[l]['name']].add(name)
            except (OSError,ValueError,TypeError,KeyError,IndexError,RuntimeError,AttributeError) as err:
                n = dict(repo=repo, c_id=row['id'], c=row['c'], rust=t.get('rust'),
                         blockers=['invalid certificate: '+str(err)],query_count=0)
                # Retain links to failed dependencies to prevent stale callers.
                named[repo,'c',row['c']].add(name)
                named[repo,'rust',str(t.get('rust')).split('::')[-1]].add(name)
            nodes[name] = n
    edges = defaultdict(set)
    for name,candidate in candidates.items():
        repo = nodes[name]['repo']
        for lang in ('c','rust'):
            for callee in candidate[lang].get('callees',()):
                edges[name].update(named[repo,lang,callee.split('::')[-1]])
        edges[name].discard(name)
    for name,n in nodes.items():
        n['dependencies']=sorted(edges[name])
        n['local_sha256']=_digest([world,n])
    for name,n in nodes.items():
        deps=sorted(_closure([name],edges))
        n['summary_sha256']=_digest([(p,nodes[p]['local_sha256']) for p in deps])
        n['reusable']=not any(nodes[p]['blockers'] for p in deps)
    _require(checker==compute_checker_digest(force_refresh=True),'checker changed during validation')
    return dict(schema_version=1, checker_sha256=checker, context_sha256=world,
                ledger_sha256=_digest(ledger), nodes=nodes,
                counts=dict(records=len(nodes), reusable=sum(n['reusable'] for n in nodes.values()),
                            domains=dict(Counter(n.get('domain','invalid') for n in nodes.values())),
                            edges=sum(len(v) for v in edges.values()),
                            errors=sum(any(b.startswith('invalid certificate:') for b in n['blockers'])
                                       for n in nodes.values())))


def verify_graph(root, ledger, graph, answers, *, context=None):
    """Revalidate a cached graph against trusted input snapshots and current files."""
    current=build_graph(root,ledger,answers,context=context)
    _require(not current['counts']['errors'], 'invalid proof certificates')
    _require(_digest(graph)==_digest(current),'stale or modified dependency graph')
    return current


def lookup(root,ledger,graph,answers,*,result,contract,candidate,context=None):
    """Return only an identical scoped result. Never upgrade its proof status.

    All arguments except graph are trusted caller inputs. Each validation is
    over a fixed snapshot. Do not retain the result across a source edit.
    """
    current=verify_graph(root,ledger,graph,answers,context=context)
    n=current['nodes'].get(result)
    if (not n or not n['reusable'] or n['contract_sha256']!=_digest(contract)
            or n['candidate_sha256']!=_digest(candidate)):
        return None
    return dict(status='PROVED_SCOPED',summary_sha256=n['summary_sha256'],
                result=result,result_sha256=n['result_sha256'],contract=contract,
                scope='exact archived proposition',repository_equivalence='UNKNOWN')

