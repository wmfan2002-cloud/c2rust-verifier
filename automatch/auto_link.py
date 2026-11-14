"""Resolve failed C links against uniquely compiled definitions in the snapshot.

No symbol stubs or guessed implementations. Cached provider inventories are
bound to all source bytes, flags and compiler version; a recovery is separately
compiled and solved. Missing/ambiguous providers remain UNKNOWN.
"""
from pathlib import Path
import hashlib
import json
import re
import time
import os
import fcntl
from contextlib import contextmanager


@contextmanager
def cache_lock(path,deadline):
    path.mkdir(parents=True,exist_ok=True)
    with (path/'index.lock').open('a') as stream:
        while True:
            try:fcntl.flock(stream,fcntl.LOCK_EX|fcntl.LOCK_NB);break
            except BlockingIOError:
                if time.monotonic()>=deadline:raise ValueError('C provider cache lock timeout')
                time.sleep(.05)
        try:yield
        finally:fcntl.flock(stream,fcntl.LOCK_UN)


def unresolved(text):
    symbols=re.findall(r'^\s+"(_[A-Za-z_]\w*)", referenced from:',text,re.M)
    if symbols:return sorted({s[1:] for s in symbols})
    return sorted(set(re.findall(r"undefined reference to [`']([A-Za-z_]\w*)['’]",text)))


def recover(root,fn,out,clang,flags,execute,deadline,shared,extension,log):
    from .verify import _tree_hashes
    from .link_c import build
    from .extract import _excluded_file
    root=Path(root).resolve();out=Path(out)
    needed=unresolved(Path(log).read_text(errors='replace'))
    if not needed:raise ValueError('C link failure did not identify supported undefined symbols')
    cache=Path(fn.get('build_cache',out/'provider-cache'));cache.mkdir(parents=True,exist_ok=True)
    compiler=execute([clang,'--version'],deadline-time.monotonic(),out/'c-provider-compiler.log')
    if compiler['returncode']:raise ValueError('C provider compiler version unavailable')
    configured=fn.get('project_compile_flags',{})
    content={'sources':_tree_hashes(root),'flags':flags,'configured':configured,
             'compiler':(out/'c-provider-compiler.log').read_text(),'policy':'unique compiled external definitions v1'}
    key=hashlib.sha256(json.dumps(content,sort_keys=True).encode()).hexdigest();location=cache/key
    with cache_lock(location,deadline):
        hit=(location/'providers.json').is_file()
        if hit:
            try:
                data=json.loads((location/'providers.json').read_text())
                if data.get('key')!=key or data.get('inputs')!=content:raise ValueError('cache input mismatch')
                for providers in data['providers'].values():
                    for unit in providers:
                        source=(root/unit['file']).resolve()
                        if not source.is_relative_to(root) or not source.is_file() or unit['flags']!=configured.get(unit['file'],[]):raise ValueError('invalid cached provider')
            except (ValueError,KeyError,TypeError):hit=False
        if not hit:
            location.mkdir(parents=True,exist_ok=True);data={'key':key,'providers':{},'rejected_units':[],'inputs':content}
            candidates=[p for p in sorted(root.rglob('*.c')) if not _excluded_file(p,root)]
            if len(candidates)>256:raise ValueError('automatic C provider scan exceeds 256 translation units')
            for i,path in enumerate(candidates):
                if time.monotonic()>=deadline:raise ValueError('C provider scan timeout')
                relative=path.relative_to(root).as_posix();unit_flags=configured.get(relative,[])
                ir=location/(str(i)+'.ll');logfile=location/(str(i)+'.log')
                argv=[clang,*unit_flags,*flags,'-I',str(root),'-I',str(path.parent),'-O2','-fno-vectorize','-fno-slp-vectorize','-S','-emit-llvm',str(path),'-o',str(ir)]
                record=execute(argv,deadline-time.monotonic(),logfile)
                if record['returncode']:
                    data['rejected_units'].append({'file':relative,'reason':'provider compilation failed','log':logfile.name});continue
                for line in ir.read_text().splitlines():
                    m=re.match(r'define\s+(.*?)@([A-Za-z_]\w*)\(',line)
                    if m and not re.search(r'\b(?:internal|private|available_externally)\b',m[1]):
                        data['providers'].setdefault(m[2],[]).append({'file':relative,'flags':unit_flags})
                    gm=re.match(r'@([A-Za-z_]\w*) = (.*)',line)
                    if gm and re.search(r'\b(?:global|constant)\b',gm[2]) and not re.search(r'\b(?:external|internal|private|available_externally)\b',gm[2]):
                        data['providers'].setdefault(gm[1],[]).append({'file':relative,'flags':unit_flags})
            temporary=location/'providers.tmp';temporary.write_text(json.dumps(data,indent=2));temporary.replace(location/'providers.json')
    chosen={};rounds=[]
    for iteration in range(8):
        for symbol in needed:
            providers=[u for u in data['providers'].get(symbol,[]) if u['file']!=fn.get('translation_unit',fn['file'])]
            if len(providers)!=1:raise ValueError('C symbol provider '+('ambiguous' if providers else 'missing')+': '+symbol)
            chosen[providers[0]['file']]=providers[0]
        linked={**fn,'link_units':list(chosen.values())}
        try:
            info=build(root,linked,out,clang,flags,execute,deadline,shared,extension)
            info.update(automatic=True,provider_index_key=key,provider_cache_hit=hit,
                        initially_unresolved=unresolved(Path(log).read_text(errors='replace')),provider_selection='unique compiled external symbol definitions',
                        provider_index=str(location/'providers.json'),iterations=rounds)
            return info
        except ValueError as exc:
            last=out/'c-linked-native.log'
            more=unresolved(last.read_text(errors='replace')) if last.exists() else []
            rounds.append({'reason':str(exc),'new_symbols':more})
            if not more or set(more)<=set(needed):raise
            needed=more
    raise ValueError('automatic C link-closure iteration budget exhausted')
