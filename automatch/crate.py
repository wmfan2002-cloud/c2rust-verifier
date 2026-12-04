"""Compile a copied Cargo library in its module and dependency context.

Free functions at file scope and inside lexical inline modules are bridged. Inactive
modules, duplicate inclusion, external workspace dependencies and unsupported
code retain UNKNOWN. Cargo builds are offline and use a lockfile when supplied.
"""
from contextlib import contextmanager
from pathlib import Path
import json
import os
import shutil
import threading
import time

_TARGET_LOCKS_GUARD = threading.Lock()
_TARGET_LOCKS: dict[str, threading.Lock] = {}


@contextmanager
def _shared_target_lock(target: Path):
    key = str(target.resolve())
    with _TARGET_LOCKS_GUARD:
        tlock = _TARGET_LOCKS.setdefault(key, threading.Lock())
    with tlock:
        target.mkdir(parents=True, exist_ok=True)
        lock_file = target / '.automatch-cargo.lock'
        fh = lock_file.open('a+')
        try:
            try:
                import fcntl
                fcntl.flock(fh.fileno(), fcntl.LOCK_EX)
            except Exception:
                pass
            yield
        finally:
            try:
                import fcntl
                fcntl.flock(fh.fileno(), fcntl.LOCK_UN)
            except Exception:
                pass
            fh.close()

def build(root, fn, bridge, out, execute, deadline, config):
    clone=out/'crate-source'
    shutil.copytree(root,clone,ignore=shutil.ignore_patterns('target','.git','__pycache__'))
    manifest=clone/config.get('manifest','Cargo.toml')
    if not manifest.resolve().is_relative_to(clone.resolve()) or not manifest.is_file():
        raise ValueError('Cargo manifest must be inside the Rust source root')
    cargo=shutil.which('cargo')
    if not cargo: raise ValueError('cargo is required for crate compilation')
    # Metadata with no dependencies selects exactly one library target. Actual
    # dependency resolution and features are still handled by Cargo itself.
    cmd=[cargo,'metadata','--offline','--no-deps','--format-version','1','--manifest-path',str(manifest)]
    commands=[]
    def run(argv,label):
        log=out/(label+'.log');record=execute(argv,deadline-time.monotonic(),log,cwd=clone);commands.append(record)
        (out/'cargo-commands.json').write_text(json.dumps(commands,indent=2))
        if record['returncode']!=0:raise ValueError(('Cargo timeout at ' if 'reason' in record and 'timeout' in record['reason'] else 'Cargo build failed at ')+label)
        return log
    meta=json.loads(run(cmd,'cargo-metadata').read_text())
    workspace=Path(meta['workspace_root']).resolve()
    if not workspace.is_relative_to(clone.resolve()):raise ValueError('Cargo workspace is outside the source snapshot')
    packages=[p for p in meta['packages'] if p['id'] in meta['workspace_members']]
    package=config.get('package')
    if package:packages=[p for p in packages if p['name']==package]
    else:packages=[p for p in packages if Path(p['manifest_path']).resolve()==manifest.resolve()]
    if len(packages)!=1:raise ValueError('Cargo requires one selected package')
    selected=packages[0]
    if any(d.get('path') and not Path(d['path']).resolve().is_relative_to(clone.resolve()) for p in meta['packages'] for d in p['dependencies']):
        raise ValueError('Cargo path dependencies must be included within the source snapshot')
    libs=[t for t in selected['targets'] if any(k in t['kind'] for k in ['lib','rlib','cdylib','staticlib'])]
    if len(libs)!=1:raise ValueError('Cargo requires one library target; binary-only crates unsupported')
    path=(clone/fn['file']).resolve()
    if not path.is_relative_to(clone.resolve()) or not path.is_file():raise ValueError('Cargo function source outside snapshot')
    # Compile a bridge in the actual module, preserving its sibling imports and
    # privacy. Source hashes cover the untouched input; this is a separate copy.
    source=path.read_text()
    if fn.get('scope_kinds') == ['impl']:
        # Return-record associated functions need a free bridge in the owning
        # module. Validate the nongeneric inherent impl against source bytes and
        # insert after its closing brace, never as an extern method inside it.
        from .record_returns import associated_scope
        scope = associated_scope(source, fn)
        position = scope['closing'] + 1
        source = source[:position]+'\n'+bridge+'\n'+source[position:]
    elif fn.get('scope_kinds'):
        if any(k!='mod' for k in fn['scope_kinds']):raise ValueError('unsupported Rust scope for module bridge')
        lines=source.splitlines(keepends=True)
        position=sum(map(len,lines[:fn['end_line']-1]))+fn['end_column']-1
        if position<1 or source[position-1]!='}':raise ValueError('stale Rust function span')
        source=source[:position]+'\n'+bridge+'\n'+source[position:]
    else:
        source+='\n'+bridge
    path.write_text(source)
    (out/'cargo-metadata.json').write_text(json.dumps(meta,indent=2))
    shared_cfg = config.get('shared_target_dir') or os.environ.get('AUTOMATCH_SHARED_CARGO_TARGET_DIR')
    use_shared = bool(shared_cfg)
    target = Path(shared_cfg).resolve() if use_shared else (out / 'cargo-target')
    cmd=[cargo,'rustc','--offline','--manifest-path',str(manifest),'-p',selected['name'],'--lib',
         '--profile',config.get('profile','release'),'--target-dir',str(target),'--crate-type','cdylib']
    if (workspace/'Cargo.lock').exists():cmd.append('--locked')
    if config.get('features'):cmd+=['--features',','.join(config['features'])]
    if config.get('no_default_features'):cmd.append('--no-default-features')
    cmd+=['--','--emit=llvm-ir,link','-C','codegen-units=1','-C','no-vectorize-loops','-C','no-vectorize-slp']
    if use_shared:
        with _shared_target_lock(target):
            # Remove stale emitted artifacts for the top-level bridge crate only,
            # preserving all compiled external dependency .rlibs cleanly.
            crate_stem = libs[0]['name'].replace('-', '_')
            for old_ll in target.rglob('*.ll'):
                try:
                    old_ll.unlink()
                except OSError:
                    pass
            prof_dir = target / config.get('profile', 'release')
            if prof_dir.is_dir():
                for pat in (f'{crate_stem}*', f'lib{crate_stem}*'):
                    for stale in list(prof_dir.glob(pat)) + list((prof_dir / 'deps').glob(pat) if (prof_dir / 'deps').is_dir() else []):
                        if stale.is_file():
                            try:
                                stale.unlink()
                            except OSError:
                                pass
            run(cmd,'cargo-build')
            ir=[p for p in target.rglob('*.ll') if 'define ' in p.read_text() and '@automatch_entry(' in p.read_text()]
            native=list(target.rglob('lib'+crate_stem+('.dylib' if __import__('sys').platform=='darwin' else '.so')))
            if len(ir)!=1 or not native:raise ValueError('Cargo selected module did not yield one bridge IR/native artifact')
            shutil.copyfile(ir[0],out/'rust.ll')
            shutil.copyfile(native[0],out/('rust'+native[0].suffix))
    else:
        run(cmd,'cargo-build')
        ir=[p for p in target.rglob('*.ll') if 'define ' in p.read_text() and '@automatch_entry(' in p.read_text()]
        native=list(target.rglob('lib'+libs[0]['name']+('.dylib' if __import__('sys').platform=='darwin' else '.so')))
        if len(ir)!=1 or not native:raise ValueError('Cargo selected module did not yield one bridge IR/native artifact')
        shutil.copyfile(ir[0],out/'rust.ll')
        shutil.copyfile(native[0],out/('rust'+native[0].suffix))
    return {'package':selected['name'],'edition':selected['edition'],'profile':config.get('profile','release'),
            'features':config.get('features',[]),'no_default_features':bool(config.get('no_default_features')),
            'manifest':config.get('manifest','Cargo.toml'),'offline':True,
            'instrumentation':'module-local bridge; cdylib emission; one codegen unit; vectorization disabled for checked scalar/memory IR',
            'commands':'cargo-commands.json','configuration_scope':'selected Cargo profile and host target; inherited Cargo configuration'}
