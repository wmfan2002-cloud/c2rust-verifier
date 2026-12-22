"""Safe module bridges with an FFI observation harness in a separate Cargo crate.

The target crate's unsafe-code restriction is not weakened. Public re-exports
are added only to a snapshot. Unsupported/ambiguous module graphs fail closed.
"""
from pathlib import Path
import json
import re
import shutil
import sys
import time
import tomllib

NAME='__automatch_observe_v09'

def module_chain(root, lib, fn):
    from .extract import _mask_trivia, _match_brace
    root=Path(root).resolve();target=(root/fn['file']).resolve();matches=[];visited=set()
    def walk(path,chain,lo=0,hi=None,ancestors=()):
        path=path.resolve()
        if not path.is_relative_to(root) or not path.is_file():raise ValueError('external bridge module outside snapshot')
        text=path.read_text();masked=_mask_trivia(text);hi=len(text) if hi is None else hi
        key=(path,lo,hi,tuple(x['name'] for x in chain))
        if key in visited or len(chain)>32:raise ValueError('cyclic/over-budget Rust module graph')
        visited.add(key)
        if path==target:
            lines=text.splitlines(keepends=True)
            pos=sum(map(len,lines[:fn['line']-1]))+fn['column']-1
            if lo<=pos<hi:matches.append((hi-lo,list(chain),{'path':path,'lo':lo,'hi':hi}))
        for m in re.finditer(r'\bmod\s+([A-Za-z_]\w*)\s*([;{])',masked[lo:hi]):
            start=lo+m.start();end=lo+m.end();prefix=masked[lo:start]
            if prefix.count('{')!=prefix.count('}'):continue
            name,kind=m.groups();scope={'name':name,'parent':path,'parent_lo':lo,'parent_hi':hi}
            if kind=='{':
                close=_match_brace(text,end-1)
                if close>=hi:raise ValueError('unclosed inline module')
                walk(path,chain+[scope],end,close,ancestors)
            else:
                # Accept ordinary module layout and literal #[path] attributes.
                prefix=text[max(lo,start-400):start]
                attr=re.search(r'#\s*\[\s*path\s*=\s*("[^"\n]+")\s*\]\s*(?:pub(?:\([^)]*\))?\s*)?$',prefix)
                if attr:
                    value=json.loads(attr[1]);candidates=[path.parent/value]
                else:
                    # Cargo may name the crate root arbitrarily (e.g. root.rs).
                    # Its out-of-line modules are siblings just as for lib.rs;
                    # ordinary non-root foo.rs modules use the foo/ directory.
                    directory=path.parent if path==Path(lib).resolve() or path.name in {'lib.rs','main.rs','mod.rs'} else path.with_suffix('')
                    # Inline modules add their directory name for out-of-line descendants.
                    if lo:
                        inline_names=[e['name'] for e in chain if e['parent']==path]
                        directory=directory.joinpath(*inline_names)
                    candidates=[directory/(name+'.rs'),directory/name/'mod.rs']
                existing=[p for p in candidates if p.is_file()]
                if not existing:continue # cfg-disabled/missing modules must be checked by Cargo
                if len(existing)!=1:raise ValueError('ambiguous Rust module files')
                if existing[0].resolve() in ancestors:raise ValueError('cyclic Rust module inclusion')
                walk(existing[0],chain+[scope],ancestors=ancestors+(path,))
    walk(Path(lib),[])
    if not matches:raise ValueError('target not found in selected library module graph')
    width=min(m[0] for m in matches);best=[m for m in matches if m[0]==width]
    if len(best)!=1:raise ValueError('target has ambiguous module inclusion')
    return best[0][1],best[0][2]


def insert(root,lib,fn,safe_bridge):
    from .record_returns import associated_scope
    chain,scope=module_chain(root,lib,fn)
    path=(Path(root)/fn['file']).resolve();text=path.read_text()
    if NAME in text:raise ValueError('observation helper name collision')
    if fn.get('scope_kinds')==['impl']:
        if re.fullmatch(r"\w+<'\w+>::\w+",fn.get('qualified_name','')):
            # Only the insertion point is generic. The module-level safe bridge
            # constructs the exact type with a locally inferred borrow lifetime.
            from .extract import _mask_trivia, _match_brace
            masked=_mask_trivia(text)
            name,method=fn['qualified_name'].split('::')
            at=sum(map(len,text.splitlines(keepends=True)[:fn['line']-1]))+fn['column']-1
            hits=[]
            for m in re.finditer(r"\bimpl\s*<\s*('\w+)\s*>\s*(\w+)\s*<\s*\1\s*>\s*\{",masked):
                if m[2]+'<'+m[1]+'>'!=name:continue
                end=_match_brace(text,m.end()-1)
                if (m.end()<=at<end and method==fn['name']
                        and masked[:m.start()].count('{')==masked[:m.start()].count('}')):
                    hits.append(end+1)
            if len(hits)!=1:raise ValueError('ambiguous lifetime-bound inherent method')
            position=hits[0]
        else:
            position=associated_scope(text,fn,method_location=True)['closing']+1
    else:
        lines=text.splitlines(keepends=True)
        position=sum(map(len,lines[:fn['end_line']-1]))+fn['end_column']-1
        if position<1 or text[position-1]!='}':raise ValueError('stale bridge source span')
    edits={path:[(position,'\n#[doc(hidden)]\n#[inline(always)]\n'+safe_bridge+'\n')]}
    for edge in chain:
        parent=edge['parent'];original=parent.read_text()
        if NAME in original:raise ValueError('observation re-export name collision')
        edits.setdefault(parent,[]).append((edge['parent_hi'],
             '\n#[doc(hidden)]\npub use self::'+edge['name']+'::'+NAME+';\n'))
    for file,changes in edits.items():
        original=file.read_text()
        for offset,addition in sorted(changes,reverse=True):original=original[:offset]+addition+original[offset:]
        file.write_text(original)
    return [e['name'] for e in chain]


def _profiles(manifest):
    """Preserve original profile settings; force LTO only in harness instrumentation."""
    value=tomllib.loads(Path(manifest).read_text());profiles=value.get('profile',{})
    def scalar(v):
        if isinstance(v,bool):return str(v).lower()
        if isinstance(v,(str,int,float)):return json.dumps(v)
        if isinstance(v,list):return '['+', '.join(scalar(x) for x in v)+']'
        raise ValueError('unsupported profile value')
    def table(obj,path):
        lines=['['+'.'.join(json.dumps(x) for x in path)+']']
        lines += [json.dumps(k)+' = '+scalar(v) for k,v in obj.items() if not isinstance(v,dict)]
        for k,v in obj.items():
            if isinstance(v,dict):lines+=table(v,path+[k])
        return lines
    # LTO is needed to expose cross-crate semantics to the IR checker. Other
    # selected overflow/panic/feature semantics remain the original settings.
    for name in set(profiles)|{'release','dev'}:
        profiles.setdefault(name,{})
        profiles[name]['lto']=True;profiles[name]['codegen-units']=1
    return '\n'.join(table(profiles,['profile']))


def build(root,fn,external,out,execute,deadline,config):
    root=Path(root).resolve();out=Path(out);clone=out/'crate-source'
    shutil.copytree(root,clone,ignore=shutil.ignore_patterns('target','.git','__pycache__'))
    manifest=(clone/config.get('manifest','Cargo.toml')).resolve()
    if not manifest.is_relative_to(clone.resolve()):raise ValueError('manifest outside source snapshot')
    cargo=shutil.which('cargo')
    if not cargo:raise ValueError('cargo required')
    commands=[]
    def run(argv,label):
        log=out/(label+'.log');record=execute(argv,deadline-time.monotonic(),log,cwd=clone);commands.append(record)
        (out/'cargo-commands.json').write_text(json.dumps(commands,indent=2))
        if record['returncode']!=0:raise ValueError(('Cargo timeout at ' if 'timeout' in record.get('reason','') else 'Cargo build failed at ')+label)
        return log
    meta=json.loads(run([cargo,'metadata','--offline','--no-deps','--format-version','1','--manifest-path',str(manifest)],'cargo-metadata').read_text())
    workspace=Path(meta['workspace_root']).resolve()
    if not workspace.is_relative_to(clone.resolve()):raise ValueError('workspace outside snapshot')
    packages=[p for p in meta['packages'] if p['id'] in meta['workspace_members'] and
              (p['name']==config['package'] if config.get('package') else Path(p['manifest_path']).resolve()==manifest)]
    if len(packages)!=1:raise ValueError('one selected Cargo package required')
    workspace_manifest=tomllib.loads((workspace/'Cargo.toml').read_text())
    if any(k in workspace_manifest for k in ['patch','replace']):raise ValueError('external Cargo harness requires preserving workspace patch/replace configuration; unsupported')
    selected=packages[0];libs=[t for t in selected['targets'] if any(k in t['kind'] for k in ['lib','rlib'])]
    if len(libs)!=1:raise ValueError('external adapter requires one Rust library target')
    if any(d.get('path') and not Path(d['path']).resolve().is_relative_to(clone.resolve()) for p in meta['packages'] for d in p['dependencies']):
        raise ValueError('path dependency outside snapshot')
    chain=insert(clone,libs[0]['src_path'],fn,external['safe_bridge'])
    harness=out/'observation-crate';(harness/'src').mkdir(parents=True)
    dep={'package':selected['name'],'path':str(Path(selected['manifest_path']).parent),
         'default-features':not config.get('no_default_features',False),'features':config.get('features',[])}
    text='[package]\nname="automatch_observation_v09"\nversion="0.0.0"\nedition="2021"\n[lib]\ncrate-type=["cdylib"]\n[workspace]\n[dependencies.subject]\n'
    for k,v in dep.items():text+=k+' = '+(str(v).lower() if isinstance(v,bool) else json.dumps(v))+'\n'
    text+=_profiles(workspace/'Cargo.toml')+'\n'
    (harness/'Cargo.toml').write_text(text);(harness/'src/lib.rs').write_text(external['outer_bridge'])
    if (workspace/'Cargo.lock').exists():shutil.copy2(workspace/'Cargo.lock',harness/'Cargo.lock')
    target=out/'cargo-target';profile=config.get('profile','release')
    cmd=[cargo,'rustc','--offline','--manifest-path',str(harness/'Cargo.toml'),'--lib','--profile',profile,'--target-dir',str(target),
         '--','--emit=llvm-ir,link','-C','no-vectorize-loops','-C','no-vectorize-slp']
    run(cmd,'cargo-build')
    ir=[p for p in target.rglob('*.ll') if re.search(r'^define .*@automatch_entry\(',p.read_text(),re.M)]
    extension='.dylib' if sys.platform=='darwin' else '.so'
    native=list(target.rglob('libautomatch_observation_v09'+extension))
    if len(ir)!=1 or not native:raise ValueError('external harness did not yield one entry IR/native artifact')
    shutil.copy2(ir[0],out/'rust.ll');shutil.copy2(native[0],out/('rust'+extension))
    (out/'cargo-metadata.json').write_text(json.dumps(meta,indent=2))
    return {'package':selected['name'],'features':config.get('features',[]),'no_default_features':bool(config.get('no_default_features')),
            'profile':profile,'offline':True,'instrumentation':'safe inline module bridge and re-exports; unsafe FFI in separate observation crate; cross-crate LTO',
            'module_chain':chain,'unsafe_restrictions_preserved':True,'profile_adjustments':{'lto':True,'codegen-units':1},'commands':'cargo-commands.json',
            'configuration_scope':'selected host Cargo profile/features; invocation configuration inherited; dependency lock resolution recorded in harness Cargo.lock'}


def scalar_adapter(bridge):
    """Split a scalar-only generated wrapper into safe projection and outer ABI."""
    from .extract import _mask_trivia
    m=re.fullmatch(r'\s*#\[unsafe\(no_mangle\)\]\s*pub extern "C" fn automatch_entry\(([^)]*)\) -> (\w+)\s*\{(.*)\}\s*',bridge,re.S)
    if not m:raise ValueError('unsupported external scalar bridge template')
    params,ret,body=m.groups()
    if re.search(r'\bunsafe\b',_mask_trivia(body)) or '*' in params or '&' in params:
        raise ValueError('external scalar bridge must contain only safe value operations')
    names=[]
    for parameter in params.split(',') if params.strip() else []:
        p=re.fullmatch(r'\s*(arg\d+)\s*:\s*(?:[iu](?:8|16|32|64)|bool|f64)\s*',parameter)
        if not p:raise ValueError('unsupported external scalar argument')
        names.append(p[1])
    safe=f'pub fn {NAME}({params}) -> {ret} {{{body}}}'
    outer=f'#[no_mangle]\npub extern "C" fn automatch_entry({params}) -> {ret} {{subject::{NAME}('+', '.join(names)+')}\n'
    return {'safe_bridge':safe,'outer_bridge':outer}
