"""Compile selected C translation units separately and link their LLVM modules.

The selected units form a closed verification build. Dynamic symbol
interposition, external library behavior and original executable startup are not
proved. Every unit and flag is retained; unresolved reachable behavior is UNKNOWN.
"""
import json
from pathlib import Path
import shutil
import sys
import time

def build(root,fn,out,clang,global_flags,execute,deadline,shared,extension):
    root=Path(root).resolve();out=Path(out);units=fn.get('link_units')
    if not isinstance(units,list) or not units:raise ValueError('C linked build requires selected units')
    commands=[]
    def run(argv,label):
        log=out/(label+'.log');record=execute(argv,deadline-time.monotonic(),log);commands.append(record)
        (out/'c-link-commands.json').write_text(json.dumps(commands,indent=2))
        if record['returncode']!=0:raise ValueError(('C linked build timeout at ' if 'timeout' in record.get('reason','') else 'C linked build failed at ')+label)
        return log
    files=[];metadata=[];selected=(root/fn['file']).resolve();seen=set()
    for i,unit in enumerate([{'file':None,'flags':fn.get('compile_flags',[])}]+units):
        flags=unit.get('flags',[])
        if not isinstance(flags,list) or any(not isinstance(x,str) or '\0' in x for x in flags):raise ValueError('invalid linked C unit flags')
        if unit['file'] is None:source=out/'adapter.c'
        else:
            source=(root/unit['file']).resolve()
            if not source.is_relative_to(root) or not source.is_file() or source.suffix!='.c':raise ValueError('linked C unit must be a C source inside snapshot')
            if source==selected:continue
            if source in seen:raise ValueError('duplicate linked C translation unit')
            seen.add(source)
        bc=out/f'c-unit-{i:03d}.bc'
        argv=[clang,'-std=c11',*flags,*global_flags,'-O2','-fno-vectorize','-fno-slp-vectorize','-I',str(root),'-I',str(source.parent),'-I',str(selected.parent),'-emit-llvm','-c',str(source),'-o',str(bc)]
        run(argv,f'c-unit-{i:03d}');files.append(bc);metadata.append({'file':unit['file'] or '<adapter includes selected source>','flags':flags})
    merged=out/'c-merged.bc';merger=None
    if sys.platform=='darwin':
        library=Path(run([clang,'-print-file-name=libLTO.dylib'],'c-lto-location').read_text().strip()).resolve()
        if not library.is_file():raise ValueError('compiler-matched libLTO unavailable for linked C build')
        spec={'library':str(library),'inputs':list(map(str,files)),'output':str(merged),'export':'_automatch_entry'}
        (out/'c-lto-input.json').write_text(json.dumps(spec,indent=2))
        run([sys.executable,str(Path(__file__).parent/'vendor/lto_worker.py'),str(out/'c-lto-input.json')],'c-lto-merge');merger=str(library)
    else:
        linker=shutil.which('llvm-link')
        if not linker:raise ValueError('llvm-link required for linked C build on this host')
        run([linker,*map(str,files),'-o',str(merged)],'c-lto-merge');merger=linker
    run([clang,'-O2','-fno-vectorize','-fno-slp-vectorize','-S','-emit-llvm',str(merged),'-o',str(out/'c.ll')],'c-linked-ir')
    if '@automatch_entry(' not in (out/'c.ll').read_text():raise ValueError('C linked module lost the selected entry')
    run([clang,'-O2','-ffunction-sections','-fdata-sections',*shared,str(merged),'-o',str(out/('c'+extension))],'c-linked-native')
    return {'units':metadata,'merger':merger,'commands':'c-link-commands.json','scope':'closed selected C translation units; LTO internalization; symbol interposition and startup excluded'}
