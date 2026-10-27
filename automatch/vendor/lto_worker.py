"""Isolated compiler-matched libLTO bitcode merge; recorded inputs only."""
import ctypes
import json
from pathlib import Path
import sys

def merge(spec):
    library=ctypes.CDLL(spec['library']);p=ctypes.c_void_p;s=ctypes.c_char_p
    signatures=[('lto_codegen_create',[],p),('lto_module_create',[s],p),('lto_codegen_add_module',[p,p],ctypes.c_bool),('lto_codegen_add_must_preserve_symbol',[p,s],None),('lto_codegen_write_merged_modules',[p,s],ctypes.c_bool),('lto_get_error_message',[],s),('lto_get_version',[],s),('lto_codegen_dispose',[p],None)]
    for name,args,ret in signatures:
        fn=getattr(library,name);fn.argtypes=args;fn.restype=ret
    def error():return (library.lto_get_error_message() or b'unknown libLTO error').decode(errors='replace')
    cg=library.lto_codegen_create()
    if not cg:raise ValueError(error())
    try:
        library.lto_codegen_add_must_preserve_symbol(cg,spec['export'].encode())
        for filename in spec['inputs']:
            module=library.lto_module_create(filename.encode())
            if not module:raise ValueError(error())
            if library.lto_codegen_add_module(cg,module):raise ValueError(error())
        if library.lto_codegen_write_merged_modules(cg,spec['output'].encode()):raise ValueError(error())
        print(json.dumps({'library_version':library.lto_get_version().decode(),'modules':len(spec['inputs']),'export':spec['export']}))
    finally:library.lto_codegen_dispose(cg)

if __name__=='__main__':merge(json.loads(Path(sys.argv[1]).read_text()))
