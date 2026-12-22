"""Identify the reviewed two-word RawVec allocation path by compiled IR.

The reference is an independent rustc ABI probe, never a subject binary.
The fingerprint includes all instructions in the three internal functions,
the target, referenced attributes and metadata, and allocator declarations.
Only local monomorphization suffixes and numeric attribute IDs are immaterial.
Unknown compiler versions/optimizations fail closed. This summary covers the
zero-capacity transition only, under the engine's successful Rust allocator.

Reproduce with rustc 1.98.1 (48a229cea), aarch64-apple-darwin:
  echo '#[no_mangle] pub fn probe(v:&mut Vec<(usize,usize)>,a:usize,b:usize){v.push((a,b))}' > probe.rs
  rustc --crate-type=cdylib -C opt-level=3 -C codegen-units=1 -C no-vectorize-loops -C no-vectorize-slp --emit=llvm-ir probe.rs
  python3 vector_growth.py probe.ll
"""
import hashlib
import re

REVIEWED='32509a65463c72d2bfc87c14209279ee3eb97c7c782505ca88af23d2cd768b6a'
_ENTRY=r'_RNvMs4_NtC\w+_5alloc7raw_vecINtB5_6RawVecTjjEE8grow_one(C\w+_\d+\w+)'
def fingerprint(ir,symbol):
    m=re.fullmatch(_ENTRY,symbol)
    if not m:return None
    suffix=m[1]
    def unique(regex):
        matches=re.findall(regex,ir,re.M)
        if len(matches)!=1:raise ValueError('missing or ambiguous ABI component')
        return matches[0]
    def attr(m):return unique('^attributes '+m[0]+r' = ([^\n]+)$')
    def md(m):return unique('^'+m[0]+r' = (!\{[^}\n]*\})$')
    data=[unique(r'^target datalayout = .+$'),unique(r'^target triple = .+$')]
    names=[symbol]
    for name in ('11RawVecInner14grow_amortized','11RawVecInner11finish_grow'):
        names.append(unique(r'^define internal fastcc [^@\n]+@(_RNvMs5_NtC\w+_5alloc7raw_vecNtB5_'+name+re.escape(suffix)+r')\('))
    parts=[unique(r'^define internal fastcc [^@\n]+@'+re.escape(n)+r'\([^\n]+\{\n(?:[^\n]*\n)*?^\}$') for n in names]
    for n in names:
        if sum(part.count('@'+n+'(') for part in parts)!=(1 if n==symbol else 2):return None
    for name in sorted(set(re.findall(r'@([-\w.]+)\(','\n'.join(parts)))-set(names)):
        parts.append(unique(r'^declare [^@\n]+@'+re.escape(name)+r'\([^\n]*$'))
        if re.search(r'^(?:define [^@\n]+@|@)'+re.escape(name)+r'[( ]',ir,re.M):return None
    for part in parts:
        body=re.sub(r';[^\n]*','',part)
        body=re.sub(r'#\d+',attr,body)
        body=re.sub(r'!\d+',md,body)
        for n in names:body=body.replace('@'+n+'(', '@'+n[:-len(suffix)]+'(')
        data.append('\n'.join(s.rstrip() for s in body.splitlines() if s.strip()))
    return hashlib.sha256('\n'.join(data).encode()).hexdigest()

def recognized(ir,symbol):
    try:return fingerprint(ir,symbol)==REVIEWED
    except (ValueError,KeyError,IndexError):return False

if __name__=='__main__':
    from pathlib import Path
    import sys
    for path in sys.argv[1:]:
        module=Path(path).read_text()
        fn,=re.findall(r'^define internal fastcc void @('+_ENTRY+r')\(',module,re.M)
        print(fingerprint(module,fn[0]),path)
