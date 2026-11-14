"""Package proof evidence while omitting regenerable compiler caches."""
import argparse
import json
from pathlib import Path
import tarfile

def main():
    p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    root=a.root.resolve();output=a.out.resolve();excluded={'cargo-target','test-target','target','.git','__pycache__','build-cache'}
    def keep(info):
        if excluded.intersection(Path(info.name).parts):return None
        return info
    with tarfile.open(output,'w:gz') as tar:tar.add(root,arcname=root.name,filter=keep)
    output.with_suffix(output.suffix+'.manifest.json').write_text(json.dumps({'source':str(root),'excluded_directories':sorted(excluded),
        'policy':'Proof queries, IR, source adapters, input snapshots, results and logs retained; regenerable build/provider caches omitted. Original artifact manifests may list the omitted caches.'},indent=2))

if __name__=='__main__':main()
