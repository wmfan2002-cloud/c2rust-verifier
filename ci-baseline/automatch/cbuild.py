"""Read compilation-database arguments without executing recorded commands.

Supported flags are explicit. Ambiguous or unsupported entries are diagnosed;
no cross-translation-unit semantic linkage is claimed by this module.
"""
import hashlib
import json
from pathlib import Path
import re
import shlex


def load(path,original_root,snapshot_root):
    path=Path(path).resolve();original_root=Path(original_root).resolve();snapshot_root=Path(snapshot_root).resolve()
    raw=path.read_bytes();records=json.loads(raw);entries={};rejected=[];ambiguous=set()
    if not isinstance(records,list):raise ValueError('compile_commands must contain a list')
    for row in records:
        rel=None
        try:
            if not isinstance(row,dict):raise ValueError('invalid compilation entry')
            directory=Path(row['directory'])
            if not directory.is_absolute():directory=path.parent/directory
            directory=directory.resolve()
            source=(directory/row['file']).resolve()
            if not source.is_relative_to(original_root):raise ValueError('translation unit outside selected C root')
            rel=source.relative_to(original_root).as_posix()
            argv=row.get('arguments')
            if argv is None:argv=shlex.split(row['command'])
            if not isinstance(argv,list) or not argv or any(not isinstance(x,str) or '\0' in x for x in argv):raise ValueError('invalid compiler argument vector')
            if Path(argv[0]).name not in {'clang','gcc','cc'} and not re.fullmatch(r'(?:clang|gcc)-\d+',Path(argv[0]).name):raise ValueError('compiler wrappers are unsupported; provide expanded arguments')
            def resolve(value):
                p=(directory/value).resolve()
                return str(snapshot_root/p.relative_to(original_root)) if p.is_relative_to(original_root) else str(p)
            flags=[];i=1
            while i<len(argv):
                flag=argv[i];i+=1
                if flag in {'-c','-S','-MMD','-MD','-MP','-g','-pipe'} or re.fullmatch(r'-O[0-3sgz]',flag):continue
                if flag in {'-o','-MF','-MT','-MQ'}:
                    if i>=len(argv):raise ValueError('missing driver argument')
                    i+=1;continue
                if flag in {'-I','-isystem','-iquote','-include','-imacros','-isysroot','--sysroot'}:
                    if i>=len(argv):raise ValueError('missing path argument')
                    flags.extend([flag,resolve(argv[i])]);i+=1;continue
                if flag in {'-D','-U'}:
                    if i>=len(argv):raise ValueError('missing macro argument')
                    flags.append(flag+argv[i]);i+=1;continue
                if flag.startswith('-I') and len(flag)>2:flags.extend(['-I',resolve(flag[2:])]);continue
                if re.fullmatch(r'-(?:D|U).+',flag) or re.fullmatch(r'-std=(?:c|gnu)(?:89|90|99|11|17|18|2x|23)',flag) or flag in {'-funsigned-char','-fsigned-char','-fshort-enums','-fno-builtin','-fwrapv','-fno-strict-aliasing','-pthread','-fPIC','-fpic'}:
                    flags.append(flag);continue
                if flag.startswith('-W') and ',' not in flag:flags.append(flag);continue
                if not flag.startswith('-') and (directory/flag).resolve()==source:continue
                raise ValueError('unsupported compilation argument: '+flag)
            if rel in entries and entries[rel]!=flags:ambiguous.add(rel);raise ValueError('multiple build configurations for one translation unit')
            if rel not in ambiguous:entries[rel]=flags
        except (KeyError,TypeError,ValueError) as exc:
            rejected.append({'file':rel,'reason':str(exc)})
            if rel:ambiguous.add(rel);entries.pop(rel,None)
    return {'entries':entries,'rejected':rejected,'sha256':hashlib.sha256(raw).hexdigest(),'policy':'supported preprocessing/semantic flags preserved; O2 verification instrumentation; no multi-unit linking'}
