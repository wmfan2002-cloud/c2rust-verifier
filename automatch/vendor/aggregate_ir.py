"""Integer SSA array insert/extract with per-lane poison tracking.

Overwriting a poison lane is allowed; reading any untouched poison lane is
UNKNOWN. No guessed aggregate ABI or arbitrary poison value is introduced.
"""
import re
from dataclasses import dataclass
try:
    from .verify_ir import Unsupported,split_args
except ImportError:
    from verify_ir import Unsupported,split_args

@dataclass(frozen=True)
class ArrayValue:
    ty:str
    lanes:tuple

def operation(e,op,env):
    m=re.fullmatch(r'insertvalue (\[(\d+) x (i(?:8|16|32|64|128))\]) ([^,]+), \3 ([^,]+), (\d+)',op)
    if m:
        ty,n,element,base,value,index=m.groups();n=int(n);index=int(index)
        if not 1<=n<=16 or index>=n:raise Unsupported('aggregate insert index/extent')
        if base in {'poison','undef'}:lanes=[None]*n
        elif base=='zeroinitializer':lanes=[e.bv(0,int(element[1:]))]*n
        else:
            previous=env.get(base)
            if not isinstance(previous,ArrayValue) or previous.ty!=ty:raise Unsupported('aggregate insertion type mismatch')
            lanes=list(previous.lanes)
        lanes[index]=e.const(element,value,env)
        return ArrayValue(ty,tuple(lanes)),e.true
    m=re.fullmatch(r'extractvalue (\[(\d+) x (i(?:8|16|32|64|128))\]) (%[-\w.$]+), (\d+)',op)
    if m:
        ty,n,element,base,index=m.groups();index=int(index);value=env.get(base)
        if not isinstance(value,ArrayValue) or value.ty!=ty or index>=int(n):raise Unsupported('aggregate extraction type/index mismatch')
        if value.lanes[index] is None:raise Unsupported('poison/undef aggregate lane observed')
        return value.lanes[index],e.true
    return None
