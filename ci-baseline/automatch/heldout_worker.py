"""Independent input generation and direct native observations; no SMT formulas.

This is an additional test oracle, not a proof. Adapter code remains shared with
verification and is explicitly recorded as a limitation.
"""
import ctypes
import hashlib
import json
from pathlib import Path
import random
import sys

TYPE={'u8':ctypes.c_uint8,'i8':ctypes.c_int8,'u16':ctypes.c_uint16,'i16':ctypes.c_int16,
      'u32':ctypes.c_uint32,'i32':ctypes.c_int32,'u64':ctypes.c_uint64,'i64':ctypes.c_int64,'bool':ctypes.c_bool}


def run(config):
    data=json.loads(Path(config).read_text());spec=data['spec'];regions=spec.get('memory_allocations',[])
    inputs=spec['function']['inputs'][len(regions):];output=spec['function']['output']
    if any(t not in TYPE for t in inputs+[output]):raise ValueError('held-out native test type unsupported')
    fn=getattr(ctypes.CDLL(data['library']),'automatch_entry')
    fn.argtypes=[ctypes.c_void_p]*len(regions)+[TYPE[t] for t in inputs];fn.restype=TYPE[output]
    observations=[]
    for vector in data['vectors']:
        values=iter(vector);blocks=[];addresses=[]
        for region in regions:
            size=region['bytes'];block=ctypes.create_string_buffer(max(1,size)+64);address=(ctypes.addressof(block)+31)&~15
            ctypes.memset(address-16,0xA5,size+32)
            for j in range(size):ctypes.c_uint8.from_address(address+j).value=next(values)
            blocks.append(block);addresses.append(address)
        scalars=list(values)
        value=fn(*addresses,*scalars)
        for a,r in zip(addresses,regions):
            if ctypes.string_at(a-16,16)!=b'\xa5'*16 or ctypes.string_at(a+r['bytes'],16)!=b'\xa5'*16:raise ValueError('native canary corruption')
        result={'return':int(value)%(1<<(8*ctypes.sizeof(TYPE[output]))),
                'regions':[list(ctypes.string_at(a,r['bytes'])) for a,r in zip(addresses,regions)]}
        observations.append(result)
    Path(data['out']).write_text(json.dumps(observations))


def vectors(spec,count=257):
    rng=random.Random(99281913);regions=spec.get('memory_allocations',[])
    types=['u8']*sum(r['bytes'] for r in regions)+spec['function']['inputs'][len(regions):]
    if any(t not in TYPE for t in types):raise ValueError('independent input generator unsupported type')
    cases=[[rng.getrandbits(1 if t=='bool' else 8*ctypes.sizeof(TYPE[t])) for t in types] for _ in range(count)]
    for case in cases:
        for constraint in spec.get('input_ranges',[]):
            i=constraint['arg_index'];case[i]=constraint['min']+case[i]%(constraint['max']-constraint['min']+1)
    return [list(v) for v in dict.fromkeys(map(tuple,cases))]


if __name__=='__main__':run(sys.argv[1])
