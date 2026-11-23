"""Isolated native/formula and archived-query validation of memory proofs."""
import ctypes
import json
from pathlib import Path
import random
import sys
from scalar_worker import TYPE_INFO,_write,_hash,_bits_to_native,_normalize_output,_model_value
from buffer_worker import replay_query
from memory_ir import MemoryEngine,verify_memory

def run(spec_path):
    spec=json.loads(Path(spec_path).read_text());directory=Path(spec['directory']);result={'status':'UNKNOWN'}
    try:
        if sys.byteorder!='little' or ctypes.sizeof(ctypes.c_void_p)!=8:raise ValueError('memory backend requires 64-bit little-endian host')
        regions=spec['memory_allocations'];sizes=[x['bytes'] for x in regions];total=sum(sizes)
        pointer_map=spec.get('pointer_map') or [{'kind':'allocation','allocation':i} for i in range(len(regions))]
        ptr_count=len(pointer_map)
        types=spec['function']['inputs'][ptr_count:];ret=spec['function']['output'];symbol=spec['symbol']
        irs=[(directory/(lang+'.ll')).read_text() for lang in ['c','rust']]
        callee_summaries=spec.get('callee_summaries') or []
        subject=spec.get('subject')
        advanced_memory=spec.get('advanced_memory',True)
        proof=verify_memory(*irs,symbol,regions,spec['timeout_ms'],directory/'query.smt2',spec['loop_bound'],callee_summaries=callee_summaries,subject=subject,pointer_map=pointer_map,advanced_memory=advanced_memory)
        result['solver']=proof;_write(directory/'solver-result.json',proof)
        result['ir_sha256']={lang:_hash(directory/(lang+'.ll')) for lang in ['c','rust']}
        if proof['status']=='UNKNOWN':
            result['reason']=proof.get('reason','unsupported memory IR');_write(directory/'worker-result.json',result);return
        libs=[ctypes.CDLL(str(directory/(lang+spec['extension']))) for lang in ['c','rust']];natives=[getattr(lib,symbol) for lib in libs]
        for fn in natives:fn.argtypes=[ctypes.c_void_p]*ptr_count+[TYPE_INFO[t][1] for t in types];fn.restype=TYPE_INFO[ret][1]
        engine=MemoryEngine(regions,spec['timeout_ms'],spec['loop_bound'],callee_summaries=callee_summaries,subject=subject,pointer_map=pointer_map,advanced_memory=advanced_memory)
        expressions=[engine.execute(ir,symbol,initialize=i==0)[0] for i,ir in enumerate(irs)]
        flat=['u8']*total+types;rng=random.Random(725271)
        patterns=[0,1,127,128,255,0xffffffffffffffff]
        if 'f64' in types:patterns+=[0x7ff0000000000000,0xfff0000000000000,0x7ff8000000000000,0x7ff8000000000001,0x3ff0000000000000]
        cases=[[x % (1<<TYPE_INFO[t][2]) for t in flat] for x in patterns]
        cases += [[rng.getrandbits(TYPE_INFO[t][2]) for t in flat] for _ in range(128)]
        if proof.get('input_bits') is not None:cases.append(proof['input_bits'])
        witness=None
        def decode(number):
            data=[]
            for _ in range(total):data.append(number&255);number>>=8
            data.reverse();groups=[];offset=0
            for size in sizes:groups.append(data[offset:offset+size]);offset+=size
            return {'return_bits':bool(number) if ret=='bool' else number,'region_bytes':groups}
        for vector in cases:
            constants=[engine.s.mkBoolean(bool(x)) if t=='bool' else engine.s.mkBitVector(TYPE_INFO[t][2],x) for x,t in zip(vector,flat)]
            expected=[decode(int(engine.s.simplify(expr.substitute(engine.inputs,constants) if constants else expr).getBitVectorValue(10))) for expr in expressions]
            observed=[]
            for fn in natives:
                blocks=[];addresses=[];offset=0
                for size in sizes:
                    block=ctypes.create_string_buffer(max(1,size)+64);address=(ctypes.addressof(block)+31)&~15
                    ctypes.memset(address-16,0xA5,size+32)
                    for j,x in enumerate(vector[offset:offset+size]):ctypes.c_uint8.from_address(address+j).value=x
                    blocks.append(block);addresses.append(address);offset+=size
                ptr_args=[0 if pm.get('kind')=='null' else addresses[pm['allocation']] for pm in pointer_map]
                args=[_bits_to_native(v,t) for v,t in zip(vector[total:],types)]
                value=_normalize_output(fn(*ptr_args,*args),ret)
                memory=[[ctypes.c_uint8.from_address(address+j).value for j in range(size)] for address,size in zip(addresses,sizes)]
                for address,size in zip(addresses,sizes):
                    if ctypes.string_at(address-16,16)!=b'\xA5'*16 or ctypes.string_at(address+size,16)!=b'\xA5'*16:raise ValueError('native memory canary was overwritten')
                observed.append({'return_bits':value,'region_bytes':memory})
            if observed!=expected:raise ValueError('memory native/formula validation disagrees')
            if proof['status']=='PROVED_SCOPED' and observed[0]!=observed[1]:raise ValueError('native state mismatch contradicts solver')
            if proof.get('input_bits')==vector:
                if observed[0]==observed[1] or observed!=[decode(_model_value(proof[k])) for k in ['c_result','rust_result']]:raise ValueError('memory witness did not replay')
                witness={'confirmed':True,'input_bits':vector,'initial_region_bytes':decode(sum((v<<(8*(total-i-1))) for i,v in enumerate(vector[:total])))['region_bytes'],'scalar_input_bits':vector[total:],'c_observation':observed[0],'rust_observation':observed[1],'difference_kind':'memory' if observed[0]['region_bytes']!=observed[1]['region_bytes'] else 'return'}
        replay_query(directory/'query.smt2',spec['timeout_ms'],proof['solver_result']);replay_query(directory/'memory-safety.smt2',spec['timeout_ms'],'unsat')
        result.update(native_validation={'vectors':len(cases),'unique_vectors':len(set(map(tuple,cases))),'all_agree':True,'final_memory_compared':True,'canaries_intact':True},query_replay={'matches':True,'result':proof['solver_result'],'memory_safety':'unsat'})
        if proof['status']=='PROVED_SCOPED':result['status']='PROVED_SCOPED'
        elif witness:result.update(status='DIFFERENT',counterexample=witness)
        else:result['reason']='unconfirmed memory difference'
    except Exception as exc:result.update(status='UNKNOWN',reason=type(exc).__name__+': '+str(exc))
    _write(directory/'worker-result.json',result)

if __name__=='__main__':run(sys.argv[-1])
