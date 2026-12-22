"""Isolated SMT, safety-query replay and native replay for finite byte buffers."""
import ctypes
import json
from pathlib import Path
import random
import sys
from scalar_worker import TYPE_INFO,_write,_hash,_bits_to_native,_normalize_output,_model_value
from buffer_ir import BufferEngine,verify_buffer
import cvc5

def replay_query(path,timeout,expected):
    solver=cvc5.Solver();solver.setOption('tlimit-per',str(timeout));parser=cvc5.InputParser(solver)
    parser.setFileInput(cvc5.InputLanguage.SMT_LIB_2_6,str(path));answers=[]
    while not (command:=parser.nextCommand()).isNull():
        answer=command.invoke(solver,parser.getSymbolManager()).strip()
        if answer:answers.append(answer)
    if answers!=[expected]:
        if answers==['unknown']:raise ValueError('inconclusive solver replay for '+path.name)
        raise ValueError('archived query replay disagrees for '+path.name+': '+repr(answers))

def run(spec_path):
    spec=json.loads(Path(spec_path).read_text());directory=Path(spec['directory']);result={'status':'UNKNOWN'}
    try:
        if sys.byteorder!='little' or ctypes.sizeof(ctypes.c_void_p)!=8:raise ValueError('buffer backend requires a 64-bit little-endian host')
        length=spec['buffer_length'];types=spec['function']['inputs'][1:];ret=spec['function']['output'];symbol=spec['symbol']
        irs=[(directory/(lang+'.ll')).read_text() for lang in ['c','rust']]
        proof=verify_buffer(*irs,symbol,length,spec['timeout_ms'],directory/'query.smt2')
        result['solver']=proof;_write(directory/'solver-result.json',proof)
        result['ir_sha256']={lang:_hash(directory/(lang+'.ll')) for lang in ['c','rust']}
        if proof['status']=='UNKNOWN':
            result['reason']=proof.get('reason','unsupported buffer IR');_write(directory/'worker-result.json',result);return
        libs=[ctypes.CDLL(str(directory/(lang+spec['extension']))) for lang in ['c','rust']]
        natives=[getattr(lib,symbol) for lib in libs]
        for fn in natives:fn.argtypes=[ctypes.c_void_p]+[TYPE_INFO[t][1] for t in types];fn.restype=TYPE_INFO[ret][1]
        engine=BufferEngine(length,spec['timeout_ms'])
        expressions=[engine.execute(ir,symbol,initialize=i==0)[0] for i,ir in enumerate(irs)]
        flat=['u8']*length+types;rng=random.Random(725271)
        cases=[[x % (1<<TYPE_INFO[t][2]) for t in flat] for x in [0,1,127,128,255,0xffffffffffffffff]]
        cases += [[rng.getrandbits(TYPE_INFO[t][2]) for t in flat] for _ in range(128)]
        if proof.get('input_bits') is not None:cases.append(proof['input_bits'])
        witness=None
        for vector in cases:
            constants=[engine.s.mkBoolean(bool(x)) if t=='bool' else engine.s.mkBitVector(TYPE_INFO[t][2],x) for x,t in zip(vector,flat)]
            expected=[]
            for expr in expressions:
                value=engine.s.simplify(expr.substitute(engine.inputs,constants)) if constants else engine.s.simplify(expr)
                expected.append(value.getBooleanValue() if ret=='bool' else int(value.getBitVectorValue(10)))
            observed=[]
            for fn in natives:
                allocation=ctypes.create_string_buffer(max(1,length)+16)
                address=(ctypes.addressof(allocation)+15)&~15
                for i,x in enumerate(vector[:length]):ctypes.c_uint8.from_address(address+i).value=x
                args=[_bits_to_native(v,t) for v,t in zip(vector[length:],types)]
                observed.append(_normalize_output(fn(address,*args),ret))
                if [ctypes.c_uint8.from_address(address+i).value for i in range(length)]!=vector[:length]:raise ValueError('native buffer mutation violates read-only contract')
            if observed!=expected:raise ValueError('buffer native/formula validation disagrees')
            if proof['status']=='PROVED_SCOPED' and observed[0]!=observed[1]:raise ValueError('native mismatch contradicts solver')
            if proof.get('input_bits')==vector:
                if observed[0]==observed[1] or observed!=[_model_value(proof[k]) for k in ['c_result','rust_result']]:raise ValueError('buffer witness did not replay')
                witness={'confirmed':True,'input_bits':vector,'buffer_bytes':vector[:length],'scalar_input_bits':vector[length:],'c_output_bits':observed[0],'rust_output_bits':observed[1]}
        replay_query(directory/'query.smt2',spec['timeout_ms'],proof['solver_result'])
        replay_query(directory/'memory-safety.smt2',spec['timeout_ms'],'unsat')
        result.update(native_validation={'vectors':len(cases),'unique_vectors':len(set(map(tuple,cases))),'all_agree':True,'buffer_unchanged':True},
                      query_replay={'matches':True,'result':proof['solver_result'],'memory_safety':'unsat'})
        if proof['status']=='PROVED_SCOPED':result['status']='PROVED_SCOPED'
        elif witness:result.update(status='DIFFERENT',counterexample=witness)
        else:result['reason']='unconfirmed buffer difference'
    except Exception as exc:result.update(status='UNKNOWN',reason=type(exc).__name__+': '+str(exc))
    _write(directory/'worker-result.json',result)

if __name__=='__main__':run(sys.argv[-1])
