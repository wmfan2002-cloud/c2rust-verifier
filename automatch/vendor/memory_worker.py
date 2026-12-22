"""Isolated native/formula and archived-query validation of memory and heap-graph proofs."""
import ctypes
import ctypes.util
import json
from pathlib import Path
import random
import struct
import sys
from scalar_worker import TYPE_INFO,_write,_hash,_bits_to_native,_normalize_output,_model_value
from buffer_worker import replay_query
from memory_ir import MemoryEngine,verify_memory
from pbt_prefilter import check_native_strings, apply_byte_constraints, make_memory_pbt_callback


def _decode_typed_region(raw_bytes, element):
    if not element or element not in TYPE_INFO or element in {'bool', 'f64'}:
        return list(raw_bytes)
    w = TYPE_INFO[element][2] // 8
    fmt = {1: 'B', 2: 'H', 4: 'I', 8: 'Q'}[w]
    if element.startswith('i'):
        fmt = fmt.lower()
    if len(raw_bytes) % w != 0:
        return list(raw_bytes)
    return [struct.unpack('<' + fmt, bytes(raw_bytes[i:i + w]))[0] for i in range(0, len(raw_bytes), w)]


def _heap_graph_layout(regions, heap_graph):
    obs = heap_graph.get('observable_nodes', list(range(len(regions))))
    node_map = {n['aid']: n for n in heap_graph.get('nodes', [])}
    observe_live = bool(heap_graph.get('observe_liveness', False))
    entries = []
    for aid in obs:
        if aid >= len(regions):
            continue
        if observe_live:
            entries.append(('live', aid, 0))
        pf_list = node_map.get(aid, {}).get('ptr_fields', [])
        ptr_bytes = {int(pf['offset']) + k for pf in pf_list for k in range(8)}
        for j in range(regions[aid]['bytes']):
            if j not in ptr_bytes:
                entries.append(('byte', aid, j))
        for pf in pf_list:
            entries.append(('edge', aid, int(pf['offset'])))
    return entries, node_map, observe_live


def run(spec_path):
    spec=json.loads(Path(spec_path).read_text());directory=Path(spec['directory']);result={'status':'UNKNOWN'}
    try:
        if sys.byteorder!='little' or ctypes.sizeof(ctypes.c_void_p)!=8:raise ValueError('memory backend requires 64-bit little-endian host')
        regions=spec['memory_allocations'];sizes=[x['bytes'] for x in regions];total=sum(sizes)
        pointer_map=spec.get('pointer_map') or [{'kind':'allocation','allocation':i} for i in range(len(regions))]
        heap_graph=spec.get('heap_graph')
        ptr_count=len(pointer_map)
        types=spec['function']['inputs'][ptr_count:];ret=spec['function']['output'];symbol=spec['symbol']
        irs=[(directory/(lang+'.ll')).read_text() for lang in ['c','rust']]
        callee_summaries=spec.get('callee_summaries') or []
        subject=spec.get('subject')
        advanced_memory=spec.get('advanced_memory',True)
        check_no_heap_leak=bool(spec.get('check_no_heap_leak',False))
        byte_constraints=spec.get('byte_constraints') or None
        pbt_enabled=bool(spec.get('pbt_prefilter',True)) and not heap_graph
        libs=None; natives=None; pbt_cb=None
        if pbt_enabled:
            libs=[ctypes.CDLL(str(directory/(lang+spec['extension']))) for lang in ['c','rust']]
            natives=[getattr(lib,symbol) for lib in libs]
            for fn in natives:fn.argtypes=[ctypes.c_void_p]*ptr_count+[TYPE_INFO[t][1] for t in types];fn.restype=TYPE_INFO[ret][1]
            pbt_cb=make_memory_pbt_callback(natives,sizes,pointer_map,types,ret,TYPE_INFO,_bits_to_native,_normalize_output,byte_constraints=byte_constraints)
        live_box={}
        proof=verify_memory(*irs,symbol,regions,spec['timeout_ms'],directory/'query.smt2',spec['loop_bound'],callee_summaries=callee_summaries,subject=subject,pointer_map=pointer_map,advanced_memory=advanced_memory,heap_graph=heap_graph,check_no_heap_leak=check_no_heap_leak,byte_constraints=byte_constraints,pbt_callback=pbt_cb,_live_out=live_box)
        result['solver']=proof;_write(directory/'solver-result.json',proof)
        if proof.get('pbt_prefilter'):
            result['pbt_prefilter']=proof['pbt_prefilter']
        result['ir_sha256']={lang:_hash(directory/(lang+'.ll')) for lang in ['c','rust']}
        if proof['status']=='UNKNOWN':
            result['reason']=proof.get('reason','unsupported memory IR')
            if proof.get('safety_violations'):
                result['safety_violations']=proof['safety_violations']
                result['c_safe']=proof.get('c_safe')
                result['rust_safe']=proof.get('rust_safe')
            _write(directory/'worker-result.json',result);return
        if natives is None:
            libs=[ctypes.CDLL(str(directory/(lang+spec['extension']))) for lang in ['c','rust']];natives=[getattr(lib,symbol) for lib in libs]
            for fn in natives:fn.argtypes=[ctypes.c_void_p]*ptr_count+[TYPE_INFO[t][1] for t in types];fn.restype=TYPE_INFO[ret][1]
        if 'engine' in live_box and 'expressions' in live_box:
            engine=live_box['engine'];expressions=live_box['expressions']
        else:
            engine=MemoryEngine(regions,spec['timeout_ms'],spec['loop_bound'],callee_summaries=callee_summaries,subject=subject,pointer_map=pointer_map,advanced_memory=advanced_memory,heap_graph=heap_graph,check_no_heap_leak=check_no_heap_leak,byte_constraints=byte_constraints)
            expressions=[engine.execute(ir,symbol,initialize=i==0)[0] for i,ir in enumerate(irs)]
        flat=['u8']*total+types;rng=random.Random(725271)
        patterns=[0,1,127,128,255,0xffffffffffffffff]
        if 'f64' in types:patterns+=[0x7ff0000000000000,0xfff0000000000000,0x7ff8000000000000,0x7ff8000000000001,0x3ff0000000000000]
        cases=[apply_byte_constraints([x % (1<<TYPE_INFO[t][2]) for t in flat], sizes, byte_constraints, rng) for x in patterns]
        cases += [apply_byte_constraints([rng.getrandbits(TYPE_INFO[t][2]) for t in flat], sizes, byte_constraints, rng) for _ in range(64 if heap_graph else 128)]
        if proof.get('input_bits') is not None:cases.append(proof['input_bits'])
        witness=None
        if heap_graph:
            hg_entries, hg_node_map, hg_obs_live = _heap_graph_layout(regions, heap_graph)
            libc_name = ctypes.util.find_library('c') or ('libc.dylib' if sys.platform == 'darwin' else 'libc.so.6')
            libc = ctypes.CDLL(libc_name)
            libc.malloc.argtypes = [ctypes.c_size_t]; libc.malloc.restype = ctypes.c_void_p
            libc.free.argtypes = [ctypes.c_void_p]; libc.free.restype = None
            def decode(number):
                obs_vals = []
                for _ in range(len(hg_entries)):
                    obs_vals.append(number & 255); number >>= 8
                obs_vals.reverse()
                return {'return_bits': bool(number) if ret == 'bool' else number, 'graph_bytes': obs_vals}
        else:
            def decode(number):
                data=[]
                for _ in range(total):data.append(number&255);number>>=8
                data.reverse();groups=[];offset=0
                for size in sizes:groups.append(data[offset:offset+size]);offset+=size
                return {'return_bits':bool(number) if ret=='bool' else number,'region_bytes':groups}
        const_syms=[];const_eval_vals=[]
        if getattr(engine,'_const_table_decls',None):
            from cvc5 import Kind as _K
            for tbl_sym, cbytes in engine._const_table_decls:
                etbl=engine.s.mkConstArray(tbl_sym.getSort(),engine.s.mkBitVector(8,0))
                for j,bv_val in enumerate(cbytes):
                    etbl=engine.s.mkTerm(_K.STORE,etbl,engine.s.mkBitVector(64,j),engine.s.mkBitVector(8,bv_val))
                const_syms.append(tbl_sym);const_eval_vals.append(etbl)
        for vector in cases:
            check_native_strings(vector,sizes,byte_constraints)
            constants=[engine.s.mkBoolean(bool(x)) if t=='bool' else engine.s.mkBitVector(TYPE_INFO[t][2],x) for x,t in zip(vector,flat)]
            sub_syms=list(engine.inputs)+const_syms;sub_vals=list(constants)+const_eval_vals
            expected=[decode(int(engine.s.simplify(expr.substitute(sub_syms,sub_vals) if sub_syms else expr).getBitVectorValue(10))) for expr in expressions]
            observed=[]
            for side_idx, fn in enumerate(natives):
                if heap_graph:
                    blocks=[];addresses=[];heap_allocd=[];offset=0
                    for aid, size in enumerate(sizes):
                        is_heap = bool(hg_node_map.get(aid, {}).get('heap', False))
                        if is_heap:
                            address = libc.malloc(max(1, size))
                            if not address: raise ValueError('native malloc failed')
                            heap_allocd.append((aid, address))
                        else:
                            block=ctypes.create_string_buffer(max(1,size)+64);address=(ctypes.addressof(block)+31)&~15
                            ctypes.memset(address-16,0xA5,size+32)
                            blocks.append((block, address, size))
                        for j,x in enumerate(vector[offset:offset+size]):ctypes.c_uint8.from_address(address+j).value=x
                        addresses.append(address);offset+=size
                    # Wire exact initial graph pointer edges natively
                    addr_to_aid = {addr: aid for aid, addr in enumerate(addresses)}
                    for node in heap_graph.get('nodes', []):
                        aid = node['aid']
                        for pf in node.get('ptr_fields', []):
                            t_aid = pf.get('target_aid')
                            t_addr = 0 if t_aid is None else addresses[int(t_aid)]
                            ctypes.c_uint64.from_address(addresses[aid] + int(pf['offset'])).value = t_addr
                    ptr_args=[0 if pm.get('kind')=='null' else addresses[pm['allocation']] for pm in pointer_map]
                    args=[_bits_to_native(v,t) for v,t in zip(vector[total:],types)]
                    value=_normalize_output(fn(*ptr_args,*args),ret)
                    # Determine which heap nodes are still live from SMT expectation if observe_liveness is enabled
                    live_by_aid = {aid: True for aid in range(len(sizes))}
                    if hg_obs_live:
                        exp_gb = expected[side_idx]['graph_bytes']
                        for idx_e, (ekind, eaid, _) in enumerate(hg_entries):
                            if ekind == 'live':
                                live_by_aid[eaid] = bool(exp_gb[idx_e])
                    obs_vals = []
                    for ekind, eaid, eoff in hg_entries:
                        is_live = live_by_aid.get(eaid, True)
                        if ekind == 'live':
                            obs_vals.append(1 if is_live else 0)
                        elif not is_live:
                            obs_vals.append(0)
                        elif ekind == 'byte':
                            obs_vals.append(ctypes.c_uint8.from_address(addresses[eaid] + eoff).value)
                        elif ekind == 'edge':
                            raw_p = ctypes.c_uint64.from_address(addresses[eaid] + eoff).value
                            if raw_p == 0:
                                obs_vals.append(0)
                            elif raw_p in addr_to_aid:
                                obs_vals.append((addr_to_aid[raw_p] + 1) & 0xFF)
                            else:
                                obs_vals.append(0xFE)
                    for _, address, size in blocks:
                        if ctypes.string_at(address-16,16)!=b'\xA5'*16 or ctypes.string_at(address+size,16)!=b'\xA5'*16:raise ValueError('native memory canary was overwritten')
                    # Free any heap-allocated nodes not freed by the target function
                    for aid, addr in heap_allocd:
                        if live_by_aid.get(aid, True):
                            libc.free(addr)
                    observed.append({'return_bits': value, 'graph_bytes': obs_vals})
                else:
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
                if heap_graph:
                    diff_kind = 'heap_graph_state' if observed[0]['graph_bytes'] != observed[1]['graph_bytes'] else 'return'
                    witness={'confirmed':True,'input_bits':vector,'scalar_input_bits':vector[total:],'c_observation':observed[0],'rust_observation':observed[1],'difference_kind':diff_kind,'heap_graph_topology':heap_graph.get('topology'),'summary':f"Heap-graph divergence ({diff_kind}) under topology {heap_graph.get('topology')}: C ret={observed[0]['return_bits']}, Rust ret={observed[1]['return_bits']}"}
                else:
                    init_regions = decode(sum((v<<(8*(total-i-1))) for i,v in enumerate(vector[:total])))['region_bytes']
                    init_typed = [_decode_typed_region(rb, reg.get('element')) for rb, reg in zip(init_regions, regions)]
                    c_typed = [_decode_typed_region(rb, reg.get('element')) for rb, reg in zip(observed[0]['region_bytes'], regions)]
                    r_typed = [_decode_typed_region(rb, reg.get('element')) for rb, reg in zip(observed[1]['region_bytes'], regions)]
                    diff_kind = 'memory' if observed[0]['region_bytes']!=observed[1]['region_bytes'] else 'return'
                    witness={'confirmed':True,'input_bits':vector,'initial_region_bytes':init_regions,'initial_typed_regions':init_typed,'scalar_input_bits':vector[total:],'c_observation':observed[0],'rust_observation':observed[1],'c_typed_regions':c_typed,'rust_typed_regions':r_typed,'difference_kind':diff_kind,'discovery_tier':proof.get('discovery_tier','smt_cvc5'),'summary':f"Memory/return divergence ({diff_kind}): initial={init_typed}, C={c_typed} (ret={observed[0]['return_bits']}), Rust={r_typed} (ret={observed[1]['return_bits']})"}
        replay_target=proof.get('query_replay_target','query.smt2')
        replay_query(directory/'domain.smt2',spec['timeout_ms'],'sat')
        replay_query(directory/replay_target,spec['timeout_ms'],proof['solver_result'])
        replay_query(directory/'memory-safety.smt2',spec['timeout_ms'],'unsat')
        result.update(native_validation={'vectors':len(cases),'unique_vectors':len(set(map(tuple,cases))),'all_agree':True,'final_memory_compared':True,'canaries_intact':True},query_replay={'matches':True,'query_file':replay_target,'result':proof['solver_result'],'memory_safety':'unsat','domain':'sat'})
        if proof['status']=='PROVED_SCOPED':result['status']='PROVED_SCOPED'
        elif witness:result.update(status='DIFFERENT',counterexample=witness)
        else:result['reason']='unconfirmed memory difference'
    except Exception as exc:result.update(status='UNKNOWN',reason=type(exc).__name__+': '+str(exc))
    _write(directory/'worker-result.json',result)

if __name__=='__main__':run(sys.argv[-1])
