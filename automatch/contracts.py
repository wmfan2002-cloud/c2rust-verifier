"""Explicit observation contracts; unsupported clauses never silently disappear."""
import copy
import hashlib
import json

PURE = {'schema_version': 1, 'inputs': 'all_c_defined', 'observations': ['return'],
        'memory': {'policy': 'no_observable_access'}, 'termination': 'acyclic_compiled_body'}

def validate(value=None, loop_bound=16):
    if value is None:
        if type(loop_bound)!=int or not 1<=loop_bound<=64:raise ValueError('invalid scalar loop bound')
        value={**copy.deepcopy(PURE),'schema_version':3,'termination':{'policy':'bounded_compiled_execution','block_repeat_bound':loop_bound}}
    value=copy.deepcopy(value)
    if not isinstance(value,dict) or set(value)!=set(PURE) or value.get('observations')!=['return'] or value.get('memory')!=PURE['memory']:
        raise ValueError('unsupported contract: expected scalar return with no observable memory access')
    version=value.get('schema_version');termination=value.get('termination')
    if version in [1,2]:
        if termination!=PURE['termination']:raise ValueError('unsupported legacy termination contract')
    elif version==3:
        if not isinstance(termination,dict) or set(termination)!={'policy','block_repeat_bound'} or termination['policy']!='bounded_compiled_execution' or type(termination['block_repeat_bound'])!=int or not 1<=termination['block_repeat_bound']<=64:raise ValueError('invalid bounded scalar execution contract')
    else:raise ValueError('unsupported scalar contract version')
    inputs=value['inputs']
    if inputs!='all_c_defined':
        if version==1 or not isinstance(inputs,dict) or set(inputs)!={'policy','ranges'} or inputs['policy']!='integer_ranges' or not isinstance(inputs['ranges'],list) or not inputs['ranges']:
            raise ValueError('unsupported contract input policy')
        seen=set()
        for item in inputs['ranges']:
            if not isinstance(item,dict) or set(item)!={'arg_index','min','max'} or any(type(x)!=int for x in item.values()):raise ValueError('invalid integer range clause')
            if item['arg_index']<0 or item['arg_index'] in seen or item['min']>item['max']:raise ValueError('invalid/empty/duplicate integer range')
            seen.add(item['arg_index'])
    elif version==2:raise ValueError('version 2 scalar contract requires integer ranges')
    return {**value,'sha256':hashlib.sha256(json.dumps(value,sort_keys=True).encode()).hexdigest(),
            'enforcement':'all declared inputs satisfy executed-operation safety and recorded termination; stack effects are internal'}

def bind_ranges(contract,types):
    inputs=contract['inputs']
    if inputs=='all_c_defined':return []
    ranges=inputs['ranges']
    for r in ranges:
        i=r['arg_index']
        if i>=len(types) or not __import__('re').fullmatch(r'[iu](8|16|32|64)',types[i]):raise ValueError('range requires an existing integer parameter')
        ty=types[i];width=int(ty[1:]);lo=-(1<<(width-1)) if ty[0]=='i' else 0;hi=(1<<(width-1 if ty[0]=='i' else width))-1
        if not lo<=r['min']<=r['max']<=hi:raise ValueError('range exceeds declared integer type')
    return ranges
