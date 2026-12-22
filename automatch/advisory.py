"""Finite advisory vocabulary. Model text never enters the SMT parser or a compiler."""
import json
from hashlib import sha256

VOCAB={
 'scan':{'contract':['full_frame','return_only'],'mapping':['same_slot','shifted_slot'],
         'invariants':['paired','positive','before_end','at_first','in_bounds','always_empty','after_first'],
         'lemmas':['cursor_progress','unchanged_rank']},
 'descent':{'contract':['full_frame','return_only'],'mapping':['same_path','equal_data_only'],
            'invariants':['paired','nonnegative','same_root','leaf_only','nonempty_only'],
            'lemmas':['height_decreases','unchanged_rank']}}
PROMPT="""Suggest sufficient relational contracts, mappings, loop invariants and progress lemmas.
No source code or concrete examples. Two obligations:
scan: immutable paired records, equal occupied length n. Each loop head after the first iteration has two cursors, each advanced by one until exit. 'positive' means both >0. 'before_end' means both <n. Observations include presence, exact logical index and unchanged reachable state.
descent: two disjoint well-formed corresponding finite trees, equal nonnegative height at paired nodes. Both follow the same logical child or return the same slot. A child has strictly smaller height. Observe logical path and the entire immutable frame.
Return strict JSON with just scan and descent. Each has contract, mapping, invariants, lemmas. Every field is an array of selected IDs from the vocabulary, choose exactly one mapping and contract, nonempty lists of invariants and lemmas. No prose. Vocabulary follows.
"""+json.dumps(VOCAB,sort_keys=True)


def validate_shape(raw):
    if type(raw)!=dict or set(raw)!=set(VOCAB):raise ValueError('unknown obligation')
    for kind,rules in VOCAB.items():
        terms=raw[kind]
        if type(terms)!=dict or set(terms)!=set(rules):raise ValueError('missing advisory field')
        for category,allowed in rules.items():
            items=terms[category]
            if (type(items)!=list or not 1<=len(items)<=len(allowed)
                    or any(type(x)!=str or x not in allowed for x in items)
                    or len(set(items))!=len(items)
                    or category in ('mapping','contract') and len(items)!=1):
                raise ValueError('invalid advisory selection')
    return raw


def suggest(client,model):
    raw=client.json([{'role':'user','content':PROMPT}],task='contract',model=model,effort='none')
    return dict(model=model,prompt_sha256=sha256(PROMPT.encode()).hexdigest(),
                proposals=validate_shape(raw),formal_evidence=False)

