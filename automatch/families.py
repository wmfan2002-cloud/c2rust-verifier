"""Propose shared views by effect, shape and data flow. No proposal is a theorem."""
import collections,re,hashlib,json
from .extract import _mask_trivia
from .adaptive import role_conflict

def signature(fn):
    body=_mask_trivia(fn['body'])
    calls=set(fn.get('callees',()))
    types=[p['type'] for p in fn['params']]
    refs=sum('*' in t or '&' in t for t in types)
    arity=len(types)
    return dict(arity=arity,references=refs,recursive=fn['name'] in calls,
        fields=sorted(set(re.findall(r'(?:->|\.)([A-Za-z_]\w*)',body))),
        reads_indices='[' in body,loops=len(re.findall(r'\b(?:for|while|loop)\b',body)),
        indirect=bool(re.search(r'\(\s*\*',str(types))),allocates=bool(calls&{'malloc','realloc','calloc','strdup'}),
        releases='free' in calls,strings=bool(calls&{'strlen','strtol','strncmp','strchr','strcmp'}),
        stores=bool(re.search(r'(?:->\w+|\[[^\]]+\]|\*\w+)\s*(?:[-+]=|=(?!=)|\+\+|--)',body)),
        decision=len(re.findall(r'\b(?:if|match|switch)\b',body)))
def structural_class(fn):
    s=signature(fn)
    kind=('recursive_fold' if s['recursive'] and s['indirect'] else 'recursive_region' if s['recursive'] else
          'allocation' if s['allocates'] else 'release' if s['releases'] else
          'text' if s['strings'] else 'scan' if s['loops'] and s['reads_indices'] else
          'record_effect' if s['stores'] else 'record_read' if s['fields'] else
          'predicate' if s['decision'] else 'forwarding')
    return kind+'/'+'/'.join(str(int(s[x])) for x in ('arity','references','reads_indices','stores','indirect'))

def families(c,r):
    a,b=([p['type'] for p in f['params']] for f in (c,r))
    cb,rb=(re.sub(r'\s+','',_mask_trivia(f['body'])) for f in (c,r))
    if role_conflict(c['name'],r['name']):return
    cr,rr=c['return_type'],r['return_type']
    if cr=='int' and rr in ('i32','bool') and not r.get('receiver') and len(a) in (2,3) and len(b)==len(a):
        if a[:2]==['char *']*2 and b[:2]==['Option<&str>']*2 and 'strtol(' in cb and '.split(' in rb:
            yield 'token_order'
        if a[0]==a[1] and re.fullmatch(r'\w+',a[0]) and a[0] not in ('int','long','char','size_t'):
            if re.fullmatch(r'\{return\w+\(\w+\.\w+,\w+\.\w+\);\}',cb) and b==['Option<&str>']*2 and '.split(' in rb:
                yield 'project_order'
            if (b[0]==b[1] and re.fullmatch(r'&\w+',b[0]) and
                ((len(a)==2 and ('return' in cb and '(' in rb and
                 ('!=' in cb or '==' in cb or '<=' in cb or '>=' in cb or re.fullmatch(r'\{return\w+\(\w+,\w+\);\}',cb))))
                 or (a[2:]==['const char *'] and b[2:]==['&str'] and '.as_bytes()' in rb))):
                # Defer purely scalar, closed operations to the existing state checker.
                pred=re.fullmatch(r'\{return\w+\(\w+,\w+\)([!<>=]+-?\d+);\}',cb)
                if pred and rr=='bool' and rb.endswith(')'+pred[1]+'}'):
                    yield 'record_decision'
                elif len(a)==3 and rr=='bool' and 'match' in rb:
                    yield 'record_decision'
                elif not pred and rr=='i32' and 'if' in cb and b[0]!='&str' and re.search(r'return\w+\(\w+,\w+\);',cb) and ('::' in rb or 'as_deref' in rb):
                    yield 'record_decision'
    if (cr in ('bool','_Bool') and rr=='bool' and any('(*' in t for t in a) and
        c['name'] in c['callees'] and any(q.split('::')[-1]==r['name'] for q in r['callees']) and '->' in cb and '.len()' in rb and
        'for' in rb and ('while' in cb or 'for' in cb)):
        if len(a)==4 and len(b)==2 and ('--' in cb)==('.rev()' in rb):
            yield 'tree_fold'
    if cr=='int' and rr=='bool' and len(a)==1 and not b and 'isdigit(' in cb and 'is_ascii_digit' in rb:
        yield 'digit_scan'

    if cr=='void' and (r.get('receiver') or {}).get('type')=='&mut self' and rr=='()':
        if len(a)==2 and a[1]=='size_t' and b==['usize'] and 'realloc(' in cb and '.push(' in rb and '++' in cb:
            yield 'vector_append'
        if len(a)==1 and not b and 'qsort(' in cb and '.sort_unstable' in rb:
            yield 'sort_region'
        if len(a)==1 and not b and any('to'+x+'(' in cb and '.to_ascii_'+x+'case(' in rb for x in ('upper','lower')):
            yield 'map_ascii'
    if (cr=='void' and rr=='Result<()>' and a[:1]==['char *'] and a[2:]==['uint32_t']*3 and b==['&mut [u8]','u32'] and
        '.max(' in rb and '.min(' in rb and '->' in cb and 'for' in cb and (('tolower' in cb)==('to_ascii_lowercase' in rb))):
        yield 'clip_intervals'
    if (cr=='int' and rr=='i32' and a==['char *','int']*2 and b==['&[u8]','&mut [u8]'] and 'memcpy(' in cb and 'copy_from_slice' in rb
        and 'strlen(' in cb and 'while' in rb):
        yield 'byte_decode'
    if (cr=='size_t' and rr=='(usize, bool)' and len(a)==4 and a[-1]=='bool *' and len(b)==3
        and '>>1' in cb and '.binary_search_by(' in rb):
        yield 'ordered_slot'
    if (cr=='const void *' and rr=='Option<&T>' and len(a)==2 and a[-1]=='const void *' and b==['&T']
        and 'loop{' in rb and re.fullmatch(r'\{return\w+\(\w+,\w+,NULL\);\}',cb) and (r.get('receiver') or {}).get('type')=='&self'):
        yield 'ordered_borrow'
    if (cr in ('bool','_Bool') and rr=='bool' and len(a)==1 and not b and (r.get('receiver') or {}).get('type')=='&mut self'
        and '++' in cb and cb.count('=false;')>=2 and '.clear()' in rb and '.push(' in rb and ('--' in cb)==('.saturating_sub(1)' in rb)):
        yield 'extreme_cursor'
    if (cr in ('bool','_Bool') and rr=='bool' and len(a)==4 and b==['Option<&T>','F']
        and a[1:]==['const void *','bool (*)(const void *, void *)','void *'] and 'NULL' in cb and 'match' in rb):
        yield 'range_visit'
    if (cr=='int' and rr=='Option<String>' and a==['char *'] and b==['&str'] and '--' in cb and 'strlen(' in cb
        and ('.filter(' in rb or re.fullmatch(r'\{\w+::\w+\(\w+\)\}',rb))):
        yield 'text_filter'
    if (cr=='void' and rr.startswith('Result<(), ') and len(a)==3 and a[1].startswith('const struct ')
        and b[:1]==['usize'] and len(b)==2 and b[1].startswith('&mut ') and (r.get('receiver') or {}).get('type')=='&self'
        and c['name'] in c['callees'] and 'self.'+r['name']+'(' in rb and 'ifletSome(' in rb and '->' in cb):
        yield 'arena_collect'
    if (cr=='char *' and a==['const unsigned char *','size_t'] and b==['&[u8]'] and rr=='String'
        and '.chunks(' in rb and '.push(' in rb and 'while(' in cb and '>>' in cb):
        yield 'packed_output'
    if (cr=='void' and rr=='()' and len(a)==2 and a[1]=='int' and len(b)==2 and b[0].startswith('&mut ') and b[1]=='usize'
        and 'for(' in cb and 'while' in rb and '.clone()' in rb and '->' in cb and '[0]' not in cb):
        yield 'rotate_slice'
    if cr=='void' and rr=='()' and len(a) in (2,3) and len(b)==len(a) and len(set(a))==1 and a[0].startswith('struct ') and b[-1].startswith('&mut ') and all(x==b[0] for x in b[:-1]) and b[0].startswith('&') and not b[0].startswith('&mut '):
        if len(a)==3 and cb.count('for(')>=2 and '>>' in rb and rb.count('..')>=2 and 'asu64' in rb:
            yield 'word_product'
        if len(a)==3 and 'while(' in cb and 'while!' in rb and rb.count('.clone()')>=2:
            yield 'word_repeat'
        if len(a)==2 and 'while(' in cb and 'while' in rb and rb.count('.clone()')>=3:
            yield 'word_bisection'
    if (cr in ('bool','_Bool') and a[0:1]==['const char *'] and len(a)==2 and a[1].startswith('struct ')
        and rr=='Option<(usize, usize)>' and len(b)==2 and b[1]=='&str' and '.into_iter()' in rb and
        (('.last()' in rb and 'while(' in cb) or ('.next()' in rb and 'while(' not in cb and 'size_t' in cb))):
        yield 'segment_view'
    if a==['const unsigned char *'] and b==['&[u8]'] and cr=='unsigned int' and rr in ('u16','u32') and '<<' in cb and '<<' in rb:
        yield 'word_load'
    if (cr=='void' and rr=='Result<()>' and a==['char *','uint8_t *','uint32_t','int'] and
        b==['&mut [u8]','&[u8]','usize','u8'] and '>>=' in cb and '>>=' in rb and 'while' in rb):
        yield 'packed_lanes'
    recv=(r.get('receiver') or {}).get('type')
    if a and a[0].startswith('struct ') and a[0].endswith(' *'):
        if (len(a)==2 and a[1]=='unsigned long *' and cr=='int' and rr=='Option<usize>' and not b
            and recv=='&mut self' and '<<' in cb and 'loop{' in rb and '<<' in rb and '?' in rb):
            yield 'prefix_fold'
        if len(a)==2 and a[1]=='int' and b==['i32'] and recv=='&mut self':
            if cr=='void' and rr=='()' and 'while' in rb and '<<' in cb:yield 'bit_refill'
            if cr=='unsigned int' and rr=='u32':
                if '>>=' in cb and '>>' in rb:yield 'bit_take'
                elif cb.count('(')==2 and rb.count('self.')==2:yield 'bit_request'
        if cr=='int' and rr=='i32' and not recv and b and b[0].startswith('&mut '):
            if (len(a)==len(b)==3 and a[1]==a[2] and b[1]==b[2] and b[1].startswith('&') and not b[1].startswith('&mut ')
                and 'for(;;)' in cb and 'loop{' in rb and '->' in cb and 'asusize' in rb):
                yield 'prefix_copy'
            if (len(a)==1 and len(b)==3 and b[1]==b[2] and b[1].startswith('&mut ') and 'return' in cb
                and cb.count('(')==rb.count('(')==2 and '&' in cb):
                yield 'initialized_copy'
            if len(a)==len(b)==1 and 'while' in cb and 'for' in rb and '~' in cb and '.len()' in rb:
                yield 'framed_copy'
            if len(a)==len(b)==2 and a[1].startswith('const struct ') and 'for' in cb and 'loop{' in rb and '<<' not in cb and 'break' in rb:
                yield 'prefix_lookup'
            if a[1:]==['const unsigned char *','unsigned int'] and b[1:]==['&[u8]','usize'] and cb.count('for(')>=3 and rb.count('for')>=3:
                yield 'histogram_scatter'

def proposals(c,r):
    return [dict(kind='relational_family',form=k) for k in families(c,r)]

def cluster(items):
    groups=collections.defaultdict(list)
    for f in items:groups[structural_class(f)].append(f['id'])
    return {k:sorted(v) for k,v in sorted(groups.items())}


def routes(c,pool,context):
    """Retain independently admissible structural hypotheses outside the
    name-score shortlist. Preserve the retrieval scores and explicit limits.
    Returns one best trial per shape before secondary alternatives.
    """
    from .correspondence import identity
    groups=collections.defaultdict(list)
    for pos,r in enumerate(pool):
        rid=identity(r)
        for mapping in proposals(c,r):
            groups[mapping['form']].append((rid,mapping,r['name'],pos))
    def order(item):
        rid,m,name,pos=item
        return (name!=c['name'],-context.get(rid,0),pos)
    layered=[]
    for group in groups.values():
        for i,item in enumerate(sorted(group,key=order)):
            layered.append((i,order(item),item[:2]))
    return [v for _,_,v in sorted(layered,key=lambda e:e[:2])]

