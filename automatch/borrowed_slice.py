"""Infer caller-owned optional text spans and preserve their position.

The result code is injective in (presence, offset, observed length). Comparing
bytes alone loses which occurrence of a repeated substring was returned.
Distinct invalid-result tags prevent invalid results from comparing equal.
"""
import re
from .extract import _mask_trivia


def recognizes(c, r):
    if ([p['type'] for p in c['params']] != ['const char *', 'const char **', 'size_t *']
            or c['return_type'] != 'void' or len(r['params']) != 2):
        return False
    inp = re.fullmatch(r"&('\w+ )?str", r['params'][1]['type'])
    if not inp or r['return_type'] != 'Option<' + inp[0] + '>':
        return False
    _, pointer, length = [p['name'] for p in c['params']]
    body = _mask_trivia(c['body'])
    return all(re.search(r'\*\s*'+re.escape(k)+r'\s*=(?!=)',body) for k in (pointer,length))


def specialize(c, relation):
    length = re.escape(c['params'][2]['name'])
    optional = bool(re.search(r'\bif\s*\(\s*'+length+r'\s*(?:!=\s*(?:NULL|0))?\s*\)',
                              _mask_trivia(c['body'])))
    relation.update(optional_length=optional)
    relation['domain'] += (' One writable pointer output and a disjoint size_t output'
                           + (' or NULL' if optional else '') + '.')
    relation['observations'] = (
        'Presence, exact offset within the input and length when requested, '
        'zero length on absence, entire input including terminator, unchanged context.')
    return relation


def cases(rel):
    return [dict(label=f'state_{i}_length_{n}_out_{int(has_len)}',state=s,n=n,has_len=has_len)
            for i,s in enumerate(rel['states']) for n in range(rel['max_length']+1)
            for has_len in ((True,False) if rel['optional_length'] else (True,))]


def encode(c, t):
    n, observe = t['n'], t['has_len']
    if not 0 <= n < 255:
        raise ValueError('returned-slice position outside encoding range')
    # Equal means aliasing the actual byte, including its NUL terminator.
    # Neither adapter subtracts pointers from possibly unrelated objects.
    ca = ['const char *base=(const char *)a;',
          f'const char *part=base+{n+1};', 'size_t len=SIZE_MAX;',
          f'{c["name"]}(base,&part,{"&len" if observe else "NULL"});',
          'uint64_t ans=UINT64_MAX;',
          'if (!part) {ans=' + ('(len==0 ? 0 : UINT64_MAX)' if observe else '0') + ';}']
    ra = ['let ans: u64 = match ans {', 'None => 0,', 'Some(part) => {',
          'let mut code = u64::MAX-1;']
    for i in range(n+1):
        tag = (i + 1) * 256
        guard = f' && len<={n-i}' if observe else ''
        ca.append(f'else if (part==base+{i}{guard}) ans={tag}' + ('+len;' if observe else ';'))
        ra.append(f'if part.as_ptr()==text.as_ptr().wrapping_add({i}) && part.len()<={n-i} '
                  + '{ code=' + str(tag) + ('+part.len() as u64;' if observe else ';') + ' }')
    ra.append('code } };')
    return '\n    '.join(ca), '\n    '.join(ra)
