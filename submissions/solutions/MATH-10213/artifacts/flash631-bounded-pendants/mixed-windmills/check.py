"""Check ruler identities and assemble windmills with zero, one, or two occupied tips."""

from collections import Counter
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
LAYERS = ((0,1), (1,-1), (1,1), (2,-1), (2,1), (3,-1))
GAPS = ((1,0,0), (0,1,0), (0,0,1), (1,1,0), (0,1,1), (1,1,1))
RULERS = ((0,3,20,28), (0,4,19,31), (0,5,18,29), (0,6,22,32), (0,7,21,30))


def profiles(t):
    return [(d,s) for d in range(t//3+1) for s in range((t-3*d)//2+1)]


def target(n):
    return set(range(1,3*n)) | {3*n+int(n%4 in (2,3))}


def shape(rows):
    """Read attachment counts from triangle intersections and verify private vertices."""
    assert all(len(set(row)) == 3 for row in rows)
    roots = [set(row)-{0} for row in rows if 0 in row]
    root_tips = {x for row in roots for x in row}
    assert len(root_tips) == 2*len(roots)
    occupied, private = set(), set()
    for row in rows:
        if 0 in row:
            continue
        tip = set(row) & root_tips
        assert len(tip) == 1 and not tip & occupied
        leaves = set(row)-tip
        assert len(leaves) == 2 and not leaves & private
        occupied.update(tip)
        private.update(leaves)
    counts = Counter(len(row & occupied) for row in roots)
    assert len(root_tips) + len(private) == 2*len(rows)
    return counts[2], counts[1]


def bulk_forms():
    return [(j, *(sign*a for a in gap)) for j,sign in LAYERS for gap in GAPS]


def cap_forms(t, g):
    """The complement of the six closed intervals, in increasing order for m >= 30."""
    a = 4+g
    final = 3*t+int(t%4 in (2,3))
    last_bulk = 3*a-3
    assert g >= 1 and last_bulk <= 3*t and (t%4 < 2 or last_bulk < 3*t)
    forms = [(0,1), (0,2)]
    for j in range(3):
        forms.extend((2*j+1,b) for b in range(j*a+3, (j+1)*a-2))
        if j < 2:
            forms.extend((2*j+2,(j+1)*a+i) for i in range(-2,3))
    forms.extend((6,b) for b in range(last_bulk+1,3*t))
    if final > last_bulk:
        forms.append((6,final))
    assert len(forms) == 3*t
    assert all(q <= r and q*30+b < r*30+c for (q,b),(r,c) in zip(forms,forms[1:]))
    return forms


def symbolic(rows, forms):
    zero = (0,)*len(forms[0])
    marks = [zero, *forms]
    index = {v:i for i,v in enumerate(marks)}
    triples = []
    for row in rows:
        assert all(type(i) is int and 0 <= i < len(marks) for i in row)
        edges = []
        for i,j in combinations(row,2):
            diff = tuple(x-y for x,y in zip(marks[i],marks[j]))
            neg = tuple(-x for x in diff)
            assert (diff in index) != (neg in index)
            edges.append(index[diff] if diff in index else index[neg])
        triples.append(tuple(sorted(edges)))
    assert sorted(x for tri in triples for x in tri) == list(range(1,len(marks)))
    return sorted(triples)


def verify_group(t, cases, forms):
    expected = {f'{d},{s}' for d,s in profiles(t)}
    assert set(cases) == expected
    partition = None
    for key,rows in cases.items():
        assert len(rows) == t and shape(rows) == tuple(map(int,key.split(',')))
        triples = symbolic(rows,forms)
        if partition is None:
            partition = triples
        assert partition == triples
    return len(cases)


def allocation(n, d, s, groups):
    b = n-3*d-2*s
    assert b >= 0
    picks = []
    small = profiles(12)
    for _ in range(groups):
        take_d,take_s = next((i,j) for i,j in small
                             if i <= d and j <= s and 12-3*i-2*j <= b)
        picks.append(f'{take_d},{take_s}')
        d -= take_d
        s -= take_s
        b -= 12-3*take_d-2*take_s
    return [*picks,f'{d},{s}']


def literal_boundary(capacity, cap, bulk, rulers):
    L = len(rulers)
    m = 6*L
    K = 2*m+4+cap['g']
    n = 12*L+capacity
    assert sorted(y-x for row in rulers for x,y in combinations(row,2)) == list(range(3,m+3))
    all_marks = []
    for row in rulers:
        a,b,c = (y-x for x,y in zip(row,row[1:]))
        gaps = (a,b,c,a+b,b+c,a+b+c)
        all_marks.append([0, *(j*K+sign*z for j,sign in LAYERS for z in gaps)])
    all_marks.append([0, *(q*m+b for q,b in cap_forms(capacity,cap['g']))])
    assert sorted(x for marks in all_marks for x in marks[1:]) == sorted(target(n))
    baseline = None
    for d,s in profiles(n):
        picks = allocation(n,d,s,L)
        triangles = [tuple(marks[x] for x in row)
                     for cases,marks,key in zip([bulk]*L+[cap['profiles']], all_marks,picks)
                     for row in cases[key]]
        assert len(triangles) == n and shape(triangles) == (d,s)
        partition = sorted(tuple(sorted(abs(x-y) for x,y in combinations(row,2))) for row in triangles)
        if baseline is None:
            baseline = partition
        assert baseline == partition
        assert sorted(x for tri in partition for x in tri) == sorted(target(n))
    return n,len(profiles(n))


def main():
    data = json.loads((HERE/'groups.json').read_text())
    bulk, caps = data['bulk'], data['caps']
    result = {'bulk_profiles': verify_group(12,bulk,bulk_forms()), 'caps': {}, 'literal_cases': {}}
    capacities = list(map(int,caps))
    assert len(capacities) == 12 and {t%12 for t in capacities} == set(range(12))
    assert min(capacities) >= 2 and max(48+t for t in capacities) == 67
    for t,cap in caps.items():
        t = int(t)
        result['caps'][t] = verify_group(t,cap['profiles'],cap_forms(t,cap['g']))
        n,count = literal_boundary(t,cap,bulk,RULERS)
        result['literal_cases'][n] = count
    result['residue_classes'] = sorted(int(t)%12 for t in caps)
    result['total_literal_cases'] = sum(result['literal_cases'].values())
    negative = json.loads(json.dumps(bulk))
    negative['0,0'][0][1] = negative['0,0'][0][0]
    try:
        verify_group(12,negative,bulk_forms())
    except AssertionError:
        result['rejected_repeated_vertex'] = True
    else:
        raise ValueError('The checker accepted a repeated vertex.')
    print(json.dumps(result,indent=2))


if __name__ == '__main__':
    main()
