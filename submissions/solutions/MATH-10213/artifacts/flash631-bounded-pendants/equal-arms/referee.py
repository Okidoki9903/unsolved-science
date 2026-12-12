"""Independent verification of difference tables, addition of caps, and literal graphs."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path
import json


HERE = Path(__file__).resolve().parent
SOURCE = HERE
TABLES = run_path(str(HERE / "check.py"))
COEFFICIENTS = dict(A=(1,0,0), B=(0,1,0), C=(0,0,1),
                    D=(1,1,0), E=(0,1,1), F=(1,1,1))


def forms(arm, lower_bounds):
    """Give the signed affine form of each absolute difference on the entire domain."""
    h,j,x,y = arm
    zero = (0,) * len(h)
    for p,q in ((h,zero),(j,zero),(h,j),(j,x),(j,y),(x,y)):
        v = tuple(t-u for t,u in zip(p,q))
        # Test that one sign has nonnegative variable coefficients and a strictly
        # positive value at the simultaneous lower bounds.
        candidates = [tuple(s*t for t in v) for s in (1,-1)]
        good = [w for w in candidates if min(w[:-1]) >= 0 and
                sum(c*k for c,k in zip(w,(*lower_bounds,1))) > 0]
        assert len(good) == 1, v
        yield good[0]


def verify_tables():
    for name,count in [('SIX',6),('EIGHT',8),('TEN',10)]:
        edge_forms = [(*p,k) for p in COEFFICIENTS.values() for k in range(-3,3)]
        if count > 6:
            edge_forms.extend((0,0,0,k) for k in range(1,15))
        if count == 8:
            for k in (1,2):
                edge_forms.remove((1,1,1,k))
        if count == 10:
            edge_forms.extend((1,1,1,k) for k in range(3,13))
        def convert(entry):
            if isinstance(entry,int):
                return (0,0,0,entry)
            basis,shift = entry
            return (*COEFFICIENTS[basis],shift)
        arms = [[convert(v) for v in row] for row in TABLES[name]]
        assert len(arms) == count
        marks = [v for row in arms for v in row]
        assert len(set(marks)) == 4*count and set(marks) <= set(edge_forms)
        assert Counter(d for row in arms for d in forms(row,(18,18,18))) == Counter(edge_forms)
        print(name, len(edge_forms), 'affine differences verified')


def get_cap(k):
    data = json.loads((SOURCE/f'cap-14-{k}.json').read_text())
    arms = []
    for root,pendant in data['cap']:
        zero,j,h = root
        shared,x,y = pendant
        assert zero == ['L',0] and j == shared
        arms.append([({'L':0,'H':1}[letter],shift) for letter,shift in (h,j,x,y)])
    width = 6*k-14
    low = {(0,i) for i in range(1,15)}
    high = {(1,i) for i in range(1,width)} | {(1,width+k%2)}
    allowed = low | high
    marks = [v for row in arms for v in row]
    assert len(arms) == k and len(set(marks)) == 4*k and set(marks) <= allowed
    assert Counter(d for row in arms for d in forms(row,(194,))) == Counter(allowed)
    print('cap',k,'symbolically verified, upper offsets',sorted(i for _,i in high))
    return arms


def literal(arms,n):
    assert len(arms)*2 == n
    total = 3*n
    expected = {*range(1,total),total+(n%4==2)}
    marks = [v for row in arms for v in row]
    assert len(set(marks)) == 2*n and set(marks) <= expected
    adjacency = {v:set() for v in [0,*marks]}
    for h,j,x,y in arms:
        for tri in ((0,h,j),(j,x,y)):
            for u,v in combinations(tri,2):
                assert v not in adjacency[u]
                adjacency[u].add(v)
                adjacency[v].add(u)
    differences = Counter(v-u for u,neighbors in adjacency.items() for v in neighbors if u<v)
    assert differences == Counter(expected)
    # Each vane and its sole pendant are also recovered from adjacency.
    assert len(adjacency[0]) == n
    recovered = set()
    for h in adjacency[0]:
        if len(adjacency[h]) != 2:
            continue
        j, = adjacency[h]-{0}
        assert j in adjacency[0] and len(adjacency[j]) == 4
        x,y = sorted(adjacency[j]-{0,h})
        assert adjacency[x] == {j,y} and adjacency[y] == {j,x}
        recovered.add((h,j,x,y))
    assert recovered == {(h,j,*sorted((x,y))) for h,j,x,y in arms}


def main():
    verify_tables()
    family = TABLES['DEFECT3']
    assert Counter(y-x for ruler in family for x,y in combinations(ruler,2)) == Counter(range(3,33))
    def make(ruler, name='SIX'):
        a,b,c = (6*(v-u) for u,v in zip(ruler,ruler[1:]))
        bases = dict(A=a,B=b,C=c,D=a+b,E=b+c,F=a+b+c)
        return [[v if isinstance(v,int) else bases[v[0]]+v[1] for v in row] for row in TABLES[name]]
    largest = max(family,key=lambda v:v[-1]-v[0])
    for name,n in (('EIGHT',64),('TEN',68)):
        literal([row for ruler in family for row in make(ruler,name if ruler==largest else 'SIX')],n)
    core = [row for ruler in family for row in make(ruler)]
    for k in (3,5,6,7):
        cap = [[194*b+a for b,a in row] for row in get_cap(k)]
        literal(core+cap,60+2*k)
    for n in range(64,76,2):
        k = (n%12)//2
        h = k if k>=2 else k+6
        assert h in (2,3,4,5,6,7) and (n-2*h)//12==5
    small = json.loads((SOURCE/'strict-small.json').read_text())
    assert {int(s) for s in small} == set(range(2,64,4))
    for s,record in small.items():
        literal(record['arms'],int(s))
    ordinary = json.loads((SOURCE/'ordinary-small.json').read_text())
    assert {int(s) for s in ordinary} == set(range(4,64,4))
    for s,arms in ordinary.items():
        literal(arms,int(s))
    broken = [row[:] for row in ordinary['4']]
    broken[0][0] = broken[0][1]
    try:
        literal(broken, 4)
    except AssertionError:
        pass
    else:
        raise AssertionError('accepted corrupted graph')
    print('31 small graphs, six boundary graphs, and one negative control verified')


if __name__ == '__main__':
    main()
