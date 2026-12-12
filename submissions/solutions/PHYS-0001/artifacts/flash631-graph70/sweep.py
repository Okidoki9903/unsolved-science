"""Check the graph reduction and exhaust all triple multisets. See README.md."""
from collections import Counter
import ctypes as ct
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
from pathlib import Path
import sys

from check import EDGES, TRIPLES, orbit


def edge(i, j, s):
    if i > j:
        return edge(j, i, -s)
    return i, j, min(s % 7, -s % 7) if i == j else s % 7


def high_girth(g):
    # Check distinct endpoints for every nonbacktracking walk through depth three.
    adj = [set() for _ in range(28)]
    for i, j, shift in g:
        for t in range(7):
            a, b = 7*i+t, 7*j+(t+shift) % 7
            adj[a].add(b)
            adj[b].add(a)
    for start in range(0, 28, 7):
        seen = {start}
        layer = [(-1, start)]
        for _ in range(3):
            nxt = []
            for parent, i in layer:
                for j in adj[i]:
                    if j == parent:
                        continue
                    if j in seen:
                        return False
                    seen.add(j)
                    nxt.append((i, j))
            layer = nxt
    return True


def forms(g):
    for tree in combinations(g, 3):
        d = {0: 0}
        for _ in range(3):
            for i, j, s in tree:
                if i in d:
                    d[j] = (d[i]+s) % 7
                elif j in d:
                    d[i] = (d[j]-s) % 7
        if len(d) == 4:
            for p in permutations(range(4)):
                for u in range(1, 7):
                    yield tuple(sorted(edge(p[i], p[j], u*(s+d[i]-d[j])) for i,j,s in g))


def graphs():
    edges = {edge(i, j, s) for i, j, s in product(range(4), range(4), range(7))
             if i != j or s}
    roots = [[(0,1,0), (0,2,0), (0,3,0)], [(0,1,0), (1,2,0), (2,3,0)]]
    found = set()
    for tree in roots:
        for rest in combinations(sorted(edges - set(tree)), 3):
            g = tuple(tree) + rest
            if high_girth(g):
                found.add(min(forms(g)))
    assert len(found) == 3 and min(found) == EDGES
    for g in sorted(found):
        assert high_girth(g) and any(i == j and s for i, j, s in g)
        assert Counter(i for e in g for i in e[:2]) == {i: 3 for i in range(4)}
        yield g


def profile(x):
    return tuple((x >> (7*i) & 127).bit_count() for i in range(4))


def coordinates(x):
    return tuple(i for i in range(28) if x >> i & 1)


def equivalents():
    # Directly check which relabelings preserve the winning edge set.
    images = set()
    for p in permutations(range(4)):
        for u in range(1, 7):
            for y in product(range(7), repeat=3):
                v = (0,) + y
                if any(edge(p[i], p[j], s*u+v[j]-v[i]) not in EDGES for i,j,s in EDGES):
                    continue

                def image(i):
                    a, t = divmod(i, 7)
                    return 7*p[a] + (u*t + v[a]) % 7

                images.add(tuple(sorted(min(orbit(tuple(map(image, t)))) for t in TRIPLES)))
    return images


def ints(values):
    return (ct.c_int * len(values))(*values)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    name = 'scan.dll' if sys.platform == 'win32' else 'scan.so'
    lib = ct.CDLL(str(Path(__file__).resolve().with_name(name)))
    triples = sorted({min(orbit(t)) for t in combinations(range(28), 3)},
                     key=lambda x: (profile(x), x))
    sizes = Counter(map(profile, triples))
    types = sorted(sizes)
    assert len(triples) == 468 and len(types) == 20
    sep = [0]
    for t in types:
        sep.append(sep[-1]+sizes[t])
    patterns = [p for p in combinations_with_replacement(range(20), 4)
                if all(sum(types[a][i] for a in p) == 3 for i in range(4))]
    total = sum(prod(comb(sizes[types[a]]+b-1, b) for a, b in Counter(p).items())
                for p in patterns)
    assert len(patterns) == 93 and total == 50203869
    table = ints([y for x in triples for y in orbit(coordinates(x))])
    for g in graphs():
        edges = ints([y for i,j,s in g for y in orbit((7*i, 7*j+s))])
        ok = lib.init(edges, table, ints(sep))
        assert ok
        hist = ints([0, 0, 0])
        results = ints([0]*160)
        hits = set()
        for p in patterns:
            count = lib.scan(ints(p), hist, results)
            assert 0 <= count <= 32
            for i in range(count):
                a, b, c, d, k = results[5*i:5*i+5]
                assert k == 10
                hits.add(tuple(sorted(triples[j] for j in (a, b, c, d))))
        print('Graph', g, flush=True)
        print('Tested, rank-qualified, covered', hist[:], 'survivors', len(hits), flush=True)
        assert hist[0] == total
        assert hits == (equivalents() if g == EDGES else set())
    print('All maximizing presentations reduce to the witness.')


if __name__ == '__main__':
    main()
