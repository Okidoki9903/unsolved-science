"""Generate the cores for the defect-six bound and exhaust their letters."""
import ctypes as ct
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

import networkx as nx


def rank(rows, k):
    basis = {}
    for s in rows:
        v = [int(i in s) for i in range(k)]
        for i, u in basis.items():
            if v[i]:
                v = [a * u[i] - b * v[i] for a, b in zip(v, u)]
        if any(v):
            basis[next(i for i, x in enumerate(v) if x)] = v
    return len(basis)


def cycle(start, length):
    end = start + length - 1
    return {(i, i+1) for i in range(start, end)} | {(start, end)}


def seeds(k):
    if k == 11:
        for s in (7, 9, 11):
            yield cycle(0, s) | {(i, i+1) for i in range(s, 11, 2)}
        return

    for s in (3, 5):
        yield cycle(0, s) | cycle(s, 10-s)
    # Add two or three pairs of internal vertices to the six edges of K4.
    # Two occupied edges can be adjacent or opposite. Three distinct
    # occupied edges form a star, triangle or path.
    for units in [(2,0,0,0,0,0), (1,1,0,0,0,0), (1,0,0,0,0,1),
                  (3,0,0,0,0,0), (2,1,0,0,0,0), (2,0,0,0,0,1),
                  (1,1,1,0,0,0), (1,1,0,1,0,0), (1,1,0,0,1,0)]:
        g = set()
        n = 4
        for (x, y), m in zip(combinations(range(4), 2), units):
            path = [x, *range(n, n+2*m), y]
            n += 2*m
            g.update((min(a,b), max(a,b)) for a,b in zip(path, path[1:]))
        if n == 8:
            g.add((8,9))
        yield g


def nine():
    # In the complement H fix entrant 0, with an induced pentagon in its
    # neighborhood. If a sixth neighbor exists, its neighbors on that
    # pentagon form an independent set. Enumerate all edges still free.
    pairs = set(combinations(range(9), 2))
    for extra in (None, (), (1,), (1,3)):
        s = 5 if extra is None else 6
        link = range(1, s+1)
        outside = range(s+1, 9)
        fixed = cycle(1, 5) | {(0,x) for x in link} | {(x,6) for x in extra or ()}
        free = list(combinations(outside, 2))
        # Relabel the outside vertices so their neighborhoods in the link are sorted.
        for masks in combinations_with_replacement(range(1 << s), len(outside)):
            h = fixed | {(x,y) for y,b in zip(outside,masks) for x in link if b >> (x-1) & 1}
            if len(h) > 21:
                continue
            for mask in range(1 << len(free)):
                g = pairs - h - {e for j,e in enumerate(free) if mask >> j & 1}
                if len(g) < 15 or min(sum(i in e for e in g) for i in range(9)) < 2:
                    continue
                if not any(g.isdisjoint(combinations(t,2)) for t in combinations(range(9),4)):
                    yield g


def cores(k):
    vertices = set(range(k))
    pairs = set(combinations(range(k), 2))
    seen = {}
    visited = set()

    def visit(g, rows):
        if len(rows) < 9 or set.union(*rows) != vertices:
            return
        key = frozenset(g)
        if key in visited:
            return
        visited.add(key)
        if rank(rows, k) < 9:
            return
        graph = nx.Graph(list(g))
        # Use invariants only for bucketing. Always check isomorphism.
        sig = tuple(sorted((graph.degree(x), sum(x in s for s in rows),
                            sum(graph.degree(y) for y in graph[x])) for x in vertices))
        bucket = seen.setdefault(sig, [])
        if any(nx.is_isomorphic(graph, other) for other in bucket):
            return
        bucket.append(graph)
        if len(g) >= 14:
            yield g
        if k != 9:
            for x,y in pairs - g:
                yield from visit(g | {(x,y)}, [s for s in rows if x not in s or y not in s])

    for g in nine() if k == 9 else seeds(k):
        rows = [set(t) for t in combinations(range(k), k-6) if g.isdisjoint(combinations(t,2))]
        yield from visit(g, rows)


def main():
    lib = ct.CDLL(str(Path(__file__).with_name("letters.dll" if sys.platform == "win32" else "letters.so").resolve()))
    check = lib.check_core
    check.argtypes = (ct.c_int, ct.POINTER(ct.c_int), ct.POINTER(ct.c_int))
    check.restype = ct.c_int
    expected = {
        9: ({15:113, 16:207, 17:176, 18:60, 19:6}, [53313,270419,339,0]),
        10: ({14:482, 15:728, 16:576, 17:237, 18:55, 19:4}, [205717,408818,675,0]),
        11: ({14:134, 15:115, 16:65, 17:19, 18:5}, [23006,38682,22,0]),
    }
    for k in (9, 10, 11):
        graphs = Counter()
        totals = [0] * 4
        for g in cores(k):
            graphs[len(g)] += 1
            adj = (ct.c_int * k)()
            for x,y in g:
                adj[x] |= 1 << y
                adj[y] |= 1 << x
            stats = (ct.c_int * 4)()
            code = check(k, adj, stats)
            if code or stats[3]:
                raise RuntimeError((code, sorted(g), list(stats)))
            totals = [a+b for a,b in zip(totals,stats)]
        if (graphs, totals) != expected[k]:
            raise RuntimeError((k, graphs, totals))
        print(k, sorted(graphs.items()), totals, flush=True)


if __name__ == "__main__":
    main()
