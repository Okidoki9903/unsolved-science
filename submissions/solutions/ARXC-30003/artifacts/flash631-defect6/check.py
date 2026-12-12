"""Enumerate defect-six cores and test the possible letter actions."""
import ctypes as ct
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from pathlib import Path

import networkx as nx


def bits(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x -= bit


def rank_eight(rows, k):
    # All order-eight zero-one minors are smaller than 8191 in absolute value.
    pivots = {}
    for row in rows:
        v = [(row >> x) & 1 for x in range(k)]
        for j, u in pivots.items():
            if v[j]:
                v = [(a*u[j] - b*v[j]) % 8191 for a, b in zip(v, u)]
        if any(v):
            pivots[next(i for i, x in enumerate(v) if x)] = v
            if len(pivots) == 8:
                return True
    return False


def labeled(adj, labels):
    graph = nx.Graph()
    graph.add_nodes_from((x, {"c": c}) for x, c in enumerate(labels))
    graph.add_edges_from((x,y) for x,mask in enumerate(adj) for y in bits(mask) if x < y)
    return graph


def new_graph(adj, counts, buckets):
    # Degree, row counts and neighboring colors only select comparison buckets.
    colors = [(x.bit_count(), c) for x, c in zip(adj, counts)]
    labels = tuple((colors[x], tuple(sorted(colors[y] for y in bits(a))))
                   for x, a in enumerate(adj))
    old = buckets[tuple(sorted(labels))]
    if old:
        graph = labeled(adj, labels)
        for previous, previous_labels in old:
            if nx.vf2pp_is_isomorphic(graph, labeled(previous, previous_labels), node_label="c"):
                return False
    old.append((adj, labels))
    return True


def independent(adj, size):
    for t in combinations(range(len(adj)), size):
        mask = sum(1 << v for v in t)
        if not any(mask & adj[x] for x in t):
            yield mask


def extensions(parents, order, min_edges):
    # Add a vertex of minimum degree. Forbid independent four-sets.
    old = 1 << (order - 1)
    buckets = defaultdict(list)
    for adj in parents:
        degrees = [x.bit_count() for x in adj]
        start = max(int(order == 9), min_edges - sum(degrees)//2)
        triples = list(independent(adj, 3))
        pairs = list(independent(adj, 2)) if order == 9 else []
        for d in range(start, min(degrees)+2):
            required = sum(1 << i for i,x in enumerate(degrees) if x < d)
            for chosen in combinations(range(order-1), d):
                neighbors = sum(1 << x for x in chosen)
                if required & ~neighbors or not all(t & neighbors for t in triples):
                    continue
                new = tuple(a | (old if neighbors >> i & 1 else 0)
                            for i,a in enumerate(adj)) + (neighbors,)
                if order == 9:
                    rows = triples + [p | old for p in pairs if not p & neighbors]
                    if len(rows) < 8:
                        continue
                    counts = [sum(r >> v & 1 for r in rows) for v in range(9)]
                    if not min(counts) or not new_graph(new, counts, buckets):
                        continue
                    if rank_eight(rows, 9):
                        yield new
                elif new_graph(new, [0]*8, buckets):
                    yield new


def small():
    atlas = (tuple(sum(1 << v for v in graph[x]) for x in range(7))
             for graph in nx.graph_atlas_g() if len(graph) == 7)
    parents = (a for a in atlas if not any(independent(a, 4)))
    eight = list(extensions(parents, 8, 11))
    for adj in eight:
        if sum(x.bit_count() for x in adj) < 28 or not all(adj) or any(independent(adj, 3)):
            continue
        if rank_eight(independent(adj, 2), 8):
            yield adj
    yield from extensions(eight, 9, 14)


def cycle(start, length):
    end = start + length - 1
    return {(i, i+1) for i in range(start, end)} | {(start, end)}


def seeds(k):
    if k == 11:
        for s in (5, 7, 9, 11):
            yield cycle(0, s) | {(i, i+1) for i in range(s, 11, 2)}
        return

    yield cycle(0, 3) | cycle(3, 5) | {(8, 9)}
    for s in (3, 5):
        yield cycle(0, s) | cycle(s, 10-s)
    # Add one, two or three pairs of internal vertices to the six edges of K4.
    # Two occupied edges can be adjacent or opposite. Three distinct
    # occupied edges form a star, triangle or path.
    for units in [(1,0,0,0,0,0),(2,0,0,0,0,0), (1,1,0,0,0,0), (1,0,0,0,0,1),
                  (3,0,0,0,0,0), (2,1,0,0,0,0), (2,0,0,0,0,1),
                  (1,1,1,0,0,0), (1,1,0,1,0,0), (1,1,0,0,1,0)]:
        g = set()
        n = 4
        for (x, y), m in zip(combinations(range(4), 2), units):
            path = [x, *range(n, n+2*m), y]
            n += 2*m
            g.update((min(a,b), max(a,b)) for a,b in zip(path, path[1:]))
        if n == 6:
            g.update([(6,7),(8,9)])
        if n == 8:
            g.add((8,9))
        yield g


def large(k):
    # An added edge removes precisely the rows containing both endpoints.
    pairs = list(combinations(range(k), 2))
    edge_bit = {p: 1 << i for i, p in enumerate(pairs)}
    rows = [sum(1 << x for x in t) for t in combinations(range(k), k-6)]
    has = [sum(1 << j for j, row in enumerate(rows) if row >> x & 1) for x in range(k)]
    keep = [~(has[x] & has[y]) for x, y in pairs]
    full = (1 << len(pairs)) - 1
    buckets = defaultdict(list)

    @lru_cache(maxsize=32768)
    def viable(mask):
        return (mask.bit_count() >= 8 and all(mask & h for h in has)
                and rank_eight((rows[j] for j in bits(mask)), k))

    def visit(g, mask):
        if not viable(mask):
            return
        adj = [0]*k
        for i in bits(g):
            x, y = pairs[i]
            adj[x] |= 1 << y
            adj[y] |= 1 << x
        adj = tuple(adj)
        if not new_graph(adj, [(mask & h).bit_count() for h in has], buckets):
            return
        if g.bit_count() >= 14:
            yield adj
        for i in bits(full ^ g):
            yield from visit(g | (1 << i), mask & keep[i])

    for seed in seeds(k):
        g = sum(edge_bit[e] for e in seed)
        mask = (1 << len(rows)) - 1
        for i in bits(g):
            mask &= keep[i]
        yield from visit(g, mask)



def main():
    library = "letters.dll" if sys.platform == "win32" else "letters.so"
    check = ct.CDLL(str(Path(__file__).with_name(library).resolve())).check_core
    check.argtypes = (ct.c_int, ct.POINTER(ct.c_int), ct.POINTER(ct.c_int))
    check.restype = ct.c_int
    expected = {
        8: {15:2,16:6,17:17,18:25,19:24,20:11},
        9: {14:162,15:533,16:1178,17:1653,18:1238,19:418,20:52},
        10: {14:1964,15:4186,16:5279,17:3922,18:1684,19:404,20:42},
        11: {14:1511,15:2003,16:1754,17:1014,18:369,19:85,20:10},
    }
    for sizes, group in [((8,9), small()), ((10,), large(10)), ((11,), large(11))]:
        graphs = defaultdict(Counter)
        totals = defaultdict(lambda: [0]*6)
        for adj in group:
            k = len(adj)
            m = sum(x.bit_count() for x in adj)//2
            stats = (ct.c_int * 6)()
            code = check(k, (ct.c_int * k)(*adj), stats)
            if code or stats[4]:
                raise RuntimeError((code, k, adj, list(stats)))
            graphs[k][m] += 1
            totals[k] = [a+b for a,b in zip(totals[k],stats)]
            if sum(graphs[k].values()) % 1000 == 0:
                print(k, sum(graphs[k].values()), "checked", flush=True)
        for k in sizes:
            if graphs[k] != expected[k]:
                raise RuntimeError(("unexpected graph counts", k, graphs[k]))
            print(k, sorted(graphs[k].items()), totals[k], flush=True)


if __name__ == "__main__":
    main()
