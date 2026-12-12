"""Rule out ten nonisolated vertices at depth fourteen. Run with Python and NetworkX."""

from collections import Counter
from itertools import combinations

import networkx as nx

K = set(range(10))
PAIRS = set(combinations(range(10), 2))


def edge(x, y):
    return (x, y) if x < y else (y, x)


def rank(rows):
    """Integer elimination on characteristic vectors."""
    basis = {}
    for s in rows:
        r = [int(x in s) for x in range(10)]
        for i, pivot in basis.items():
            if r[i]:
                r = [x*pivot[i]-y*r[i] for x, y in zip(r, pivot)]
        if any(r):
            basis[next(i for i, x in enumerate(r) if x)] = r
    return len(basis)


def cores():
    # Replacing edge e of K4 by a path with 2*m[e]+1 edges adds 2*m[e] vertices.
    # Distribute three units as 3, 2+1 (adjacent or opposite), or three
    # separate edges forming a star, triangle or path.
    types = [(3,0,0,0,0,0), (2,1,0,0,0,0), (2,0,0,0,0,1),
             (1,1,1,0,0,0), (1,1,0,1,0,0), (1,1,0,0,1,0)]
    known = []

    def visit(g, rows, rest):
        if len(rows) < 10 or rank(rows) < 10:
            return
        if len(g) >= 15:
            graph = nx.Graph(list(g))
            if not any(nx.is_isomorphic(graph, old) for old in known):
                known.append(graph)
                yield g, rows
        # Even a duplicate may still have unexplored supergraphs.
        for i, (x, y) in enumerate(rest):
            yield from visit(g | {(x, y)}, [s for s in rows if x not in s or y not in s], rest[i+1:])

    for units in types:
        g = set()
        n = 4
        for (x, y), m in zip(combinations(range(4), 2), units):
            path = [x, *range(n, n+2*m), y]
            n += 2*m
            g.update(edge(i, j) for i, j in zip(path, path[1:]))
        rows = [set(s) for s in combinations(range(10), 4) if g.isdisjoint(combinations(s, 2))]
        yield from visit(g, rows, sorted(PAIRS-g))


def letters(g, rows, b, early, v):
    """Enumerate possible core actions. A negative v means the isolates stay outside."""
    mixed = v >= 0
    first = set(combinations(sorted(b), 2))  # the mixing letter forces these for every choice
    domain = K-b if mixed else K
    pool = [s for s in rows if not mixed or v in s]
    if rank(pool) < 9-(len(g)-13):
        return
    targets = set.union(*pool) - {v}
    if mixed and 9-len(targets) > len(g)-13:
        return
    allowed = {sum(1 << x for x in sub) for s in pool for j in range(5) for sub in combinations(s, j)}
    order = []
    while len(order) < len(domain):
        assigned = set(order)
        order.append(max(domain-assigned, key=lambda x: sum(2**len(s & assigned) for s in early if x in s)))
    f = [-1]*10

    def visit(k, candidates, low, high):
        if k == len(order):
            if rank(s for s, _ in candidates) >= 9:
                yield tuple(f), low, high
            return
        x = order[k]
        for y in targets:
            lo, hi = low.copy(), high.copy()
            for a in order[:k]:
                z = f[a]
                if y == z:
                    lo.add(edge(x, a))
                elif edge(x, a) not in g and edge(y, z) in g:
                    hi.add(edge(y, z))
            if not lo <= g or lo & hi or len(lo)+max(1, len(hi)) > len(g)-12:
                continue
            keep = []
            for s, mask in candidates:
                if x in s:
                    if mask & (1 << y):
                        continue
                    mask |= 1 << y
                    if mask not in allowed:
                        continue
                keep.append((s, mask))
            if len(keep) >= 9:
                f[x] = y
                yield from visit(k+1, keep, lo, hi)
                f[x] = -1

    yield from visit(0, [(s, 1 << v if mixed else 0) for s in early], first, set())


def check():
    counts = Counter()
    starts = largest = 0
    for g, rows in cores():
        counts[len(g)] += 1
        for size in range(2, 5):
            if size*(size-1)//2 > len(g)-13:
                break
            for b in combinations(range(10), size):
                if not set(combinations(b, 2)) <= g:
                    continue
                early = [s for s in rows if s.intersection(b)]
                if rank(early) < 9 or set.union(*early) != K or set.intersection(*early):
                    continue
                mixes = [m for v in K for m in letters(g, rows, set(b), early, v)]
                if not mixes:
                    continue
                others = list(letters(g, rows, set(b), early, -1))
                for root, low, high in mixes:
                    starts += 1
                    maps = []
                    for f, l, h in mixes + others:
                        if not (low | l) & (high | h) and len(low | l) + max(1, len(high | h)) <= len(g)-12:
                            maps.append(f)
                    reached = set()
                    for _ in range(14):
                        reached |= {(x, y) for x, y in g for f in maps
                                    if f[x] == f[y] or edge(f[x], f[y]) in reached}
                    if reached == g:
                        raise RuntimeError(("all pairs reached", sorted(g), b, root, low, high))
                    largest = max(largest, len(reached))
    if counts != {15: 28, 16: 5, 17: 1} or starts != 512 or largest != 13:
        raise RuntimeError(("unexpected totals", counts, starts, largest))
    print("Core counts by edge count", dict(counts))
    print("Mixing maps", starts, "largest reached set", largest)


if __name__ == "__main__":
    check()
