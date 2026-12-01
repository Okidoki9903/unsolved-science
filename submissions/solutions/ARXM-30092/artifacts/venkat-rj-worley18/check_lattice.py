"""Rebuild the closure lattice from the construction and count its irreducibles."""
from itertools import combinations
from math import comb


def subsets(s, k):
    return {frozenset(t) for t in combinations(sorted(s), k)}


def construct():
    a = frozenset(range(1, 5))
    b = frozenset(range(5, 9))
    p = frozenset({5})
    pairs = subsets(a, 2)
    triples = subsets(b, 3) | {s | p for s in pairs}
    quads = subsets(a | b, 4) - subsets(a | p, 4) - {b}
    return a | b, pairs | triples | quads


def check_union_independence(family):
    for s in family:
        covered = frozenset().union(*(t for t in family if t < s))
        assert s - covered


def lattice_from_complements(universe, family):
    closed = {universe}
    for s in family:
        closed |= {x - s for x in closed}
    assert all(x & y in closed for x in closed for y in closed)
    return closed


def check_lattice():
    universe, family = construct()
    assert len(family) == 80
    check_union_independence(family)
    closed = lattice_from_complements(universe, family)
    lower = {x: set() for x in closed}
    upper = {x: set() for x in closed}
    for x in closed:
        for y in closed:
            if x < y and not any(x < z < y for z in closed):
                upper[x].add(y)
                lower[y].add(x)
    ji = {x for x in closed if len(lower[x]) == 1}
    mi = {x for x in closed if len(upper[x]) == 1}
    assert ji == subsets(universe, 1)
    assert mi == {universe - s for s in family}
    print(f"{len(closed)} lattice elements; {len(ji)} join-irreducibles; {len(mi)} meet-irreducibles")
    for n in (9, 10):
        family |= {s | {n} for s in subsets(universe, (n - 1) // 2)}
        universe |= {n}
        check_union_independence(family)
        print(f"{n} points: {len(family)} union-independent sets")
    assert len(family) == 80 + comb(8, 4) + comb(9, 4)


if __name__ == "__main__":
    check_lattice()
