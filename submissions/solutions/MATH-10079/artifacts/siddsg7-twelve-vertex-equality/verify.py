#!/usr/bin/env python3
"""Check the finite steps and construction for the twelve-vertex equality case."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product

N = 12
POINTS = tuple(range(N))
PAIRS = tuple(combinations(POINTS, 2))
TRIPLES = tuple(combinations(POINTS, 3))
FOURS = tuple(combinations(POINTS, 4))
BASES = (
    (0, 1, 2, 3, 5), (0, 1, 2, 6, 9), (0, 1, 2, 7, 8),
    (0, 1, 3, 4, 7), (0, 1, 3, 6, 8), (0, 1, 5, 7, 9),
)


def mask(indices):
    return sum(1 << j for j in indices)


def check_coloring_coefficients():
    partitions = [1 | mask(part) for part in combinations(range(1, N), 5)]
    assert len(partitions) == 462
    one = [side for side in partitions if not side & (1 << 1)]
    two = [side for side in one if (side & 12).bit_count() == 1]
    assert len(one) == 252 and len(two) == 140
    for edge in map(mask, combinations(POINTS, 5)):
        def hits(panel):
            return sum(edge & s in (0, edge) for s in panel)

        assert hits(partitions) == 7
        assert hits(one) == (2, 6, 0)[(edge & 3).bit_count()]
        p = (edge & 3).bit_count()
        q = (edge & 12).bit_count()
        assert hits(two) == {(0, 1): 2, (1, 0): 2, (1, 1): 5}.get((p, q), 0)


def degree_patterns():
    admissible = []
    for parity in (0, 1):
        for k in combinations_with_replacement(range(parity, 9, 2), N):
            if sum(k) != 66 or sum(k[:2]) < 6 or sum(k[-2:]) > 12:
                continue
            if sum(k[:4]) < 14 or sum(k[-4:]) > 26:
                continue
            admissible.append(k)
    assert admissible == [(0,) + (6,) * 11, (2, 4) + (6,) * 10, (4,) * 3 + (6,) * 9]
    return admissible


def label_patterns():
    trip_index = {t: i for i, t in enumerate(TRIPLES)}
    links = [[i for i, t in enumerate(TRIPLES) if set(p) <= set(t)] for p in PAIRS]
    faces = [[trip_index[t] for t in combinations(s, 3)] for s in FOURS]
    k = (4,) * 3 + (6,) * 9
    wanted_pairs = [6 * (k[a] + k[b] - 6) for a, b in PAIRS]
    wanted_fours = [(3 * sum(k[i] for i in s) - 46) // 2 for s in FOURS]
    survives = []
    for low, high in product(combinations_with_replacement(range(3), 3),
                             combinations_with_replacement(range(3), 9)):
        x = low + high
        if sum(x) % 3 != 2:
            continue
        if any(tuple(sorted((a + shift) % 3 for a in low)) +
               tuple(sorted((a + shift) % 3 for a in high)) < x for shift in (1, 2)):
            continue
        lower = [(1 + x[a] + x[b] + x[c]) % 3 for a, b, c in TRIPLES]
        upper = [r + 3 if r < 2 else r for r in lower]
        if not all(sum(lower[i] for i in ids) <= target <= sum(upper[i] for i in ids)
                   for target, ids in zip(wanted_pairs, links, strict=True)):
            continue
        if not all(sum(lower[i] for i in ids) <= target + 3 and
                   sum(upper[i] for i in ids) >= target
                   for target, ids in zip(wanted_fours, faces, strict=True)):
            continue
        survives.append(x)
    assert survives == [(0, 0, 2) + (0,) * 9]
    return survives


def check_ramsey():
    pairs = tuple(combinations(range(6), 2))
    triangles = [mask(pairs.index(p) for p in combinations(t, 2))
                 for t in combinations(range(6), 3)]
    assert all(any(color & triangle in (0, triangle) for triangle in triangles)
               for color in range(1 << len(pairs)))


def check_witt():
    blocks = {frozenset((a + shift) % 11 for a in start)
              for start in BASES for shift in range(11)}
    assert len(blocks) == 66
    multiplicities = Counter(tuple(sorted(s)) for b in blocks for s in combinations(b, 4))
    assert set(multiplicities) == set(combinations(range(11), 4))
    assert set(multiplicities.values()) == {1}
    edge_masks = [mask(e) for e in blocks]
    assert all(any(c & e in (0, e) for e in edge_masks) for c in range(1 << 11))
    assert all(sum(s & e in (0, e) for e in edge_masks) == 1
               for s in (1 | mask(c) for c in combinations(range(1, N), 5)))

    for vertex in range(11):
        link = [edge - {vertex} for edge in blocks if vertex in edge]
        assert len(link) == 30
        seen = {link[0]}
        queue = list(seen)
        while queue:
            current = queue.pop()
            unseen = {r for r in link if r not in seen and r.isdisjoint(current)}
            seen.update(unseen)
            queue.extend(unseen)
        assert len(seen) == 30

    # Adding one edge through the isolated point gives the full-support upper bound.
    full_support = edge_masks + [mask((0, 1, 2, 3, 11))]
    assert len(set(full_support)) == 67
    assert all(any(edge >> p & 1 for edge in full_support) for p in POINTS)


def main():
    check_coloring_coefficients()
    print("Degree patterns:", degree_patterns())
    print("Pair-covered residue labels:", label_patterns())
    check_ramsey()
    check_witt()
    print("PASS: split counts, residue enumeration, Ramsey check, and Witt links")


if __name__ == "__main__":
    main()
