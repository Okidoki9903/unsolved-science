"""Classify the minimal 5-uniform cyclic non-two-colorable systems on 11 and 13 vertices.

Uses integer bit operations only (Python 3.10+). Run this file with no arguments.
Bit j in a block mask denotes residue j. A block generator stands for all its
translates. Reported counts are for a *fixed* translation action before taking
multipliers. For prime order, multiplier-equivalence yields full isomorphism
classes (see the accompanying proof).
"""
from collections import Counter
from itertools import combinations
from math import comb


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def translates(mask, n):
    full = (1 << n) - 1
    return {((mask << s) | (mask >> (n-s))) & full for s in range(n)}


def constraints(n):
    full = (1 << n) - 1
    unseen = {sum(1 << i for i in subset) for subset in combinations(range(n), 5)}
    orbits = []
    while unseen:
        orbit = translates(min(unseen), n)
        assert len(orbit) == n
        orbits.append(orbit)
        unseen.difference_update(orbit)
    assert len(orbits) * n == comb(n, 5)

    # Each partition contributes a clause: choose an orbit with a monochromatic edge.
    # Rotation and complement preserve the clause. A clause containing another
    # clause is redundant. These reductions preserve the entire set of solutions.
    unseen = set(range(1 << n))
    clauses = set()
    partition_classes = 0
    while unseen:
        red = min(unseen)
        red_orbit = translates(red, n)
        unseen.difference_update(red_orbit, (full ^ x for x in red_orbit))
        clause = sum(1 << i for i, orbit in enumerate(orbits)
                     if any(edge & red in (0, edge) for edge in orbit))
        clauses.add(clause)
        partition_classes += 1
    minimal = []
    for clause in sorted(clauses, key=lambda x: (x.bit_count(), x)):
        if not any(smaller & ~clause == 0 for smaller in minimal):
            minimal.append(clause)
    return orbits, minimal, partition_classes


def minimum_covers(clauses, orbit_count, max_orbits):
    """Enumerate minimum covers, exhaustively checking at most max_orbits choices.

    A child picks the first allowed orbit that satisfies the chosen uncovered
    clause and excludes all preceding candidates. Thus children are disjoint and
    every completion belongs to one child. Stopping when all clauses are covered
    suffices for all *minimum* covers, which contain no proper covering subset.
    """
    covered_by = [sum(1 << j for j, clause in enumerate(clauses) if clause >> i & 1)
                  for i in range(orbit_count)]
    solutions = set()

    def visit(uncovered, allowed, selected):
        if not uncovered:
            key = tuple(sorted(selected))
            assert key not in solutions
            solutions.add(key)
            return
        if len(selected) + 1 == max_orbits:
            for i, covers in enumerate(covered_by):
                if allowed >> i & 1 and uncovered & ~covers == 0:
                    key = tuple(sorted(selected + (i,)))
                    assert key not in solutions
                    solutions.add(key)
            return
        # Branch on the clause with the fewest allowed orbit choices.
        best_size = orbit_count + 1
        candidates = 0
        for j in bits(uncovered):
            possible = clauses[j] & allowed
            size = possible.bit_count()
            if size == 0:
                return
            if size < best_size:
                best_size, candidates = size, possible
        for i in bits(candidates):
            allowed ^= 1 << i
            visit(uncovered & ~covered_by[i], allowed, selected + (i,))

    visit((1 << len(clauses)) - 1, (1 << orbit_count) - 1, ())
    if not solutions:
        return set()
    smallest = min(map(len, solutions))
    return {s for s in solutions if len(s) == smallest}


def multiplier_classes(orbits, solutions, n):
    reps = [min(orbit) for orbit in orbits]
    multiplier_maps = []
    for m in range(1, n):
        images = []
        for representative in reps:
            moved = sum(1 << ((m*i) % n) for i in bits(representative))
            images.append(min(translates(moved, n)))
        multiplier_maps.append(images)
    return Counter(min(tuple(sorted(images[i] for i in s)) for images in multiplier_maps)
                   for s in solutions)


def audit_representative(n, generators):
    # All two-colorings up to color exchange, with no rotation/constraint reduction.
    edges = sorted(set.union(*(translates(generator, n) for generator in generators)))
    private = Counter()
    for red in range(1 << (n-1)):
        hits = [edge for edge in edges if edge & red in (0, edge)]
        assert hits, ('proper two-coloring', red)
        if len(hits) == 1:
            private[hits[0]] += 1
    assert len(private) == len(edges), 'each edge must have a private coloring'
    codegrees = Counter(sum(edge & pair == pair for edge in edges)
                        for a, b in combinations(range(n), 2) for pair in [(1 << a) | (1 << b)])
    if n == 11:
        # Verify the Steiner S(4,5,11) incidence directly for the computed class.
        four_degrees = Counter(sum(edge & subset == subset for edge in edges)
                               for group in combinations(range(n), 4)
                               for subset in [sum(1 << i for i in group)])
        assert four_degrees == {1: comb(11, 4)}
    return dict(sorted(codegrees.items())), min(private.values())


EXPECTED = {
    11: {(47, 115, 155, 213, 233, 331): 2},
    13: {(55, 79, 173, 397, 613, 651): 12, (79, 171, 285, 397, 665, 841): 12},
}


if __name__ == '__main__':
    for prime, expected in EXPECTED.items():
        orbits, clauses, partitions = constraints(prime)
        assert not minimum_covers(clauses, len(orbits), 5)
        solutions = minimum_covers(clauses, len(orbits), 6)
        classes = multiplier_classes(orbits, solutions, prime)
        assert classes == expected
        print(f'p={prime}: {len(orbits)} edge orbits, {partitions} coloring classes, '
              f'{len(clauses)} minimal constraints; minimum {prime*6} edges, '
              f'{len(solutions)} orbit selections, {len(classes)} isomorphism classes.')
        for representative, multiplicity in sorted(classes.items()):
            codegrees, minimum_private = audit_representative(prime, representative)
            print(f'  {representative} ({multiplicity} selections); '
                  f'pair degrees {codegrees}; every edge has >= {minimum_private} private colorings.')
