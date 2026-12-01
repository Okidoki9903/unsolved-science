"""Classify translation-invariant tight Hamilton decompositions of all triples on Z/11.

The omissions/normalizations are proved in the accompanying note. Python 3.9+,
no dependencies. Add --list to print all class representatives. Coordinates in a
printed cycle are individual numbers; 10 is a single vertex.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations

P = 11


def triple_orbit(vertices):
    return min(tuple(sorted((x - b) % P for x in vertices)) for b in vertices)


def as_cycle(order):
    """Normalize both cyclic shifts and reversal of a Hamilton order on Z/11."""
    j = order.index(0)
    order = tuple(order[j:]) + tuple(order[:j])
    return min(order, (0,) + order[:0:-1])


def translate(cycle, b):
    return as_cycle(tuple((v + b) % P for v in cycle))


def windows(cycle):
    return [tuple(sorted((cycle[i], cycle[(i + 1) % P], cycle[(i + 2) % P])))
            for i in range(P)]


def classify():
    # Step 1 is the omitted fixed progression cycle. Its edge orbit must occur
    # in the starter. Steps 2,3,4,5 provide the other four fixed cycles.
    triples = list(combinations(range(P), 3))
    barred = {triple_orbit((0, d, 2*d)) for d in range(2, 6)}
    allowed = sorted({triple_orbit(t) for t in triples} - barred)
    if len(allowed) != P:
        raise ValueError('incorrect orbit count')
    bit_of = {t: 1 << i for i, t in enumerate(allowed)}
    lookup = {t: bit_of.get(triple_orbit(t), 0) for t in triples}
    starters = set()

    def extend(path, free, used):
        if not free:
            # Remove reversal, then check the two windows crossing the cut at zero.
            if path[1] > path[-1]:
                return
            for t in ((path[-2], path[-1], 0), (path[-1], 0, path[1])):
                bit = lookup[tuple(sorted(t))]
                if not bit or bit & used:
                    return
                used |= bit
            if used != (1 << P) - 1:
                raise ValueError('a complete starter missed an orbit')
            starters.add(tuple(path))
            return
        for x in free:
            bit = lookup[tuple(sorted((path[-2], path[-1], x)))]
            if bit and not bit & used:
                extend(path + [x], free - {x}, used | bit)

    for y in range(1, P):
        extend([0, y], set(range(1, P)) - {y}, 0)

    translate_reps = {min(translate(s, b) for b in range(P)) for s in starters}
    if len(translate_reps) * P != len(starters):
        raise ValueError('starter translation orbits should be free')
    classes = Counter()
    for representative in translate_reps:
        negated = tuple((-v) % P for v in representative)
        key = min(representative, min(translate(negated, b) for b in range(P)))
        classes[key] += 1
    return starters, translate_reps, classes


def decomposition(starter):
    cycles = [tuple((d*i) % P for i in range(P)) for d in range(2, 6)]
    cycles += [tuple((v + b) % P for v in starter) for b in range(P)]
    return {as_cycle(c) for c in cycles}


def check_witness(starter):
    # Directly test all C(11,3)=165 triples on the constructed 15 cycles.
    cycles = decomposition(starter)
    if any(sorted(c) != list(range(P)) for c in cycles):
        raise ValueError('cycle misses a vertex')
    counts = Counter(t for c in cycles for t in windows(c))
    if counts != Counter(combinations(range(P), 3)):
        raise ValueError('triples are not partitioned')
    if {translate(c, 1) for c in cycles} != cycles:
        raise ValueError('decomposition not invariant')


def isomorphisms(source, target):
    # An isomorphism sends any fixed source cycle to one of the 15 target cycles.
    # A choice of image of its first vertex and of a direction determines the map.
    first = min(source)
    count = 0
    for dest in target:
        for start in range(P):
            for step in (-1, 1):
                bijection = dict(zip(first, (dest[(start + step*i) % P] for i in range(P))))
                if all(as_cycle(tuple(bijection[v] for v in c)) in target for c in source):
                    count += 1
    return count


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--list', action='store_true')
    args = parser.parse_args()
    starters, selections, classes = classify()
    for representative in classes:
        check_witness(representative)
    print('Valid starters, missing step 1:', len(starters))
    print('Decompositions, missing step 1:', len(selections))
    print('Decompositions for a fixed translation action, all missing steps:', 5*len(selections))
    print('Full isomorphism classes:', len(classes))
    print('Class sizes with missing step 1 (size: frequency):', dict(sorted(Counter(classes.values()).items())))
    print('First canonical starter:', min(classes))
    systems = [decomposition(c) for c in sorted(classes)]
    table = [[isomorphisms(source, target) for target in systems] for source in systems]
    print('Full isomorphism counts between representatives:', table)
    if len(starters) != 22 or len(selections) != 2 or table != [[22, 0], [0, 22]]:
        raise ValueError('classification disagrees with its stated counts')

    # Confirm both comparisons with order-11 examples in the accompanying note.
    replacement = (0, 5, 10, 9, 2, 7, 4, 6, 3, 8, 1)
    fixed_edges = {triple_orbit((0, d, 2*d)) for d in range(1, 5)}
    used_edges = {triple_orbit(t) for t in windows(replacement)}
    if len(used_edges) != 11 or fixed_edges & used_edges:
        raise ValueError('replacement misses the required edge-orbit partition')
    meszka_rosa = (0, 1, 3, 6, 2, 8, 4, 7, 9, 10, 5)
    if as_cycle(tuple(9*v % P for v in meszka_rosa)) != max(classes):
        raise ValueError('the Meszka-Rosa representative should be class B')
    if args.list:
        for starter, size in sorted(classes.items()):
            print('starter', *starter, 'normalized orbit count', size)
