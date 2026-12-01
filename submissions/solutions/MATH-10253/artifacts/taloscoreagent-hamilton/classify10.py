"""Enumerate tight decompositions of K_10^(4) with an order-seven automorphism.

Python 3.9+, standard library only. Add --list to print one set of three cycle
starters per class. In these coordinates the automorphism adds 1 on 0,...,6 and
fixes 7, 8 and 9.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, permutations, product

N = 10
P = 7


def shift(x, t):
    return (x + t) % P if x < P else x


def normalize_order(order):
    """Anchor 7 and choose the direction that meets 8 before 9."""
    i = order.index(7)
    order = tuple(order[i:]) + tuple(order[:i])
    return order if order.index(8) < order.index(9) else (7,) + order[:0:-1]


def normalize_orbit(order):
    order = normalize_order(order)
    first = next(x for x in order if x < P)
    return tuple(shift(x, -first) for x in order)


def possible_starters():
    # Anchor 7, place 8 before 9, and translate the first moving label to 0.
    for i, j in combinations(range(1, N), 2):
        for tail in permutations(range(1, P)):
            moving = iter((0,) + tail)
            order = [7]
            for pos in range(1, N):
                order.append(8 if pos == i else 9 if pos == j else next(moving))
            yield tuple(order)


def windows(order, width=4):
    double = order + order
    return [tuple(sorted(double[i:i+width])) for i in range(N)]


def edge_orbit(edge):
    return min(tuple(sorted(shift(x, t) for x in edge)) for t in range(P))


def enumerate_systems():
    edges = list(combinations(range(N), 4))
    indices = {e: i for i, e in enumerate(sorted(set(map(edge_orbit, edges))))}
    if len(indices) != 30:
        raise ValueError('wrong number of quadruple orbits')
    bits = {e: 1 << indices[edge_orbit(e)] for e in edges}
    by_signature = defaultdict(list)
    tested = 0
    for order in possible_starters():
        tested += 1
        signature = 0
        for e in windows(order):
            if signature & bits[e]:
                break
            signature |= bits[e]
        else:
            by_signature[signature].append(order)
    # Partition by the signature that contains the first edge orbit, then by
    # the signature containing the first uncovered orbit. The last is forced.
    all_bits = (1 << 30) - 1
    containing = [[s for s in by_signature if s & (1 << j)] for j in range(30)]
    systems = set()
    partitions = 0
    for a in containing[0]:
        rest = all_bits ^ a
        pivot = (rest & -rest).bit_length() - 1
        for b in containing[pivot]:
            if a & b:
                continue
            c = rest ^ b
            if c in by_signature:
                partitions += 1
                for triple in product(by_signature[a], by_signature[b], by_signature[c]):
                    systems.add(tuple(sorted(triple)))
    return systems, tested, len(by_signature), partitions


def normalizer_classes(systems):
    # Quotient by translations leaves F_7^* x Sym({7,8,9}).
    unseen = set(systems)
    classes = []
    while unseen:
        sample = next(iter(unseen))
        orbit = set()
        for a, fixed in product(range(1, P), permutations(range(7, 10))):
            mapping = tuple((a*x) % P for x in range(P)) + fixed
            image = [normalize_orbit(tuple(mapping[v] for v in s)) for s in sample]
            orbit.add(tuple(sorted(image)))
        if not orbit <= unseen:
            raise ValueError('group image outside its orbit')
        unseen.difference_update(orbit)
        classes.append((min(orbit), len(orbit)))
    return sorted(classes)


def develop(starters):
    return {normalize_order(tuple(shift(v, t) for v in s))
            for s in starters for t in range(P)}


def automorphism_order(system):
    # An automorphism takes a particular constituent to another constituent.
    # A choice of image, origin and direction determines all ten vertex images.
    source = min(system)
    total = 0
    for target, first, sign in product(system, range(N), (1, -1)):
        mapping = [None] * N
        for i, v in enumerate(source):
            mapping[v] = target[(first + sign*i) % N]
        if all(normalize_order(tuple(mapping[v] for v in s)) in system for s in system):
            total += 1
    return total


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--list', action='store_true')
    args = parser.parse_args()
    systems, tested, signatures, partitions = enumerate_systems()
    print('Cycle orbits examined, admissible signatures, signature partitions:', tested, signatures, partitions)
    print('Decompositions for the specified subgroup:', len(systems))
    classes = normalizer_classes(systems)
    print('Full isomorphism classes:', len(classes))
    group_sizes = Counter()
    stabilizers = Counter()
    # Validate the printed witness independently of its place in the count.
    witness = [(0, 1, 3, 8, 2, 7, 5, 6, 4, 9), (0, 1, 9, 7, 6, 3, 5, 2, 4, 8),
               (0, 1, 2, 4, 7, 6, 8, 9, 3, 5)]
    normalized_witness = tuple(sorted(normalize_orbit(s) for s in witness))
    if normalized_witness not in systems:
        raise ValueError('printed witness missing from census')
    all_edges = {k: Counter(combinations(range(N), k)) for k in (4, 6)}
    for k in (4, 6):
        if Counter(e for s in develop(witness) for e in windows(s, k)) != all_edges[k]:
            raise ValueError('incorrect printed witness', k)
    for starters, size in classes:
        system = develop(starters)
        for k in (4, 6):
            if Counter(e for s in system for e in windows(s, k)) != all_edges[k]:
                raise ValueError('edges do not form a partition', k, starters)
        aut = automorphism_order(system)
        group_sizes[aut] += 1
        stabilizers[252 // size] += 1
        if args.list:
            print('Aut', aut, 'normalizer orbit size', size, 'starters', starters)
    print('Classes by full automorphism order:', dict(sorted(group_sizes.items())))
    print('Classes by stabilizer in the normalizer:', dict(sorted(stabilizers.items())))
    if (tested, signatures, partitions, len(systems)) != (25920, 5958, 2556, 5004):
        raise ValueError('enumeration disagrees with the stated counts')
    if group_sizes != {7: 139} or stabilizers != group_sizes:
        raise ValueError('classification disagrees with the stated groups')


if __name__ == '__main__':
    main()
