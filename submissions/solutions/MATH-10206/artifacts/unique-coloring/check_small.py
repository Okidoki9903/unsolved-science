"""Direct minimax check of the palette-lifting theorem on small simple graphs."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations


def graphs_by_order(maximum):
    """Augment each unlabeled graph by every possible neighborhood; canonize."""
    representatives = {0}
    yield 1, representatives
    for n in range(2, maximum + 1):
        edges = [(i, j) for j in range(n) for i in range(j)]
        bit = {e: 1 << t for t, e in enumerate(edges)}
        candidates = {g | (s << (len(edges) - n + 1))
                      for g in representatives for s in range(1 << (n-1))}
        representatives = set()
        mappings = [tuple(bit[tuple(sorted((p[i], p[j])))] for i, j in edges)
                    for p in permutations(range(n))]
        while candidates:
            graph = min(candidates)
            representatives.add(graph)
            present = [i for i in range(len(edges)) if graph & (1 << i)]
            candidates.difference_update(sum(p[i] for i in present) for p in mappings)
        yield n, representatives


def partitions(n, adjacent):
    """Count unlabeled partitions into independent sets, with early cap at 2."""
    hist = Counter()

    def assign(v, sets):
        if v == n:
            hist[len(sets)] = min(2, hist[len(sets)] + 1)
            return
        for i, group in enumerate(sets):
            if not group & adjacent[v]:
                assign(v + 1, sets[:i] + (group | (1 << v),) + sets[i+1:])
        assign(v + 1, sets + (1 << v,))

    assign(0, ())
    return hist


def alice_wins(n, adjacent, q):
    """Direct Alice-exists/Bob-for-all minimax, using the literal q colors."""
    @lru_cache(None)
    def evaluate(position):
        if -1 not in position:
            return True
        choices = []
        for v in range(n):
            if position[v] != -1:
                continue
            forbidden = {position[w] for w in range(n) if adjacent[v] & (1 << w)}
            colors = [c for c in range(q) if c not in forbidden]
            if not colors:
                return False
            choices.extend((v, c) for c in colors)
        values = (evaluate(position[:v] + (c,) + position[v+1:]) for v, c in choices)
        return (any if (n-position.count(-1)) % 2 == 0 else all)(values)
    return evaluate((-1,) * n)


def main():
    totals = Counter()
    nontrivial = Counter()
    for n, graphs in graphs_by_order(6):
        if len(graphs) != [1, 2, 4, 11, 34, 156][n-1]:
            raise ValueError('unlabeled graph census', n, len(graphs))
        for g in graphs:
            adjacent = [0] * n
            for i, (v, w) in enumerate((v, w) for w in range(n) for v in range(w)):
                if g & (1 << i):
                    adjacent[v] |= 1 << w
                    adjacent[w] |= 1 << v
            h = partitions(n, adjacent)
            k = min(h)
            if h[k] != 1:
                continue
            totals['unique'] += 1
            if not alice_wins(n, adjacent, k):
                continue
            totals['win at chi'] += 1
            delta = max(d.bit_count() for d in adjacent)
            for q in range(k + 1, delta + 1):
                totals['larger palettes below degree bound'] += 1
                if not alice_wins(n, adjacent, q):
                    raise ValueError('unexpected outcome', n, g, k, q)
                nontrivial[n,k,q] += 1
        print('order', n, 'unlabeled graphs', len(graphs))
    print('counts', dict(totals))
    print('larger-palette checks (order, chi, q)', dict(sorted(nontrivial.items())))


if __name__ == '__main__':
    main()
