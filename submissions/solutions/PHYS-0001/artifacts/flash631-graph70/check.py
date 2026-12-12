"""Independent exact distance check of the 70-qubit construction. No compiler needed."""
from itertools import combinations
import json
from pathlib import Path


# Four vertex orbits. An edge (i,j,a) goes from (i,t) to (j,t+a).
EDGES = ((0, 0, 1), (0, 1, 0), (1, 2, 0), (1, 2, 3), (2, 3, 0), (3, 3, 1))
TRIPLES = ((7, 21, 23), (1, 15, 21), (2, 8, 14), (4, 13, 14))
Z_SEEDS = ((0, 7, 29, 36, 42, 49), (0, 14, 34, 55, 62),
           (7, 14, 18, 32, 46, 55), (7, 21, 37, 38, 44, 66),
           (14, 17, 21, 27, 58, 63))


def orbit(seed):
    for t in range(7):
        yield sum(1 << (7*(i//7) + (i+t)%7) for i in seed)


def transpose(rows, n):
    return [sum(((w >> j) & 1) << i for i, w in enumerate(rows)) for j in range(n)]


def remainder(v, pivots):
    while v and v.bit_length() in pivots:
        v ^= pivots[v.bit_length()]
    return v


def basis(rows):
    pivots = {}
    for v in rows:
        w = remainder(v, pivots)
        if w:
            pivots[w.bit_length()] = w
    return pivots


def collisions(cols):
    first = {}
    for size in range(4):
        for s in combinations(range(70), size):
            word = syn = 0
            for i in s:
                word |= 1 << i
                syn ^= cols[i]
            v = word ^ first.setdefault(syn, word)
            if v:
                yield v


def sector(check, stabilizers, support, name):
    cols = transpose(check, 70)
    pivots = basis(stabilizers)
    short = basis(collisions(cols))
    assert len(short) == len(pivots)
    assert all(not remainder(w, pivots) for w in short.values())
    v = sum(1 << j for j in support)
    assert v.bit_count() == 7 and remainder(v, pivots)
    assert all((v & row).bit_count() % 2 == 0 for row in check)
    print(name, 'distance 7, short-word rank', len(short), 'logical support', support)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    seeds = [(7*i, 7*j+a) for i, j, a in EDGES] + list(TRIPLES)
    x = transpose([col for seed in seeds for col in orbit(seed)], 28)
    z = [row for seed in Z_SEEDS for row in orbit(seed)]
    payload = json.loads(Path(__file__).with_name('code.json').read_text(encoding='utf-8'))
    for name, rows in [('H_X', x), ('H_Z', z)]:
        assert payload[name] == [[(w >> j) & 1 for j in range(70)] for w in rows]
        assert max(w.bit_count() for w in rows) == 6
    assert all((a & b).bit_count() % 2 == 0 for a in x for b in z)
    assert (len(basis(x)), len(basis(z))) == (28, 32)
    sector(x, z, [0, 1, 2, 3, 4, 5, 6], 'Z')
    sector(z, x, [1, 26, 29, 36, 43, 56, 57], 'X')
    print('Verified [[70,10,7]], X and Z ranks 28 and 32, maximum check weight 6')


if __name__ == '__main__':
    main()
