"""Rule out minimum distance at least five on the first binary length-16 axis."""
from collections import Counter
from itertools import combinations, permutations

import numpy as np


def require(test):
    if not test:
        raise AssertionError("Unexpected enumeration result")


def rank(rows):
    pivots = [0] * 16
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if pivots[i]:
                x ^= pivots[i]
            else:
                pivots[i] = x
                break
    return sum(bool(v) for v in pivots)


def sums(rows):
    out = [0]
    for v in rows:
        out += [x ^ v for x in out]
    return out


def residual(columns):
    words = [j for j, value in enumerate(sums(columns)) if value == 0]
    basis = []
    for x in sorted(words, key=int.bit_count):
        if rank(basis + [x]) > len(basis):
            basis.append(x)
    require(len(basis) == 7 and basis[0].bit_count() == basis[1].bit_count() == 3
            and (basis[0] ^ basis[1]).bit_count() == 4)
    return sums(basis)


def lifts(E):
    # Each value is a representative in F_2^6 / <111111> with top bit zero.
    allowed = [{z for z in range(32) if (z.bit_count() + y.bit_count()) % 2 == 0
                and y.bit_count() + min(z.bit_count(), 6-z.bit_count()) >= 6}
               for y in E]
    # The zero-word fiber is the span of 111111, with minimum nonzero weight 6.
    def visit(u):
        n = len(u)
        if n == 128:
            yield u
            return
        for z in sorted(allowed[n]):
            if all((z ^ t) in allowed[n+j] for j, t in enumerate(u)):
                yield from visit(u + [z ^ t for t in u])

    # The first two triples map to distinct unordered 3+3 partitions.
    require(all(v in allowed[j] for j, v in [(1, 7), (2, 11), (3, 12)]))
    return list(visit([0, 7, 11, 12]))


def orbit(columns, E, u):
    # Act on the residual by invertible maps preserving its check columns.
    six = [[min(v, 63 ^ v) for v in sums([1 << j for j in p[:5]])]
           for p in permutations(range(6))]
    seen = set()
    for images in permutations(range(1, 16), 4):
        if rank(images) < 4:
            continue
        linear = sums(images)
        if {linear[v] for v in columns} != set(columns):
            continue
        p = [columns.index(linear[v]) for v in columns]
        def permute(x):
            return sum(((x >> j) & 1) << k for j, k in enumerate(p))
        vals = [u[E.index(permute(E[1 << i]))] for i in range(7)]
        for act in six:
            if act[vals[0]] == 7 and act[vals[1]] == 11:
                seen.add(tuple(act[x] for x in vals))
    return seen


def classify():
    for missing in [(1, 2, 4, 8), (1, 2, 4, 7), (1, 2, 3, 4)]:
        columns = [j for j in range(1, 16) if j not in missing]
        E = residual(columns)
        L = lifts(E)
        print("Omitted check columns", missing, "normalized lifts", len(L))
        if missing != (1, 2, 3, 4):
            require(not L)
    require(len(L) == 192)
    u = L[0]
    require(orbit(columns, E, u) == {tuple(t[1 << j] for j in range(7)) for t in L})
    words = [(y << 6) | (z ^ v) for v in (0, 63) for y, z in zip(E, u)]
    require(Counter(map(int.bit_count, words)) == {0:1, 6:68, 8:85, 10:68, 12:34})
    return words


def seeds(W):
    # Canonical least representatives identify the quotient by each 2-space.
    points = np.arange(256, dtype=np.int16)
    planes = np.array([(a, b, a ^ b) for a, b in combinations(range(1, 256), 2)
                       if (a ^ b) > b], dtype=np.int16)
    high = W >= 8
    for i in range(0, len(planes), 128):
        batch = planes[i:i+128]
        x, y, z = (v[:, None] ^ points for v in batch.T)
        tab = np.minimum(np.minimum(points, x), np.minimum(y, z))
        eligible = (tab == points) & high & high[x] & high[y] & high[z]
        for j in np.flatnonzero(eligible.sum(axis=1) >= 6):
            a, b, c = batch[j].tolist()
            u = np.flatnonzero(eligible[j]).tolist()
            quotient = tab[j].tolist()
            pairs = [(x, y, quotient[x ^ y]) for x, y in combinations(u, 2)
                     if quotient[x ^ y] > y and quotient[x ^ y] in u]
            for p, q in combinations(pairs, 2):
                if set(p).isdisjoint(q):
                    yield (a, b, c), p, q


# All nonzero linear functions on a 4-dimensional quotient.
forms = np.array([[(i & j).bit_count() % 2 for i in range(16)]
                  for j in range(1, 16)], dtype=bool)


def outer_cosets(W, seed):
    (a, b, c), p, q = seed
    Y = np.array(sums([*p[:2], *q[:2]]))
    H = set(sums([a, b, *p[:2], *q[:2]]))
    require(len(H) == 64)
    t = next(i for i in range(256) if i not in H)
    s = next(i for i in range(256) if i not in H and (i ^ t) not in H)
    for r in (t, s, t ^ s):
        w = W[(Y ^ r)[:, None] ^ np.array([0, a, b, c])]
        good6 = (w >= 6).all(axis=1)
        for j in (1, 2, 3):
            high = w >= 8
            good8 = (high & high[:, np.arange(4) ^ j]).any(axis=1)
            if (((good6 | forms).all(axis=1) & (good8 | ~forms).all(axis=1)).any()
                or ((good6 | ~forms).all(axis=1) & (good8 | forms).all(axis=1)).any()):
                yield True
                break
        else:
            yield False


def check(R):
    # An explicit witness in the slice rank profile, checked by the same tests.
    source = ((3, 160, 163), (13, 113, 124), (45, 93, 112))
    require(source in list(seeds(R)) and all(outer_cosets(R, source)))
    code = classify()
    for j in range(17):
        W = np.array([v.bit_count() - ((v >> j) & 1) for v in code])
        counts = Counter(sum(outer_cosets(W, seed)) for seed in seeds(W))
        require(counts == {0:144, 1:12})
    print("All 17 punctures checked. Per puncture, 144 seeds pass zero outer cosets, 12 pass one.")
    print("PASS  Any length-16 decomposition has a weight-four word on the first axis.")
