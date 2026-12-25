# independent check of the 12-element example: axioms, D-classes, and the forced collision in any ring
import itertools
from fractions import Fraction

th = lambda j, i, c: ([1, 0, 2][c] if (i, j) == (1, 1) else c)  # involution, so its own inverse
S = [(t, i, c) for t in 'AB' for i in range(2) for c in range(3)]


def meet(x, y):
    if x[0] == y[0]:
        return x
    return ('B', y[1], th(y[1], x[1], x[2])) if x[0] == 'A' else x


def join(x, y):
    if x[0] == y[0]:
        return y
    return ('A', x[1], th(y[1], x[1], y[2])) if x[0] == 'A' else y


for op in (meet, join):
    assert all(op(op(x, y), z) == op(x, op(y, z)) for x, y, z in itertools.product(S, repeat=3))
    assert all(op(x, x) == x for x in S)
for x, y in itertools.product(S, repeat=2):
    assert meet(x, join(x, y)) == x == meet(join(y, x), x) == join(x, meet(x, y)) == join(meet(y, x), x)
D = lambda x, y: meet(meet(x, y), x) == x and meet(meet(y, x), y) == y
assert all(D(x, y) == (x[0] == y[0]) for x, y in itertools.product(S, repeat=2))
# linear consequences of f(x v y) = f(x)+f(y)-f(x ^ y) and of the cubic join, over the integers
for cubic in (False, True):
    rows = []
    for x, y in itertools.product(S, repeat=2):
        r = [Fraction(0)] * 12
        add = lambda z, k: r.__setitem__(S.index(z), r[S.index(z)] + k)
        add(join(x, y), 1); add(x, -1); add(y, -1)
        if cubic:
            add(meet(y, x), -1); add(meet(meet(x, y), x), 1); add(meet(meet(y, x), y), 1)
        else:
            add(meet(x, y), 1)
        rows.append(r)
    # row reduce
    piv, rank = [], 0
    for col in range(12):
        p = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if p is None:
            continue
        rows[rank], rows[p] = rows[p], rows[rank]
        rows[rank] = [v / rows[rank][col] for v in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                k = rows[i][col]; rows[i] = [a - k * b for a, b in zip(rows[i], rows[rank])]
        piv.append(col); rank += 1

    def forced(u, v):
        t = [Fraction(0)] * 12
        t[S.index(u)] += 1; t[S.index(v)] -= 1
        for r, c in zip(rows, piv):
            if t[c]:
                k = t[c]; t = [a - k * b for a, b in zip(t, r)]
        return not any(t)

    col = [(u, v) for u, v in itertools.combinations(S, 2) if forced(u, v)]
    print('cubic' if cubic else 'quadratic', 'rank', rank, 'forced equal:', col)
    assert col
