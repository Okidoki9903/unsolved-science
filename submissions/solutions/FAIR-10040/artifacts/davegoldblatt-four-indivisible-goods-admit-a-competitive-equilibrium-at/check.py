from fractions import Fraction as F
from itertools import combinations
G = range(4)
SUBS = [S for r in range(5) for S in combinations(G, r)]

def is_ce(bundles, prices, incomes):
    # count-only valuations: any bundle with more goods is strictly better
    assert sorted(g for B in bundles for g in B) == list(G)
    cost = lambda S: sum(prices[g] for g in S)
    return all(cost(B) <= t and all(cost(S) > t for S in SUBS if len(S) > len(B))
               for B, t in zip(bundles, incomes))

def candidates(t):
    n, a, b = len(t), t[0], t[1]
    c = t[2] if n > 2 else 0
    d = t[3] if n > 3 else 0
    pad = lambda bs: bs + [()] * (n - len(bs))
    yield '2,2', pad([(0, 1), (2, 3)]), [a / 2, a / 2, b / 2, b / 2]
    yield '3,1', pad([(0, 1, 2), (3,)]), [a / 3, a / 3, a / 3, b]
    if n > 2:
        yield '2,1,1', pad([(0, 1), (2,), (3,)]), [a / 2, a / 2, b, c]
    if n > 3:
        yield '1,1,1,1', pad([(0,), (1,), (2,), (3,)]), [a, b, c, d]

def find_ce(t):
    t = sorted(t, reverse=True)
    for name, bundles, prices in candidates(t):
        if is_ce(bundles, prices, t):
            return name, prices
    return None

def equal_price_ok(t, m=4):
    qs = sorted({x / j for x in t for j in range(1, m + 2)})
    pts = qs + [(u + v) / 2 for u, v in zip(qs, qs[1:])] + [qs[-1] + 1]
    return any(sum(x // q for x in t) == m for q in pts)

count = 0
for n, top in [(2, 30), (3, 20), (4, 16), (5, 12)]:
    for combo in combinations(range(top, 0, -1), n):
        assert find_ce([F(x) for x in combo]), combo
        count += 1
assert count == 4187
assert find_ce([F(x) for x in (160, 130, 90, 66)]) == ('2,1,1', [80, 80, 130, 90])
assert not equal_price_ok([F(3), F(2)]) and find_ce([F(3), F(2)])[0] == '2,2'
print(count, 'distinct-income vectors checked; every one has a CE')
