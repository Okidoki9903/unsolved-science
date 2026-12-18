from fractions import Fraction as F
from itertools import combinations
vals = [9, 7, 4, 2, 1]  # hypothetical additive values of agent 1; agent 2 counts goods
m = len(vals)
G = range(m)
SUBS = [frozenset(S) for r in range(m + 1) for S in combinations(G, r)]
u1 = lambda S: sum(vals[g] for g in S)

def is_ce(A, p, a, b):
    B = frozenset(G) - A
    cost = lambda S: sum(p[g] for g in S)
    return (cost(A) <= a and cost(B) <= b
            and all(cost(S) > a for S in SUBS if u1(S) > u1(A))
            and all(cost(S) > b for S in SUBS if len(S) > len(B)))

def equal_price_ce(a, b):
    for k in range(m + 1):
        lo = max(a / (k + 1), b / (m - k + 1))
        q = min(([a / k] if k else []) + ([b / (m - k)] if k < m else []))
        if lo < q:
            A = frozenset(sorted(G, key=lambda g: -vals[g])[:k])
            return A, [q] * m
    return None

b = F(100)
special = {F(j, m + 1 - j) for j in range(1, m + 1)}
fails = []
for x in range(1, 601):
    a = F(x)
    r = equal_price_ce(a, b)
    assert (r is None) == (a / b in special), x
    if r:
        assert is_ce(*r, a, b)
    else:
        fails.append(x)
assert fails == [20, 50, 100, 200, 500]
assert is_ce(frozenset({0, 1, 2}), [F(200, 3)] * 3 + [F(50)] * 2, F(200), b)
print('common-price rule fails only at a =', fails, '; unequal prices still clear at a = 200')
