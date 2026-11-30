from fractions import Fraction as F
from itertools import combinations
M = 'vwxyz'
SUBS = [''.join(c) for r in range(6) for c in combinations(M, r)]
L = lambda k: (lambda S: len(S) == k)

def ranker(*tests):  # tier = index of first test passed; lower tier = better
    return {S: next(i for i, f in enumerate(tests) if f(S)) for S in SUBS}

alice = ranker(L(5), L(4), lambda S: S in ('vwx', 'vwy', 'vwz'), lambda S: S == 'vw',
               lambda S: S == 'xyz', L(3), L(2), L(1), L(0))
bob = ranker(L(5), L(4), lambda S: len(S) == 3 and S != 'xyz',
             lambda S: len(S) == 2 and ('v' in S) != ('w' in S), lambda S: S == 'xyz',
             lambda S: S == 'vw', lambda S: S == 'w', lambda S: S == 'v', L(2), L(1), L(0))
for R in (alice, bob):  # strictly monotone
    assert all(R[T] < R[S] for S in SUBS for T in SUBS if set(S) < set(T))

def is_ce(A, p, a, b):
    B = ''.join(g for g in M if g not in A)
    cost = lambda S: sum(p[g] for g in S)
    return (cost(A) <= a and cost(B) <= b
            and all(cost(S) > a for S in SUBS if alice[S] < alice[A])
            and all(cost(S) > b for S in SUBS if bob[S] < bob[B]))

a = F(100)
rule = lambda b: dict(v=a / 2, w=a / 2, x=b / 3, y=b / 3, z=b / 3)
assert all(is_ce('vw', rule(F(k)), a, F(k)) for k in range(51, 75))
assert not is_ce('vw', rule(F(50)), a, F(50))
assert not is_ce('vw', rule(F(75)), a, F(75))

pairs = [S for S in SUBS if len(S) == 2 and bob[S] < bob['xyz']]
cover = {g: sum(g in S for S in pairs) for g in M}
muA, muB = max(cover[g] for g in 'vw'), max(cover[g] for g in 'xyz')
assert (len(pairs), muA, muB) == (6, 3, 2)
blocked = lambda b: len(pairs) * b >= muA * a + muB * b
assert all(blocked(F(k)) for k in range(75, 100)) and not blocked(F(74))
print('vw|xyz is a CE for 51..74; blocked from b/a =', muA * a / (len(pairs) - muB) / a)
