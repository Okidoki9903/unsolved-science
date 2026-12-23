#!/usr/bin/env python3
"""Order quantifier for Question 4.2 of FORM-20558 (Yuan--He--You, LAA 2015).

The merged solution's dimension-3 sweep is an order-3 statement, while Question
4.2 quantifies over every order m >= 3.  This script closes that quantifier.

Lemma 1 (order lifting).  Let B be an order-3 tensor and define the order-m
tensor A (m >= 3) by a[u][i2..im] = b[u][i2][i3].  Every tuple in S^{m-1} has
its first two entries in S, so the recurrence gives S_k(A,j) = S_k(B,j) for all
k, j; hence gamma_j(A) = gamma_j(B).  Every order-3 example, positive or
negative, therefore embeds in every order m >= 3.  (Checked below on genuine
order-m tensors for m = 3, 4, 5, 6, not on a shortcut.)

Lemma 2 (n = 3, order m >= 4).  For n = 3 and m >= 4 a tuple of length
m-1 >= 3 can exhibit every subset T of S, so the recurrence is
    S_{k+1} = F(S_k),   F(S) = { u : there is a tuple in S^{m-1} with a[u][tuple] > 0 },
and F is a monotone map 2^[3] -> 2^[3] with F(empty) = empty.  Conversely every
such F is realised by a[u][tuple] = 1 iff u in F(set(tuple)), because for
monotone F the union of F(T) over T subset of S equals F(S).
A monotone map is a triple of monotone Boolean functions (one per output bit),
and F(empty) = empty removes only the constant-1 function: Dedekind(3) - 1 = 19
choices per bit, i.e. 19^3 = 6859 maps.  All are enumerated below: 442 are
primitive and none has a non-interval degree set.

At m = 3 a tuple has length 2, so only subsets of size <= 2 are exhibited and
the realisable maps are a proper subset of the 6859 (e.g. F(full) = full is not
realisable at m = 3).  The merged order-3 sweep covers m = 3 directly, and the
6859-map enumeration is a superset check there, so the conclusion is unchanged.

Dimension 2.  gamma_j <= (n-1)^2 + 1 = 2 by Theorem 1.10 of the paper; the
m = 3 and m = 4 sweeps below confirm max gamma = 2 and interval degree sets.
n = 1 is trivial (gamma_1 = 1).

Conclusion: for every order m >= 3 and dimension n, the j-degree set of a
primitive nonnegative tensor is an integer interval exactly when n <= 3.

Run: python3 orders.py     (PASS/FAIL per claim, exit 0 iff all pass)
"""
import sys
from itertools import product

FAIL = []


def check(cond, msg):
    print(("PASS " if cond else "FAIL ") + msg)
    if not cond:
        FAIL.append(msg)


def monotone_boolean_functions():
    """All monotone f: 2^[3] -> {0,1} with f(empty)=0, as 8-bit truth masks."""
    out = []
    for mask in range(256):
        vals = [(mask >> s) & 1 for s in range(8)]
        if vals[0] != 0:
            continue
        ok = True
        for s in range(8):
            for t in range(8):
                if (s & t) == s and vals[s] > vals[t]:
                    ok = False
        if ok:
            out.append(mask)
    return out


BFS = monotone_boolean_functions()
check(len(BFS) == 19, "19 monotone Boolean functions on 3 variables vanish at empty")


def vector_map(bits):
    F = []
    for S in range(8):
        v = 0
        for k in range(3):
            if (BFS[bits[k]] >> S) & 1:
                v |= 1 << k
        F.append(v)
    return F


def gammas_map(F, n=3):
    """gamma_j for the map model: S_1(A,j) = F({j}) (the diagonal), then F."""
    full = (1 << n) - 1
    out = []
    for j in range(n):
        S = F[1 << j]
        seen = set()
        k = 1
        g = None
        while True:
            if S == full:
                g = k
                break
            if S == 0 or S in seen:
                break
            seen.add(S)
            S = F[S]
            k += 1
        out.append(g)
    return out


def is_interval(g):
    if any(x is None for x in g):
        return None
    v = sorted(set(g))
    return v == list(range(v[0], v[-1] + 1))


maps = [vector_map(bits) for bits in product(range(len(BFS)), repeat=3)]
check(len(maps) == 6859, "6859 monotone vector maps with F(empty)=empty")
gs = [gammas_map(F) for F in maps]
primitive = [g for g in gs if all(x is not None for x in g)]
check(len(primitive) == 442, "442 of the 6859 maps are primitive")
check(all(is_interval(g) for g in primitive), "no primitive map has a non-interval degree set")

# --- Lemma 1 on genuine order-m tensors: a[u][i2..im] = b[u][i2][i3].
W = [(0, 1, 1), (1, 0, 0), (1, 3, 3), (2, 2, 2), (2, 3, 0), (3, 1, 1), (3, 2, 2)]
WSET = set(W)


def gammas_order_m(n, m):
    """Direct general-order recurrence with tuples of length m-1."""
    full = (1 << n) - 1

    def step(S):
        ind = tuple(i for i in range(n) if (S >> i) & 1)
        out = 0
        for tup in product(ind, repeat=m - 1):
            for u in range(n):
                if (u, tup[0], tup[1]) in WSET:
                    out |= 1 << u
        return out

    out = []
    for j in range(n):
        S = 0
        for u in range(n):
            if (u, j, j) in WSET:
                S |= 1 << u
        seen = set()
        k = 1
        g = None
        while True:
            if S == full:
                g = k
                break
            if S == 0 or S in seen:
                break
            seen.add(S)
            S = step(S)
            k += 1
        out.append(g)
    return out


for m in (3, 4, 5, 6):
    g = gammas_order_m(4, m)
    check(g == [6, 5, 3, 6], "genuine order m=%d tensor: gamma=(6,5,3,6)" % m)

# --- Dimension 2: exhaustive sweeps at orders 3 and 4.
def gammas_n2(m):
    n = 2
    width = 1 << (m - 1)
    out = []
    for pat in range(1 << (n * width)):
        def val(u, tup):
            idx = 0
            for i in tup:
                idx = idx * 2 + i
            return (pat >> (u * width + idx)) & 1

        gs = []
        for j in range(n):
            S = {u for u in range(n) if val(u, (j,) * (m - 1))}
            seen = set()
            k = 1
            g = None
            while True:
                if len(S) == n:
                    g = k
                    break
                fs = frozenset(S)
                if not S or fs in seen:
                    break
                seen.add(fs)
                S = {u for u in range(n)
                     if any(val(u, tup) for tup in product(S, repeat=m - 1))}
                k += 1
            gs.append(g)
        out.append(tuple(gs))
    return out


for m in (3, 4):
    gs = gammas_n2(m)
    prim = [g for g in gs if all(x is not None for x in g)]
    check(all(max(g) <= 2 for g in prim), "n=2, order m=%d: max gamma <= 2" % m)
    check(all(is_interval(g) for g in prim), "n=2, order m=%d: degree sets are intervals" % m)
    print("   n=2, order m=%d: %d patterns, %d primitive" % (m, len(gs), len(prim)))

print("RESULT:", "ALL CHECKS PASSED" if not FAIL else "%d FAILURE(S)" % len(FAIL))
sys.exit(0 if not FAIL else 1)
