#!/usr/bin/env python3
"""Independent recount of the enumeration layer (no code shared with zq.cpp / zq_v1_z13x5.cpp).

Setting: N*M qubits, M blocks of Z_N. "Low word" = non-zero binary word of weight <= 6.
X = set of diagonal-shift orbits of low words.
Gamma = Z_N^M x| (Z_N^* x S_M): per-block shifts, multipliers x -> u*x, block permutations.

Printed quantities:
  A. |X| from binomials, and from necklace counts.
  B. number of ordered pairs (O1, O2) in X x X with #blocks(O2) >= #blocks(O1)   [closed form]
     and the same with the extra condition "at most one block empty in both".
  C. number of Gamma-orbits on X                                               [Burnside]
  D. number of Gamma-orbits on the pairs of B, with and without the extra condition [Burnside]

Burnside details. h = (s, u, pi) in Gamma. For a cycle c of pi of length L the return map on Z_N is
x -> u^L x + sigma_c. If u^L != 1 it has one fixed point and (N-1)/ord(u^L) cycles of length ord(u^L);
if u^L = 1 it is the identity (sigma_c = 0) or an N-cycle (sigma_c != 0, no fixed low word touches c).
An orbit O in X is fixed by h iff h*tau_t fixes a word of O for exactly one diagonal shift tau_t, so
#fixed orbits with support B = (1/N) * sum_t #words with support B fixed by h*tau_t.
For u != 1 with u^L = 1 the shift t does not move sigma_c; for u = 1 it moves it by L*t.

Usage: python3 check_counts.py N M [W]   (N prime, W < N; e.g. "13 5" or "11 6"; W defaults to 6)
"""
import sys, itertools
from fractions import Fraction
from math import comb, factorial

N = int(sys.argv[1]) if len(sys.argv) > 1 else 13
M = int(sys.argv[2]) if len(sys.argv) > 2 else 5
W = int(sys.argv[3]) if len(sys.argv) > 3 else 6


def pmul(a, b):
    r = [0] * (W + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y and i + j <= W:
                    r[i + j] += x * y
    return r


def ppow_cycles(lengths):
    """generating polynomial (by weight) of unions of cycles with the given lengths"""
    p = [1] + [0] * W
    for l in lengths:
        q = [0] * (W + 1)
        q[0] = 1
        if l <= W:
            q[l] = 1
        p = pmul(p, q)
    return p


# ---------- A, B: closed forms ----------
low_total = sum(comb(N * M, w) for w in range(1, W + 1))
assert low_total % N == 0
print(f"N={N} M={M}")
print("A. low words:", low_total, " shift orbits |X| =", low_total // N)

# words with support exactly a given set of s blocks
one_block = [0] + [comb(N, w) for w in range(1, W + 1)]  # non-empty subset of one block
cnt_s = {}
for s in range(1, M + 1):
    p = [1] + [0] * W
    for _ in range(s):
        p = pmul(p, one_block)
    assert sum(p) % N == 0
    cnt_s[s] = sum(p) // N  # shift orbits with a fixed support of s blocks
assert sum(comb(M, s) * cnt_s[s] for s in cnt_s) == low_total // N
pairs_all = 0
pairs_le1 = 0
blocks = range(M)
subsets = [frozenset(c) for s in range(1, M + 1) for c in itertools.combinations(blocks, s)]
for B1 in subsets:
    for B2 in subsets:
        if len(B2) >= len(B1):
            v = cnt_s[len(B1)] * cnt_s[len(B2)]
            pairs_all += v
            if len(B1 | B2) >= M - 1:
                pairs_le1 += v
print("B. ordered orbit pairs, #blocks(O2) >= #blocks(O1):", pairs_all)
print("B. ... and at most one common empty block:        ", pairs_le1)


# ---------- C, D: Burnside ----------
def mult_order(a):
    o, x = 1, a % N
    while x != 1:
        x = x * a % N
        o += 1
    return o


def cycles_of(pi):
    seen = [False] * M
    out = []
    for i in range(M):
        if not seen[i]:
            c = []
            j = i
            while not seen[j]:
                seen[j] = True
                c.append(j)
                j = pi[j]
            out.append(tuple(c))
    return out


def accumulate(fB, weight, acc):
    """fB: dict {frozenset of blocks: number of fixed orbits with that support}; weight: number of group elements"""
    tot1 = sum(fB.values())
    items = list(fB.items())
    t_all = 0
    t_le1 = 0
    for B1, v1 in items:
        for B2, v2 in items:
            if len(B2) >= len(B1):
                t_all += v1 * v2
                if len(B1 | B2) >= M - 1:
                    t_le1 += v1 * v2
    acc[0] += weight * tot1
    acc[1] += weight * t_all
    acc[2] += weight * t_le1


acc = [Fraction(0), Fraction(0), Fraction(0)]
group_order = N ** M * (N - 1) * factorial(M)
elements = 0
for pi in itertools.permutations(range(M)):
    cyc = cycles_of(pi)
    m = len(cyc)
    for u in range(1, N):
        if u != 1:
            # per cycle: generic (u^L != 1) or special (u^L == 1; sigma zero / non-zero)
            info = []
            for c in cyc:
                L = len(c)
                a = pow(u, L, N)
                if a != 1:
                    o = mult_order(a)
                    poly = ppow_cycles([L] + [L * o] * ((N - 1) // o))
                    info.append(("G", poly, N ** L))
                else:
                    poly = ppow_cycles([L] * N)
                    info.append(("S", poly, N ** (L - 1)))
            special = [i for i, x in enumerate(info) if x[0] == "S"]
            for zeros in itertools.product([0, 1], repeat=len(special)):
                weight = 1
                usable = []
                zmap = dict(zip(special, zeros))
                for i, (kind, poly, mult) in enumerate(info):
                    if kind == "G":
                        weight *= mult
                        usable.append(poly)
                    elif zmap[i]:
                        weight *= mult
                        usable.append(poly)
                    else:
                        weight *= mult * (N - 1)
                        usable.append(None)
                fB = {}
                idx = [i for i in range(m) if usable[i] is not None]
                for r in range(1, len(idx) + 1):
                    for sub in itertools.combinations(idx, r):
                        p = [1] + [0] * W
                        for i in sub:
                            q = list(usable[i])
                            q[0] = 0  # non-empty on this cycle
                            p = pmul(p, q)
                        v = sum(p)
                        if v:
                            fB[frozenset(b for i in sub for b in cyc[i])] = v
                elements += weight
                accumulate(fB, weight, acc)
        else:
            # u = 1: sigma_c in Z_N for every cycle; write sigma_c = -L_c * t_c. A word with support on the
            # cycle set S is fixed by h*tau_t iff t_c = t for all c in S. Enumerate the set partition of the
            # cycles induced by c -> t_c.
            polys = [ppow_cycles([len(c)] * N) for c in cyc]
            base = 1
            for c in cyc:
                base *= N ** (len(c) - 1)
            wS = {}
            for r in range(1, m + 1):
                for sub in itertools.combinations(range(m), r):
                    p = [1] + [0] * W
                    for i in sub:
                        q = list(polys[i])
                        q[0] = 0
                        p = pmul(p, q)
                    wS[sub] = sum(p)
            # all maps cycles -> Z_N, grouped by kernel partition (restricted growth strings)
            def rgs(n):
                def rec(i, cur, mx):
                    if i == n:
                        yield tuple(cur)
                        return
                    for v in range(mx + 2):
                        cur.append(v)
                        yield from rec(i + 1, cur, max(mx, v))
                        cur.pop()
                yield from rec(0, [], -1)
            for lab in rgs(m):
                nb = max(lab) + 1
                if nb > N:
                    continue
                nmaps = 1
                for i in range(nb):
                    nmaps *= (N - i)
                weight = base * nmaps
                fB = {}
                for sub, v in wS.items():
                    if v and len(set(lab[i] for i in sub)) == 1:
                        fB[frozenset(b for i in sub for b in cyc[i])] = Fraction(v, N)
                elements += weight
                accumulate(fB, weight, acc)
assert elements == group_order, (elements, group_order)
res = [a / group_order for a in acc]
assert all(r.denominator == 1 for r in res), res
print("group order |Gamma| =", group_order)
print("C. Gamma-classes of low-word orbits:", res[0])
print("D. Gamma-classes of ordered pairs, #blocks(O2) >= #blocks(O1):", res[1])
print("D. ... and at most one common empty block:                    ", res[2])
