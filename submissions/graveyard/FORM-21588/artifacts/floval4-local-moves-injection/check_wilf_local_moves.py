#!/usr/bin/env python3
"""
FORM-21588 (Wilf partitions, distinct multiplicities) - dead-end evidence, standard library only.

Open question (Fill-Janson-Ward 2012, Section "Open Problems", attributed to D. S. Newman):
give a proof that f(n) = #{partitions of n whose part multiplicities are pairwise distinct}
(OEIS A098859) is nondecreasing.

Natural attempt: an injection T(n) -> T(n+1) built from one-step moves that add 1:
  U    : add one part 1
  R(p) : replace one copy of part p by p+1
  U*   : sigma-conjugate of U, where sigma swaps parts and multiplicities
         (= R(q) for the unique part q of multiplicity 1; = U if there is none)

This script checks, exactly:
  1. f(n) matches OEIS A098859 for n <= 48 and is nondecreasing for n <= N.
  2. Obstruction: 1^2 3^3 (n = 11) has NO valid image under U or any R(p),
     so no injection made only of one-step moves exists.
  3. U and U* each fail on many partitions; "U, else U*" covers all but 1-5% of T(n),
     but is not injective: first collision at n = 13 (1 + 3^4 and 1^2 2 3^3 -> 1^2 3^4).
  4. (--matching) For every n <= M, the smallest D such that an injection T(n) -> T(n+1)
     exists using only pairs at multiset distance <= D (distance = size of the symmetric
     difference of the part multisets). Observed: D <= 4 for all n <= 32.

Usage: python check_wilf_local_moves.py [--n 45] [--matching 32]
"""
from __future__ import annotations

import argparse
import sys
from collections import Counter

OEIS_A098859 = [1, 1, 2, 2, 4, 5, 7, 10, 13, 15, 21, 28, 31, 45, 55, 62, 82, 105, 116, 153, 172,
                208, 251, 312, 341, 431, 492, 588, 676, 826, 905, 1120, 1249, 1475, 1676, 2003,
                2187, 2625, 2922, 3409, 3810, 4481, 4910, 5792, 6382, 7407, 8186, 9527, 10434]


def wilf_partitions(n):
    """All Wilf partitions of n as frozensets of (part, multiplicity)."""
    out = []

    def rec(rest, pmin, mults, cur):
        if rest == 0:
            out.append(frozenset(cur))
            return
        for p in range(pmin, rest + 1):
            for m in range(1, rest // p + 1):
                if m not in mults:
                    rec(rest - p * m, p + 1, mults | {m}, cur + ((p, m),))

    rec(n, 1, frozenset(), ())
    return out


def is_wilf(lam):
    ms = [m for _, m in lam]
    return len(set(ms)) == len(ms)


def add_one(lam):
    d = dict(lam)
    d[1] = d.get(1, 0) + 1
    return frozenset(d.items())


def bump(lam, p):
    d = dict(lam)
    d[p] -= 1
    if d[p] == 0:
        del d[p]
    d[p + 1] = d.get(p + 1, 0) + 1
    return frozenset(d.items())


def u_star(lam):
    for p, m in lam:
        if m == 1:
            return bump(lam, p)
    return add_one(lam)


def show(lam):
    return " ".join(f"{p}^{m}" if m > 1 else f"{p}" for p, m in sorted(lam))


def multiset(lam):
    c = Counter()
    for p, m in lam:
        c[p] += m
    return c


def dist(a, b):
    return sum(((a - b) + (b - a)).values())


def has_injection(A, nbrs):
    match = {}

    def aug(u, seen):
        for v in nbrs[u]:
            if v not in seen:
                seen.add(v)
                if v not in match or aug(match[v], seen):
                    match[v] = u
                    return True
        return False

    sys.setrecursionlimit(100000)
    return all(aug(u, set()) for u in range(len(A)))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, default=45)
    ap.add_argument("--matching", type=int, default=0, help="also compute minimal D up to this n (slow above ~30)")
    a = ap.parse_args()

    T = [wilf_partitions(n) for n in range(a.n + 2)]
    f = [len(t) for t in T]
    print("1. f(n) matches OEIS A098859 for n <= 48:", f[:len(OEIS_A098859)] == OEIS_A098859[:len(f)])
    print(f"   f(n) nondecreasing for n <= {a.n + 1}:", all(f[i] <= f[i + 1] for i in range(a.n + 1)))

    lam = frozenset({(1, 2), (3, 3)})
    imgs = [("U", add_one(lam))] + [(f"R({p})", bump(lam, p)) for p, _ in sorted(lam)]
    print(f"2. Obstruction {show(lam)} (n = 11): valid one-step images =",
          [name for name, img in imgs if is_wilf(img)], "(expected: none)")
    for name, img in imgs:
        print(f"     {name}: {show(img)} -> {'valid' if is_wilf(img) else 'repeated multiplicity'}")

    print("3. n, f(n), #U fails, #U* fails, #both fail, #collisions of 'U else U*', first collision")
    for n in range(1, a.n + 1):
        nu = nus = nb = col = 0
        seen, first = {}, ""
        for lam in T[n]:
            iu, ius = add_one(lam), u_star(lam)
            ou, ous = is_wilf(iu), is_wilf(ius)
            nu += not ou
            nus += not ous
            nb += (not ou) and (not ous)
            img = iu if ou else (ius if ous else None)
            if img is not None:
                if img in seen:
                    col += 1
                    first = first or f"{show(seen[img])} and {show(lam)} -> {show(img)}"
                seen[img] = lam
        print(f"   n={n:>3} f={f[n]:>6} U:{nu:>5} U*:{nus:>5} both:{nb:>4} collisions:{col:>4} {first}")

    if a.matching:
        print("4. minimal D (multiset distance) admitting an injection T(n) -> T(n+1):")
        for n in range(1, a.matching + 1):
            A = [multiset(x) for x in wilf_partitions(n)]
            B = [multiset(x) for x in wilf_partitions(n + 1)]
            dm = [[dist(x, y) for y in B] for x in A]
            for D in range(1, 30):
                nb = [[j for j, d in enumerate(row) if d <= D] for row in dm]
                if all(nb) and has_injection(A, nb):
                    print(f"   n={n:>3}  D={D}", flush=True)
                    break


if __name__ == "__main__":
    main()
