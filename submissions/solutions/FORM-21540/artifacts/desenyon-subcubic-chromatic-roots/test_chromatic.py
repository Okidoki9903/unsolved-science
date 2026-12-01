#!/usr/bin/env python3
"""Independent checks for the FORM-21540 computation (pure Python).
(1) chrompoly.chromatic agrees with brute-force counts of proper k-colourings, k = 0..4, on random graphs of max degree <= 3.
(2) Known polynomials: K4 = q(q-1)(q-2)(q-3); Petersen has P(3) = 120; K_{3,3} has a non-real root of modulus 2.8948 > 2.89.
(3) Schur-Cohn controls: K4 is NOT inside |q| < 3 (root q = 3 on the circle) but is inside |q| < 301/100; K_{3,3} is
    inside |q| < 29/10 and NOT inside |q| < 289/100; (q - 3)(q + 1) is not inside |q| < 3, (q - 2)(q + 1) is.
(schur.py was also cross-checked against numpy root moduli on 3000 random integer polynomials: 0 disagreements.)"""
import pathlib, random, sys, itertools
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from chrompoly import chromatic, _P
from schur import roots_in_disc


def brute(n, E, k):
    cnt = 0
    adj = [[] for _ in range(n)]
    for u, v in E:
        adj[u].append(v); adj[v].append(u)
    col = [-1] * n
    def rec(i):
        nonlocal cnt
        if i == n:
            cnt += 1; return
        for c in range(k):
            if all(col[j] != c for j in adj[i] if j < i):
                col[i] = c; rec(i + 1)
        col[i] = -1
    rec(0)
    return cnt


def ev(p, q):
    return sum(c * q ** i for i, c in enumerate(p))


def rand_subcubic(n, rng):
    deg = [0] * n; E = set()
    for _ in range(4 * n):
        u, v = rng.sample(range(n), 2)
        if deg[u] < 3 and deg[v] < 3 and (min(u, v), max(u, v)) not in E:
            E.add((min(u, v), max(u, v))); deg[u] += 1; deg[v] += 1
    return sorted(E)


ok = True
rng = random.Random(1)
for _ in range(60):
    n = rng.randint(2, 9); E = rand_subcubic(n, rng)
    p = chromatic(n, E); _P.cache_clear()
    for k in range(5):
        if ev(p, k) != brute(n, E, k):
            ok = False; print("MISMATCH", n, E, k)
K4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
pk4 = chromatic(4, K4)
pet = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
k33 = [(i, j) for i in range(3) for j in range(3, 6)]
pk33 = chromatic(6, k33)
checks = {
    "K4 polynomial": pk4 == [0, -6, 11, -6, 1],
    "Petersen P(3) = 120": ev(chromatic(10, pet), 3) == 120,
    "K4 not in |q|<3": not roots_in_disc(pk4, 3),
    "K4 in |q|<301/100": roots_in_disc(pk4, "301/100"),
    "K33 in |q|<29/10": roots_in_disc(pk33, "29/10"),
    "K33 not in |q|<289/100": not roots_in_disc(pk33, "289/100"),
    "(q-3)(q+1) not in |q|<3": not roots_in_disc([-3, -2, 1], 3),
    "(q-2)(q+1) in |q|<3": roots_in_disc([-2, -1, 1], 3),
    "brute-force agreement on 60 random subcubic graphs": ok,
}
for k, v in checks.items():
    print(("PASS " if v else "FAIL ") + k)
sys.exit(0 if all(checks.values()) else 1)
