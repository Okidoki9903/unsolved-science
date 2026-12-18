#!/usr/bin/env python3
"""Absorption rigidity of the canonical 4x4 rank-48 scheme.

Proves, in exact rational arithmetic and with the standard library only:

1. The embedded Dumas-Pernet-Sedoglavic canonical scheme multiplies 4x4 matrices.
2. The 48 products u⊗v, the 48 products u⊗w, and the 48 products v⊗w are
   linearly independent. Absorption therefore cannot delete a term: a term
   folds into the others if and only if its product in one pairing lies in the
   span of the rest.
3. The same three product families stay rank 48 modulo 3, 5, 7 and 11.
4. The output factors partition into 16 disjoint triples satisfying
   w_a + s*w_b + t*w_c = 0 with s,t in {±1}. The 16 planes meet only at 0.
5. Every union of two triples has max(rank of its U factors, rank of its V
   factors) = 6. Because the product families are independent, that union has
   a flattening of rank 6, so those six terms cannot be replaced by five.

Strassen squared, built from the repository's 2x2 example, is absorption-rigid
at rank 49 as well.
"""
from __future__ import annotations

from fractions import Fraction
from pathlib import Path

SMS_L = """
48 16 R
1 1 1
1 2 1
1 4 1
2 6 1
2 7 1
2 8 -1
3 9 -1
3 11 1
3 12 -1
4 1 1
4 2 1
4 3 1
4 9 -1
4 10 -1/2
4 11 -1/2
4 13 1
4 14 1/2
4 15 1/2
5 7 -1
5 11 1
5 15 1
6 2 -1
6 3 -1
6 4 1
6 6 1
6 7 1
6 8 -1
6 14 -1
6 15 -1
6 16 1
7 1 -1
7 3 1
7 4 -1
7 5 -1
7 7 1
7 8 -1
7 9 1
7 11 -1
7 12 1
8 12 1
9 1 1/2
9 4 1/2
9 5 1/2
9 7 -1
9 8 1/2
10 14 1
11 2 1
11 3 1
11 4 -1
11 6 1
11 7 1
11 8 -1
11 10 -1
11 11 -1
11 12 1
12 1 1/2
12 4 1/2
12 5 -1/2
12 8 -1/2
12 13 1
13 15 1
14 1 -1
14 2 -1
14 3 -1
14 9 1
14 10 1
14 11 1
14 13 -1
14 14 -1
14 15 -1
15 9 1
15 10 1/2
15 11 -1/2
15 12 1
15 14 -1/2
15 15 -1/2
16 16 1
17 5 -1
17 6 -1
17 7 -1
17 9 1
17 10 1/2
17 11 1/2
17 13 1
17 14 1/2
17 15 1/2
18 1 1
18 2 1
18 3 1
18 5 -1
18 6 -1
18 7 -1
18 13 1
18 14 1
18 15 1
19 1 1/2
19 2 1
19 3 1
19 4 -1/2
19 5 -1/2
19 6 -1
19 7 -1
19 8 1/2
19 13 1
19 14 1
19 15 1
20 1 1
20 2 1
20 3 1
20 5 1
20 6 1
20 7 1
20 9 -1
20 10 -1
20 11 -1
21 2 1
21 3 1
21 4 -1
22 1 1/2
22 4 1/2
22 5 1/2
22 8 1/2
22 9 -1
23 3 -1
23 7 1
23 15 -1
24 7 1
25 1 1/2
25 4 1/2
25 5 1/2
25 7 -1
25 8 1/2
25 9 -1
25 11 1
25 12 -1
25 15 1
26 2 1
27 5 -1
27 9 1
27 13 1
28 1 1/2
28 2 1
28 4 1/2
28 5 1/2
28 8 1/2
29 5 1
29 7 -1
29 8 1
30 1 -1
30 9 1
30 13 -1
31 8 1
32 1 -1/2
32 2 -1
32 3 -1
32 4 1/2
32 5 -1/2
32 6 -1
32 7 -1
32 8 1/2
32 9 1
32 10 1
32 11 1
33 5 -1
33 7 1
33 8 -1
33 9 1
33 11 -1
33 12 1
33 13 1
33 15 -1
33 16 1
34 2 -1
34 3 -1
34 4 1
34 10 1/2
34 11 1/2
34 14 -1/2
34 15 -1/2
35 1 1/2
35 2 1
35 4 1/2
35 5 1/2
35 8 1/2
35 9 -1
35 10 -1
35 12 -1
35 14 1
36 9 1
37 2 1
37 6 -1
37 14 1
38 2 1
38 7 1
38 10 -1/2
38 11 -1/2
38 14 1/2
38 15 -1/2
39 1 1
39 2 1
39 4 1
39 5 1
39 6 1
39 8 1
39 9 -1
39 10 -1
39 12 -1
40 6 -1
40 7 -1
40 8 1
40 10 1/2
40 11 1/2
40 14 1/2
40 15 1/2
41 13 1
42 4 1
43 9 1
43 10 1
43 12 1
44 10 1/2
44 11 1/2
44 14 -1/2
44 15 1/2
45 1 1
45 2 1
45 4 1
45 9 -1
45 10 -1
45 12 -1
45 13 1
45 14 1
45 16 1
46 2 1
46 10 -1
46 14 1
47 5 -1
47 6 -1
47 7 -1
47 9 1
47 10 1
47 11 1
47 13 1
47 14 1
47 15 1
48 1 1
48 2 1
48 4 1
48 5 1
48 7 -1
48 8 1
48 9 -1
48 10 -1/2
48 11 1/2
48 12 -1
48 14 1/2
48 15 1/2
0 0 0

"""
SMS_R = """
48 16 R
1 1 1
1 2 1
1 4 -1
2 6 1
2 7 1
2 8 1
3 9 -1
3 11 1
3 12 1
4 1 1/2
4 3 1/2
4 9 -1
4 13 -1/2
4 15 -1/2
5 7 -1
5 11 1
5 15 1
6 14 1
7 1 -1
7 2 -1
7 3 -1
7 9 1
7 10 1
7 11 1
7 13 1
7 14 1
7 15 1
8 5 1
8 7 -1
8 8 -1
8 9 -1
8 11 1
8 12 1
8 13 -1
8 15 1
8 16 1
9 2 1
9 3 1
9 4 1
9 6 -1/2
9 7 -1
9 8 -1/2
9 10 1/2
9 11 1
9 12 1/2
10 8 1
11 5 -1
11 6 -1
11 7 -1
11 9 1
11 10 1
11 11 1
11 13 1
11 14 1
11 15 1
12 1 -1/2
12 3 1/2
12 4 1
12 13 1/2
12 15 -1/2
13 12 1
14 9 1
15 6 1/2
15 7 1
15 8 1/2
15 9 -1
15 10 -1/2
15 12 1/2
16 16 1
17 1 1/2
17 3 1/2
17 7 -1
17 13 -1/2
17 15 -1/2
18 2 1
19 1 1/2
19 2 1
19 3 1/2
19 13 -1/2
19 15 -1/2
20 1 1
20 2 1
20 3 1
20 5 -1
20 6 -1
20 7 -1
20 9 1
20 10 1
20 11 1
21 9 1
21 10 1
21 12 -1
22 1 -1/2
22 3 1/2
22 4 1
22 5 1
22 7 -1
22 8 -1
22 9 -1
22 11 1
22 12 1
22 13 -1/2
22 15 1/2
23 2 1
23 10 -1
23 14 -1
24 2 1
24 3 1
24 4 1
24 6 -1
24 7 -1
24 8 -1
24 10 1
24 11 1
24 12 1
25 6 -1/2
25 7 -1
25 8 -1/2
25 10 1/2
25 11 1
25 12 1/2
25 15 1
26 1 1
26 2 1
26 4 -1
26 5 -1
26 6 -1
26 8 1
26 9 1
26 10 1
26 12 -1
27 3 -1
27 7 1
27 15 1
28 1 1
28 2 1
28 4 -1
28 5 -1
28 6 -1/2
28 8 1/2
28 9 1
28 10 1/2
28 12 -1/2
29 2 1
29 3 1
29 4 1
30 1 1
30 9 -1
30 13 -1
31 2 -1
31 3 -1
31 4 -1
31 6 1
31 7 1
31 8 1
31 14 1
31 15 1
31 16 1
32 1 1/2
32 2 1
32 3 1/2
32 5 -1
32 6 -1
32 7 -1
32 9 1
32 10 1
32 11 1
32 13 1/2
32 15 1/2
33 15 1
34 1 1/2
34 2 1
34 3 1/2
34 9 -1
34 10 -1
34 12 1
34 13 -1/2
34 14 -1
34 15 -1/2
35 5 1
35 6 1/2
35 8 -1/2
35 9 -1
35 10 -1/2
35 12 1/2
35 13 -1
36 1 1
36 3 -1
36 4 -1
36 5 -1
36 7 1
36 8 1
36 9 1
36 11 -1
36 12 -1
37 2 -1
37 6 1
37 14 1
38 2 -1
38 6 1/2
38 8 1/2
38 10 1/2
38 12 -1/2
38 14 1
39 1 -1
39 2 -1
39 3 -1
39 5 1
39 6 1
39 7 1
39 13 1
39 14 1
39 15 1
40 1 -1/2
40 2 -1
40 3 -1/2
40 6 1
40 7 1
40 8 1
40 13 1/2
40 14 1
40 15 1/2
41 4 1
42 1 -1
42 2 -1
42 4 1
42 9 1
42 10 1
42 12 -1
42 13 1
42 14 1
42 16 -1
43 5 1
43 7 -1
43 8 -1
44 6 1/2
44 8 1/2
44 10 -1/2
44 12 1/2
45 13 1
46 5 -1
46 9 1
46 13 1
47 7 1
48 1 1
48 2 1
48 3 1
48 6 -1/2
48 7 -1
48 8 -1/2
48 9 -1
48 10 -1/2
48 12 1/2
48 13 -1
48 14 -1
48 15 -1
0 0 0

"""
SMS_P = """
16 48 R
1 1 1
1 4 -2
1 12 1
1 14 1
1 18 -1
1 19 1
1 20 1
1 22 -1
1 26 1
1 28 -2
1 30 -1
1 32 1
1 36 1
1 41 -1
2 4 1
2 9 1
2 13 -1
2 14 -1
2 18 1
2 19 -1
2 20 -1
2 21 1
2 23 1
2 24 1
2 26 -1
2 28 1
2 32 -1
2 34 -1
2 38 1
2 44 1
3 3 1
3 7 1
3 12 -1
3 13 1
3 14 1
3 15 1
3 18 -1
3 19 1
3 20 1
3 22 1
3 23 -1
3 24 -1
3 29 -1
3 30 1
3 32 1
3 36 -1
3 38 -1
3 41 1
3 44 -1
3 48 -1
4 4 -1
4 9 1
4 12 1
4 13 -1
4 22 -1
4 23 1
4 24 1
4 26 1
4 28 -1
4 30 -1
4 34 -1
4 36 1
4 38 1
4 41 -1
4 42 -1
4 44 1
5 1 -1
5 10 1
5 12 -1
5 15 1
5 18 1
5 19 -1
5 20 1
5 22 -1
5 26 1
5 27 -1
5 32 1
5 36 1
5 37 1
5 38 -1
5 39 1
5 41 1
5 43 1
5 44 1
5 47 1
5 48 1
6 2 1
6 9 1
6 10 -1
6 17 -1
6 18 -1
6 19 1
6 20 -1
6 24 1
6 26 -1
6 28 1
6 32 -1
6 37 -1
6 38 1
6 40 1
6 44 -1
6 47 -1
7 9 -2
7 12 1
7 17 2
7 18 1
7 19 -1
7 20 1
7 22 1
7 24 -1
7 27 1
7 29 1
7 32 1
7 36 -1
7 41 -1
7 47 1
8 9 1
8 10 1
8 12 -1
8 17 -1
8 22 -1
8 24 1
8 26 1
8 27 -1
8 28 -1
8 31 1
8 36 1
8 37 1
8 38 -1
8 40 -1
8 41 1
8 44 1
9 4 -1
9 10 1
9 14 1
9 15 1
9 17 1
9 20 1
9 22 -1
9 26 1
9 28 -1
9 32 1
9 35 1
9 36 1
9 43 1
9 44 1
9 46 1
9 47 1
10 2 1
10 4 1
10 5 -1
10 9 1
10 10 -1
10 11 1
10 13 -1
10 14 -1
10 17 -1
10 20 -1
10 21 1
10 24 1
10 25 1
10 26 -1
10 28 1
10 34 -1
10 35 -1
10 40 1
10 46 -1
10 47 -1
11 3 1
11 4 -1
11 5 1
11 9 -1
11 13 1
11 14 1
11 15 1
11 17 1
11 20 1
11 22 1
11 24 -1
11 25 -1
11 32 1
11 36 -1
11 44 -1
11 47 1
12 5 -1
12 8 1
12 9 1
12 10 1
12 13 -1
12 22 -2
12 24 1
12 25 1
12 26 1
12 28 -1
12 35 1
12 36 1
12 44 2
12 46 1
13 1 -1
13 4 1
13 10 1
13 12 -1
13 14 -1
13 15 1
13 17 1
13 18 1
13 19 -1
13 28 1
13 35 1
13 41 1
13 43 1
13 44 1
13 45 1
13 47 1
14 2 1
14 4 -1
14 6 1
14 10 -1
14 13 1
14 14 1
14 17 -1
14 18 -1
14 19 2
14 21 -1
14 34 1
14 40 1
14 44 -2
14 47 -1
15 3 -1
15 4 1
15 9 -1
15 12 1
15 13 -1
15 14 -1
15 15 -1
15 17 1
15 18 1
15 19 -1
15 25 1
15 29 1
15 33 1
15 41 -1
15 44 1
15 47 1
16 10 1
16 13 1
16 16 1
16 41 1
0 0 0

"""

TRIPLES = [
    (0, 25, 27), (1, 30, 39), (2, 14, 42), (3, 13, 29),
    (4, 24, 32), (5, 17, 18), (6, 38, 47), (7, 21, 35),
    (8, 23, 28), (9, 12, 43), (10, 19, 31), (11, 15, 40),
    (16, 26, 46), (20, 33, 41), (22, 36, 37), (34, 44, 45),
]


def parse_sms(text, rows, cols, transpose=False):
    lines = [ln for ln in text.splitlines() if ln.strip() and not ln.startswith("#")]
    M = [[Fraction(0) for _ in range(cols)] for _ in range(rows)]
    for ln in lines[1:]:
        a, b, val = ln.split()[:3]
        a, b = int(a), int(b)
        if a == 0 and b == 0:
            break
        i, j = a - 1, b - 1
        if transpose:
            i, j = j, i
        M[i][j] = Fraction(val)
    return M


def unflat(vec, n=4):
    return [vec[i * n:(i + 1) * n] for i in range(n)]


def flat(M):
    return [x for row in M for x in row]


def load_canonical():
    L = parse_sms(SMS_L, 48, 16, False)
    R = parse_sms(SMS_R, 48, 16, False)
    P = parse_sms(SMS_P, 48, 16, True)
    return [(unflat(L[r]), unflat(R[r]), unflat(P[r])) for r in range(48)]


def identity_ok(terms, n):
    acc = {}
    for U, V, W in terms:
        unz = [(a, b, U[a][b]) for a in range(n) for b in range(n) if U[a][b]]
        vnz = [(c, d, V[c][d]) for c in range(n) for d in range(n) if V[c][d]]
        wnz = [(e, f, W[e][f]) for e in range(n) for f in range(n) if W[e][f]]
        for a, b, x in unz:
            for c, d, y in vnz:
                xy = x * y
                for e, f, z in wnz:
                    key = (a, b, c, d, e, f)
                    acc[key] = acc.get(key, Fraction(0)) + xy * z
    bad = 0
    for a in range(n):
        for b in range(n):
            for d in range(n):
                key = (a, b, b, d, a, d)
                if acc.get(key, Fraction(0)) != 1:
                    bad += 1
                acc.pop(key, None)
    bad += sum(1 for v in acc.values() if v)
    return bad == 0


def prod_vec(A, B):
    fa, fb = flat(A), flat(B)
    n = len(fb)
    vec = [Fraction(0)] * (len(fa) * n)
    for i, x in enumerate(fa):
        if x == 0:
            continue
        base = i * n
        for j, y in enumerate(fb):
            if y:
                vec[base + j] = x * y
    return vec


def rank_frac(rows):
    A = [r[:] for r in rows]
    cols = len(A[0])
    r = 0
    for c in range(cols):
        sel = None
        for i in range(r, len(A)):
            if A[i][c] != 0:
                sel = i
                break
        if sel is None:
            continue
        if sel != r:
            A[r], A[sel] = A[sel], A[r]
        piv = A[r][c]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                f = A[i][c] / piv
                for j in range(c, cols):
                    A[i][j] -= f * A[r][j]
        r += 1
    return r


def red(x, p):
    return (x.numerator * pow(int(x.denominator), -1, p)) % p


def prod_mod(A, B, p):
    fa = [red(x, p) for x in flat(A)]
    fb = [red(x, p) for x in flat(B)]
    n = len(fb)
    vec = [0] * (len(fa) * n)
    for i, x in enumerate(fa):
        if x == 0:
            continue
        base = i * n
        for j, y in enumerate(fb):
            if y:
                vec[base + j] = (x * y) % p
    return vec


def rank_mod(rows, p):
    A = [r[:] for r in rows]
    cols = len(A[0])
    r = 0
    for c in range(cols):
        sel = None
        for i in range(r, len(A)):
            if A[i][c] % p:
                sel = i
                break
        if sel is None:
            continue
        if sel != r:
            A[r], A[sel] = A[sel], A[r]
        inv = pow(A[r][c] % p, -1, p)
        for i in range(len(A)):
            if i != r and A[i][c] % p:
                f = (A[i][c] * inv) % p
                for j in range(c, cols):
                    A[i][j] = (A[i][j] - f * A[r][j]) % p
        r += 1
    return r


def kron(A, B):
    p, q = len(A), len(B)
    n = p * q
    C = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(p):
        for j in range(p):
            if A[i][j] == 0:
                continue
            for a in range(q):
                for b in range(q):
                    C[i * q + a][j * q + b] = A[i][j] * B[a][b]
    return C


def strassen_square():
    root = Path(__file__).resolve()
    while not (root / "verifiers").is_dir() and root != root.parent:
        root = root.parent
    import json
    data = json.loads((root / "verifiers/cs-0001-matmul-rank/example_strassen_2x2.json").read_text(encoding="utf-8"))
    small = []
    for u, v, w in zip(data["U"], data["V"], data["W"]):
        small.append(([[Fraction(x) for x in row] for row in u],
                       [[Fraction(x) for x in row] for row in v],
                       [[Fraction(x) for x in row] for row in w]))
    big = []
    for U, V, W in small:
        for U2, V2, W2 in small:
            big.append((kron(U, U2), kron(V, V2), kron(W, W2)))
    return big


def main():
    terms = load_canonical()
    if not identity_ok(terms, 4):
        raise SystemExit("canonical scheme is not 4x4 multiplication")
    print("identity ok")
    for kind, name in (0, "uv"), (1, "uw"), (2, "vw"):
        rows = []
        for U, V, W in terms:
            A, B = (U, V) if kind == 0 else (U, W) if kind == 1 else (V, W)
            rows.append(prod_vec(A, B))
        rk = rank_frac(rows)
        print(f"Q {name} {rk}")
        if rk != 48:
            raise SystemExit(f"expected product rank 48, got {rk} for {name}")
        for p in (3, 5, 7, 11):
            mrows = []
            for U, V, W in terms:
                A, B = (U, V) if kind == 0 else (U, W) if kind == 1 else (V, W)
                mrows.append(prod_mod(A, B, p))
            mr = rank_mod(mrows, p)
            if mr != 48:
                raise SystemExit(f"mod {p} {name} rank {mr}")
        print(f"  mod 3,5,7,11 also 48")
    W = [flat(t[2]) for t in terms]
    U = [flat(t[0]) for t in terms]
    V = [flat(t[1]) for t in terms]
    seen = set()
    for a, b, c in TRIPLES:
        if rank_frac([W[a], W[b], W[c]]) != 2:
            raise SystemExit(f"triple {(a,b,c)} is not a plane")
        seen.update((a, b, c))
    if seen != set(range(48)):
        raise SystemExit("triples do not partition the 48 terms")
    for i in range(16):
        for j in range(i + 1, 16):
            pa, pb = TRIPLES[i][0], TRIPLES[i][1]
            qa, qb = TRIPLES[j][0], TRIPLES[j][1]
            if rank_frac([W[pa], W[pb], W[qa], W[qb]]) != 4:
                raise SystemExit(f"planes {i},{j} are not skew")
    print("16 skew W-triples partition the scheme")
    for i in range(16):
        for j in range(i + 1, 16):
            idxs = list(TRIPLES[i] + TRIPLES[j])
            su = rank_frac([U[k] for k in idxs])
            sv = rank_frac([V[k] for k in idxs])
            if max(su, sv) != 6:
                raise SystemExit(f"pair {i},{j} spans U {su} V {sv}")
    print("every pair of triples is flattening-minimal (bound 6)")
    big = strassen_square()
    if not identity_ok(big, 4) or len(big) != 49:
        raise SystemExit("Strassen square failed")
    for kind, name in (0, "uv"), (1, "uw"), (2, "vw"):
        rows = []
        for Uf, Vf, Wf in big:
            A, B = (Uf, Vf) if kind == 0 else (Uf, Wf) if kind == 1 else (Vf, Wf)
            rows.append(prod_vec(A, B))
        if rank_frac(rows) != 49:
            raise SystemExit(f"Strassen square {name} is dependent")
    print("Strassen square absorption-rigid at 49")
    print("CONFIRMED")


if __name__ == "__main__":
    main()
