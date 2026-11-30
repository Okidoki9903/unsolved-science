#!/usr/bin/env python3
"""Exact-arithmetic checks for the per-DOF uncertainty floor (arXiv:2607.07851v1, Problem 3.17 (a),(b)).
Standard library only; every deciding step uses Fraction / int.  Coordinates are ordered by DOF
z=(q1,p1,...,qn,pn) as in the paper, Omega_n = direct sum of [[0,1],[-1,0]].
The proof (proof.md) covers all Sigma; this script checks the finite claims it rests on:
  (C1) sampled S in Sp(2n,Q) satisfy S Om S^T = Om and S^T Om S = Om;
  (C2) Sigma = T D T^T has det Sigma = prod nu_j^2 and T (nu_n Om) T^T = nu_n Om, so
       Sigma + i nu_n Om = T (D + i nu_n Om) T^T (real and imaginary parts checked exactly);
  (C3) each 2x2 block of D + i nu_n Om, [[nu_j, i nu_n],[-i nu_n, nu_j]], has trace 2 nu_j and
       det nu_j^2 - nu_n^2 >= 0, hence is PSD;
  (C4) det Sigma_jj >= nu_n^2 for every j (the conclusion), with the minimum slack reported;
  (C5) sharpness: Sigma = D gives u_j = nu_j (min = nu_n); equipartitioned cases are sampled;
  (C6) calibration n=1: det Sigma = nu^2 exactly for sampled SL(2,Q).
"""
import random
from fractions import Fraction as F


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def tr(A):
    return [list(r) for r in zip(*A)]


def det(A):
    A = [[F(x) for x in r] for r in A]
    n = len(A)
    d = F(1)
    for i in range(n):
        p = next((r for r in range(i, n) if A[r][i] != 0), None)
        if p is None:
            return F(0)
        if p != i:
            A[i], A[p] = A[p], A[i]
            d = -d
        d *= A[i][i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
    return d


def inv(A):
    n = len(A)
    M = [[F(x) for x in r] + [F(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i] != 0)
        M[i], M[p] = M[p], M[i]
        pv = M[i][i]
        M[i] = [x / pv for x in M[i]]
        for r in range(n):
            if r != i:
                f = M[r][i]
                if f:
                    M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return [r[n:] for r in M]


def Om(n):
    O = [[F(0)] * (2 * n) for _ in range(2 * n)]
    for j in range(n):
        O[2 * j][2 * j + 1] = F(1)
        O[2 * j + 1][2 * j] = F(-1)
    return O


def to_dof_order(M, n):
    # block order (q1..qn,p1..pn) -> DOF order (q1,p1,...,qn,pn)
    P = [k // 2 + (k % 2) * n for k in range(2 * n)]
    return [[M[P[i]][P[j]] for j in range(2 * n)] for i in range(2 * n)]


def rnd(rng, r=3):
    return F(rng.randint(-r, r), rng.randint(1, 3))


def rand_sym(rng, n):
    B = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            B[i][j] = B[j][i] = rnd(rng)
    return B


def rand_gl(rng, n):
    while True:
        A = [[rnd(rng) for _ in range(n)] for _ in range(n)]
        if det(A) != 0:
            return A


def block(A, B, C, D):
    n = len(A)
    return [A[i] + B[i] for i in range(n)] + [C[i] + D[i] for i in range(n)]


def rand_sp(rng, n, steps=6):
    I = [[F(int(i == j)) for j in range(n)] for i in range(n)]
    Z = [[F(0)] * n for _ in range(n)]
    S = block(I, Z, Z, I)
    for _ in range(steps):
        t = rng.randint(0, 2)
        if t == 0:
            G = block(I, rand_sym(rng, n), Z, I)
        elif t == 1:
            G = block(I, Z, rand_sym(rng, n), I)
        else:
            A = rand_gl(rng, n)
            G = block(A, Z, Z, tr(inv(A)))
        S = mm(S, G)
    return to_dof_order(S, n)


def diagD(nus):
    n = len(nus)
    D = [[F(0)] * (2 * n) for _ in range(2 * n)]
    for j, v in enumerate(nus):
        D[2 * j][2 * j] = D[2 * j + 1][2 * j + 1] = v
    return D


def run(seed=1, trials=400):
    rng = random.Random(seed)
    checks = 0
    minslack = None
    for t in range(trials):
        n = rng.choice([1, 2, 3, 4])
        if t % 4 == 0 and n > 1:
            nus = [F(rng.randint(1, 5), rng.randint(1, 3))] * n  # equipartitioned, part (b)
        else:
            nus = sorted([F(rng.randint(1, 9), rng.randint(1, 4)) for _ in range(n)], reverse=True)
        T = rand_sp(rng, n, steps=rng.randint(2, 9))
        O = Om(n)
        assert mm(mm(T, O), tr(T)) == O and mm(mm(tr(T), O), T) == O
        checks += 2  # C1
        D = diagD(nus)
        Sig = mm(mm(T, D), tr(T))
        assert Sig == tr(Sig)
        checks += 1
        p = F(1)
        for v in nus:
            p *= v * v
        assert det(Sig) == p
        checks += 1  # C2 determinant
        nn = nus[-1]
        nO = [[nn * x for x in r] for r in O]
        assert mm(mm(T, nO), tr(T)) == nO
        checks += 1  # C2 imaginary part
        for v in nus:
            assert v >= nn and 2 * v >= 0 and v * v - nn * nn >= 0
            checks += 1  # C3
        for j in range(n):
            a, b, c = Sig[2 * j][2 * j], Sig[2 * j][2 * j + 1], Sig[2 * j + 1][2 * j + 1]
            assert Sig[2 * j + 1][2 * j] == b
            dj = a * c - b * b
            assert dj >= nn * nn, (n, nus, j)
            assert a > 0 and c > 0
            checks += 1  # C4
            s = dj - nn * nn
            minslack = s if minslack is None or s < minslack else minslack
        if n == 1:
            assert det(Sig) == nus[0] ** 2
            checks += 1  # C6
    for nus in ([F(3), F(2), F(1)], [F(2), F(2)], [F(5, 2), F(1, 3)]):
        n = len(nus)
        Sig = diagD(nus)
        us = [Sig[2 * j][2 * j] * Sig[2 * j + 1][2 * j + 1] - Sig[2 * j][2 * j + 1] ** 2 for j in range(n)]
        assert us == [v * v for v in nus] and min(us) == nus[-1] ** 2
        checks += 3  # C5
    return checks, minslack


if __name__ == "__main__":
    tot = 0
    for s in range(1, 6):
        c, m = run(s)
        tot += c
        print("seed", s, "checks", c, "min slack det(Sigma_jj)-nu_n^2 =", m)
    print("TOTAL exact checks passed:", tot)
    print("OK")
