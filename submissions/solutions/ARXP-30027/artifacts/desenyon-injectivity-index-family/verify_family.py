#!/usr/bin/env python3
"""Standalone exact check (pure Python, fractions; no numpy) that the family below has injectivity index D^2-D+1.
A1: e_k -> e_{k-1} (k=4..D-1), e_3 -> e_0, e_0 -> e_1+e_2, e_2 -> e_1, e_1 -> 0 ; A2 = |e_{D-1}><e_1|  (D >= 4)
D = 3: same A1, A2 = |e_0><e_1|.   Usage: python3 verify_family.py 3 4 5 6 7"""
import sys
from fractions import Fraction as Fr

def family(D):
    A1 = [[0] * D for _ in range(D)]; A2 = [[0] * D for _ in range(D)]
    A1[1][0] = A1[2][0] = 1; A1[1][2] = 1
    if D >= 4: A1[0][3] = 1
    for k in range(4, D): A1[k - 1][k] = 1
    if D >= 4: A2[D - 1][1] = 1
    else: A2[0][1] = 1
    return A1, A2

def rref(rows):
    M = [list(map(Fr, r)) for r in rows]; rk = 0
    for c in range(len(M[0]) if M else 0):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]; piv = M[rk][c]; M[rk] = [v / piv for v in M[rk]]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c]; M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return M[:rk]

def index(As, D, nmax):
    basis = rref([[v for row in A for v in row] for A in As]); dims = [len(basis)]
    for n in range(1, nmax + 1):
        if len(basis) == D * D: return n, dims
        nxt = []
        for A in As:
            for b in basis:
                W = [b[i * D:(i + 1) * D] for i in range(D)]
                nxt.append([sum(A[i][k] * W[k][j] for k in range(D)) for i in range(D) for j in range(D)])
        basis = rref(nxt); dims.append(len(basis))
    return None, dims

if __name__ == "__main__":
    ok = True
    for D in map(int, sys.argv[1:] or ["3", "4", "5", "6"]):
        i, dims = index(list(family(D)), D, D * D + 2)
        good = (i == D * D - D + 1); ok &= good
        print(f"D={D}: i(A) = {i}  (D^2-D+1 = {D*D-D+1}, Sanz et al. example: D^2-D = {D*D-D})  {'OK' if good else 'MISMATCH'}")
    sys.exit(0 if ok else 1)
