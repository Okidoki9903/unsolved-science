#!/usr/bin/env python3
"""Independent exact check of the primitivity index (lower bound by witness; equality via p <= i(A)) by iterating the CP map itself:
X_0 = v v^T,  X_{k+1} = A1 X_k A1^T + A2 X_k A2^T  (exact rationals).  If rank X_{n-1} < D then T^{n-1}(v v^T) is
singular, hence p(T) >= n (for a primitive map, once T^m sends every nonzero PSD matrix to a PD one, so does every
higher power, and X_k != 0 for all k here). The family (verify_family.family) is normal, so T = E_A is primitive;
rescaling to a CPTP channel by the Perron eigenvector of the dual is a similarity and preserves all ranks.
Usage: python3 verify_primitivity.py 3 4 5 6 7"""
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
import verify_family as V

def mat_mul(A, B):
    n = len(A); m = len(B[0]); k = len(B)
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]
def transpose(A): return [list(r) for r in zip(*A)]
def rank(M): return len(V.rref([row[:] for row in M]))

if __name__ == "__main__":
    # witness v = e_0 - e_2 + sum_{k>=3} (-1)^k e_k  (extracted from the rank-one element of S_{n-1}^perp)
    ok = True
    for D in map(int, sys.argv[1:] or ["3", "4", "5", "6", "7"]):
        A1, A2 = V.family(D)
        v = [1, 0, -1] + [(-1) ** k for k in range(3, D)]
        X = [[Fr(v[i] * v[j]) for j in range(D)] for i in range(D)]
        ranks = []
        for k in range(D * D + 1):
            r = rank(X); ranks.append(r)
            if r == D: break
            X = [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(mat_mul(mat_mul(A1, X), transpose(A1)), mat_mul(mat_mul(A2, X), transpose(A2)))]
        n = len(ranks) - 1                 # first k with rank X_k = D
        expect = D * D - D + 1
        good = (ranks[-1] == D and n == expect); ok &= good
        print(f"D={D}: rank T^k(vv^T) reaches D first at k = {n}  => p(T) >= {n}; with p <= i(A) = {D*D-D+1}: p(T) = {n if n == D*D-D+1 else '?'}   (classical Wielandt {D*D-2*D+2})  {'OK' if good else 'CHECK'}")
    sys.exit(0 if ok else 1)
