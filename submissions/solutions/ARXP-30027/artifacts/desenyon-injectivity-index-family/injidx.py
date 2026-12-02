"""Injectivity index of MPS tensors (Kraus matrices A_1..A_d in M_D):
i(A) = min n such that span{A_{i1} ... A_{in}} = M_D  (normal MPS), or None if never (checked up to NMAX).
Screening uses numpy rank on integer matrices; extremal cases are re-verified exactly over Q (fractions)."""
import itertools, sys
import numpy as np
from fractions import Fraction as Fr
from collections import Counter
from multiprocessing import Pool

def index_float(As, D, nmax):
    S = [A.reshape(-1) for A in As]                       # basis of span of words of length 1
    B = np.array(S, dtype=float)
    r = np.linalg.matrix_rank(B)
    for n in range(1, nmax + 1):
        if r == D * D:
            return n
        # next: span{A_i W : W in basis}
        if B.size == 0 or not np.any(B):
            return None
        _, s, vt = np.linalg.svd(B, full_matrices=False)
        basis = vt[s > 1e-9 * s[0]]
        if len(basis) == 0:
            return None
        W = np.array([(A @ w.reshape(D, D)).reshape(-1) for A in As for w in basis])
        B = W
        r = np.linalg.matrix_rank(B, tol=1e-8 * max(1, np.abs(B).max()))
    return None

def rank_exact(rows):
    M = [list(map(Fr, r)) for r in rows]; rk = 0; ncol = len(M[0]) if M else 0
    for c in range(ncol):
        p = next((i for i in range(rk, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for i in range(len(M)):
            if i != rk and M[i][c] != 0:
                f = M[i][c] / M[rk][c]; M[i] = [a - f * b for a, b in zip(M[i], M[rk])]
        rk += 1
    return rk, M[:rk]

def matmul(A, B, D):
    return [[sum(A[i][k] * B[k][j] for k in range(D)) for j in range(D)] for i in range(D)]

def index_exact(As, D, nmax):
    """Exact over Q: returns (i(A), dims list)."""
    As = [[[Fr(v) for v in row] for row in A] for A in As]
    rk, basis = rank_exact([[v for row in A for v in row] for A in As])
    dims = [rk]
    for n in range(1, nmax + 1):
        if rk == D * D:
            return n, dims
        nxt = []
        for A in As:
            for b in basis:
                W = [b[i * D:(i + 1) * D] for i in range(D)]
                P = matmul(A, W, D)
                nxt.append([v for row in P for v in row])
        rk, basis = rank_exact(nxt)
        dims.append(rk)
    return None, dims

D = 3
def job(code):
    bits = [(code >> k) & 1 for k in range(2 * D * D)]
    A1 = np.array(bits[:D * D]).reshape(D, D); A2 = np.array(bits[D * D:]).reshape(D, D)
    return code, index_float([A1, A2], D, 40)

if __name__ == "__main__":
    with Pool(9) as p:
        res = p.map(job, range(1 << (2 * D * D)), chunksize=2048)
    c = Counter(r for _, r in res)
    print("D=3, d=2, 0/1 entries: injectivity index distribution:", sorted(c.items(), key=lambda t: (t[0] is None, t[0] or 0)))
    mx = max(r for _, r in res if r is not None)
    ex = [code for code, r in res if r == mx][:5]
    for code in ex:
        bits = [(code >> k) & 1 for k in range(2 * D * D)]
        A1 = [bits[i * D:(i + 1) * D] for i in range(D)]; A2 = [bits[D * D + i * D: D * D + (i + 1) * D] for i in range(D)]
        print("max example", A1, A2, "exact:", index_exact([A1, A2], D, 40))
