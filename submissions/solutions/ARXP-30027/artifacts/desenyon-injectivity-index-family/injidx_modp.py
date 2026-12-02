#!/usr/bin/env python3
"""Exact (modular) screening of the MPS injectivity index i(A) = min n : span{words of length n} = M_D.
Ranks over GF(p) are <= ranks over Q, so 'full mod p at length n' implies i_Q(A) <= n. Tensors whose span sequence
becomes periodic without being full mod p are re-checked with a second prime; final extremal values are
re-verified exactly over Q (injidx.index_exact). Usage: python injidx_modp.py D [mode]"""
import sys
from collections import Counter
from multiprocessing import Pool

import numpy as np

P1, P2 = 32749, 32719


def rref_mod(M, p):
    """Row-reduced echelon form over GF(p) of integer matrix M (rows); returns tuple of nonzero rows (canonical)."""
    M = M % p
    rows, cols = M.shape
    r = 0
    for c in range(cols):
        if r == rows:
            break
        piv = np.nonzero(M[r:, c])[0]
        if piv.size == 0:
            continue
        i = r + piv[0]
        if i != r:
            M[[r, i]] = M[[i, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        nz = np.nonzero(M[:, c])[0]
        nz = nz[nz != r]
        if nz.size:
            M[nz] = (M[nz] - np.outer(M[nz, c], M[r])) % p
        r += 1
    return M[:r]


def index_mod(As, D, p, nmax):
    B = rref_mod(np.array([A.reshape(-1) for A in As], dtype=np.int64), p)
    seen = {}
    for n in range(1, nmax + 1):
        if B.shape[0] == D * D:
            return n
        key = B.tobytes()
        if key in seen:
            return None          # periodic, never full (mod p)
        seen[key] = n
        if B.shape[0] == 0:
            return None
        W = np.array([(A @ b.reshape(D, D)).reshape(-1) for A in As for b in B], dtype=np.int64)
        B = rref_mod(W, p)
    return None


D = int(sys.argv[1]) if len(sys.argv) > 1 else 3
NMAX = (D * D - 2 + 1) * D * D + 1   # known upper bound (D^2 - d + 1) D^2 for d = 2, plus one


def decode(code):
    bits = [(code >> k) & 1 for k in range(2 * D * D)]
    return np.array(bits[:D * D], dtype=np.int64).reshape(D, D), np.array(bits[D * D:], dtype=np.int64).reshape(D, D)


def job(code):
    A1, A2 = decode(code)
    i1 = index_mod([A1, A2], D, P1, NMAX)
    if i1 is None:
        i2 = index_mod([A1, A2], D, P2, NMAX)
        return code, i2
    return code, i1


if __name__ == "__main__":
    import injidx
    with Pool(9) as pool:
        res = pool.map(job, range(1 << (2 * D * D)), chunksize=4096)
    c = Counter(r for _, r in res)
    print(f"D={D}, d=2, all 0/1 pairs: i(A) distribution (mod p upper bounds):",
          sorted(c.items(), key=lambda t: (t[0] is None, t[0] or 0)))
    mx = max(r for _, r in res if r is not None)
    ex = [code for code, r in res if r == mx]
    print("max index (mod p):", mx, "attained by", len(ex), "pairs")
    for code in ex[:3]:
        A1, A2 = decode(code)
        print("  example", A1.tolist(), A2.tolist(), "exact over Q:", injidx.index_exact([A1.tolist(), A2.tolist()], D, NMAX)[0])
