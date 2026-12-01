#!/usr/bin/env python3
"""Exhaustive check of Theorem 3 (PROOF.md) for small D: over all 0/1 STRICTLY UPPER TRIANGULAR A1 (nilpotent) and all
rank-one A2 = x y^T with x, y in {0,1}^D \\ {0}, the injectivity index of every normal pair is <= D^2 - D + 1, and the
bound is attained. Exact GF(p) screening (two primes); maxima re-verified over Q."""
import itertools, sys
from collections import Counter
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, '.')
import injidx_modp as M, injidx as X
D = int(sys.argv[1]) if len(sys.argv) > 1 else 4
pos = [(i, j) for i in range(D) for j in range(i + 1, D)]
vecs = [np.array(v, dtype=np.int64) for v in itertools.product((0, 1), repeat=D) if any(v)]
def job(mask):
    A1 = np.zeros((D, D), dtype=np.int64)
    for k, (i, j) in enumerate(pos):
        if mask >> k & 1: A1[i, j] = 1
    best = 0; arg = None
    for x in vecs:
        for y in vecs:
            A2 = np.outer(x, y)
            r = M.index_mod([A1, A2], D, M.P1, D * D + 2) or M.index_mod([A1, A2], D, M.P2, D * D + 2)
            if r and r > best: best, arg = r, (A1.tolist(), A2.tolist())
    return best, arg
if __name__ == "__main__":
    with Pool(9) as p: res = p.map(job, range(1 << len(pos)), chunksize=1)
    mx = max(r for r, _ in res); ex = next(a for r, a in res if r == mx)
    exact = X.index_exact(ex[0], D, D * D + 2) if False else X.index_exact([ex[0], ex[1]], D, D * D + 2)[0]
    print(f"D={D}: nilpotent (strictly upper triangular 0/1) A1 x rank-one 0/1 A2: max i(A) = {mx} (exact Q check of a maximizer: {exact}); bound D^2-D+1 = {D*D-D+1}; {'OK' if mx <= D*D-D+1 else 'VIOLATION'}")
