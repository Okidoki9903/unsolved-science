"""D=4: A1 over all strictly upper triangular 0/1 (nilpotent, 64), A2 over ALL 0/1 4x4 (65536): exact GF(p) screening
(two primes), maxima re-verified exactly over Q. Tests whether rank>=2 A2 can beat D^2-D+1 = 13 for nilpotent A1."""
import sys
from collections import Counter
from multiprocessing import Pool
import numpy as np
import injidx_modp as M, injidx as X
D = 4; pos = [(i, j) for i in range(D) for j in range(i + 1, D)]; NMAX = D * D + 2 * D
def job(a2):
    A2 = np.array([(a2 >> k) & 1 for k in range(16)], dtype=np.int64).reshape(4, 4)
    best = (0, None)
    for mask in range(64):
        A1 = np.zeros((D, D), dtype=np.int64)
        for k, (i, j) in enumerate(pos):
            if mask >> k & 1: A1[i, j] = 1
        r = M.index_mod([A1, A2], D, M.P1, NMAX) or M.index_mod([A1, A2], D, M.P2, NMAX)
        if r and r > best[0]: best = (r, (A1.tolist(), A2.tolist()))
    return best
if __name__ == "__main__":
    with Pool(9) as p: res = p.map(job, range(1 << 16), chunksize=256)
    c = Counter(r for r, _ in res); mx = max(c); ex = next(a for r, a in res if r == mx)
    print("distribution of per-A2 maxima:", sorted(c.items())); print("max:", mx, "example:", ex, "exact Q:", X.index_exact([ex[0], ex[1]], D, NMAX)[0])
