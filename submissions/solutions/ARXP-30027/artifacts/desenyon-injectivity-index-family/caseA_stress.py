"""Stress test for Theorem 4: companion A1 (all integer chi in [-R,R]^D), x = e_0, y supported on {D-2, D-1}
(small generators {D-1, D}: the extremal case of Schur's bound). Max index must be <= D^2-D+1 (GF(p) => rigorous upper bound)."""
import sys, itertools, collections
import numpy as np
import injidx_modp as M
D, R = int(sys.argv[1]), int(sys.argv[2])
cnt = collections.Counter()
for c in itertools.product(range(-R, R + 1), repeat=D):
    for yy in ((1, 1), (1, -1), (2, 1), (1, 2)):
        A1 = np.zeros((D, D), dtype=np.int64)
        for a in range(D - 1): A1[a + 1, a] = 1
        A1[:, D - 1] = [-v for v in c]
        y = np.zeros(D, dtype=np.int64); y[D - 2], y[D - 1] = yy
        x = np.zeros(D, dtype=np.int64); x[0] = 1
        cnt[M.index_mod([A1, np.outer(x, y)], D, M.P1, D ** 3)] += 1
print(D, "max:", max(k for k in cnt if k), "bound:", D * D - D + 1, sorted((k or 0, v) for k, v in cnt.items()))
