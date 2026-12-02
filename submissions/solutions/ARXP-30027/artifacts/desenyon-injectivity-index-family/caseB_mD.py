"""Subcase m = D of case B: x = e_0, y = e_{D-1} in the companion basis, so i(A) depends only on chi.
Exhaustive over integer chi coefficients in [-R, R]^D: distribution of i(A) (GF(p) screen; None = not normal mod p)."""
import sys, itertools, collections
import numpy as np
import injidx_modp as M
D, R = int(sys.argv[1]), int(sys.argv[2])
cnt = collections.Counter(); ex = {}
for c in itertools.product(range(-R, R + 1), repeat=D):
    A1 = np.zeros((D, D), dtype=np.int64)
    for a in range(D - 1): A1[a + 1, a] = 1
    A1[:, D - 1] = [-v for v in c]
    A2 = np.zeros((D, D), dtype=np.int64); A2[0, D - 1] = 1
    i = M.index_mod([A1, A2], D, M.P1, D ** 3)
    cnt[i] += 1; ex.setdefault(i, c)
print(D, sorted(cnt.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))
print("examples:", ex)
