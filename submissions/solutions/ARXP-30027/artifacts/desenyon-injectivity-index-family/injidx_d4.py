"""D=4: A1 ranges over all 0/1 4x4 matrices, A2 over the 16 matrix units E_ij. Exact mod-p screening (two primes),
extremes re-verified over Q."""
import sys
from collections import Counter
from multiprocessing import Pool
import numpy as np
import injidx_modp as M
D = 4
NMAX = (D * D - 1) * D * D + 1
def job(code):
    a1 = code >> 4; ij = code & 15
    A1 = np.array([(a1 >> k) & 1 for k in range(16)], dtype=np.int64).reshape(4, 4)
    A2 = np.zeros((4, 4), dtype=np.int64); A2[ij // 4, ij % 4] = 1
    r = M.index_mod([A1, A2], D, M.P1, NMAX)
    if r is None: r = M.index_mod([A1, A2], D, M.P2, NMAX)
    return code, r
if __name__ == "__main__":
    import injidx
    with Pool(9) as p: res = p.map(job, range(1 << 20), chunksize=4096)
    c = Counter(r for _, r in res)
    print("D=4, A1 any 0/1, A2 = matrix unit:", sorted(c.items(), key=lambda t: (t[0] is None, t[0] or 0)))
    mx = max(r for _, r in res if r is not None); ex = [code for code, r in res if r == mx]
    print("max", mx, "attained by", len(ex))
    for code in ex[:3]:
        a1 = code >> 4; ij = code & 15
        A1 = [[(a1 >> (4 * i + j)) & 1 for j in range(4)] for i in range(4)]
        A2 = [[int(4 * i + j == ij) for j in range(4)] for i in range(4)]
        print("  example", A1, A2, "exact over Q:", injidx.index_exact([A1, A2], D, NMAX)[0])
