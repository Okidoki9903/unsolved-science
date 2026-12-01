"""m = D subcase: A1 = companion(chi), x = e0, y = e_{D-1}. Check (1) tau-invariance: index independent of c0;
(2) index of T_n alone (without A1^n) via the semigroup description."""
import sys, itertools, random
import numpy as np
sys.path.insert(0, '..')
import injidx_modp as M
P = M.P1
def comp(c):
    D = len(c); A1 = np.zeros((D, D), dtype=np.int64)
    for a in range(D - 1): A1[a + 1, a] = 1
    A1[:, D - 1] = [-v for v in c]
    return A1
def idx(c):
    D = len(c); A1 = comp(c); A2 = np.zeros((D, D), dtype=np.int64); A2[0, D - 1] = 1
    return M.index_mod([A1, A2], D, P, 3 * D * D)
def Tn_index(c, nmax):
    """least n with T_n = span{u_a w_c^T : n-1-a-c in G} full, ignoring A1^n (mod p)."""
    D = len(c); A1 = comp(c) % P
    x = np.zeros(D, dtype=np.int64); x[0] = 1; y = np.zeros(D, dtype=np.int64); y[D - 1] = 1
    N = nmax + 2
    U = [x]; W = [y]
    for k in range(N): U.append(A1 @ U[-1] % P); W.append(A1.T @ W[-1] % P)
    s = [int(y @ U[b] % P) for b in range(N)]
    gens = [b + 1 for b in range(N) if s[b]]
    G = {0}
    for v in range(1, N + 1):
        if any(v - g in G for g in gens if g <= v): G.add(v)
    for n in range(1, nmax + 1):
        rows = [np.outer(U[a], W[cc]).reshape(-1) % P for a in range(n) for cc in range(n - a) if (n - 1 - a - cc) in G]
        if rows and M.rref_mod(np.array(rows, dtype=np.int64), P).shape[0] == D * D: return n, sorted(G)[:12]
    return None, sorted(G)[:12]
if __name__ == "__main__":
    D, R = int(sys.argv[1]), int(sys.argv[2])
    bad = 0; worst = []
    for c in itertools.product(range(-R, R + 1), repeat=D - 1):
        i0 = idx((0,) + c); i1 = idx((random.randint(1, 50),) + c)
        if i0 != i1: bad += 1; print("tau-invariance FAIL", c, i0, i1)
        if i0 is not None:
            t, G = Tn_index((0,) + c, D * D + 2 * D)
            worst.append((i0, t, c, G))
    worst.sort(key=lambda r: -r[0])
    print("tau fails:", bad)
    for r in worst[:15]: print(r)
    print("cases where T_n alone needs > D^2-D+1:", [(r[0], r[1], r[2]) for r in worst if r[1] is None or r[1] > D * D - D + 1][:20])
