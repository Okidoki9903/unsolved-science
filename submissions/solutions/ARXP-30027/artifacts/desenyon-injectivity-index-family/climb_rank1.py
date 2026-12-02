"""Hill-climb for counterexamples to 'rank-one A2 => i(A) <= D^2-D+1' with GENERAL A1 (entries in {-1,0,1})
and A2 = x y^T (x, y in {-1,0,1}^D). Exact GF(p) screening. Usage: python climb_rank1.py D seconds"""
import sys, time, random
import numpy as np
from multiprocessing import Pool
import injidx_modp as M
D = int(sys.argv[1]); SECS = float(sys.argv[2]); NMAX = D * D + 3 * D
def score(a1, x, y):
    A1 = a1.reshape(D, D); A2 = np.outer(x, y)
    return M.index_mod([A1, A2], D, M.P1, NMAX) or 0
def worker(seed):
    rng = random.Random(seed); best = (0, None); t0 = time.time()
    while time.time() - t0 < SECS:
        a1 = np.array([rng.choice((-1, 0, 0, 1)) for _ in range(D * D)], dtype=np.int64)
        x = np.array([rng.choice((-1, 0, 1)) for _ in range(D)], dtype=np.int64)
        y = np.array([rng.choice((-1, 0, 1)) for _ in range(D)], dtype=np.int64)
        s = score(a1, x, y); stall = 0
        while stall < 300 and time.time() - t0 < SECS:
            which = rng.random(); old = None
            if which < 0.8:
                k = rng.randrange(D * D); old = ('a', k, a1[k]); a1[k] = rng.choice([v for v in (-1, 0, 1) if v != a1[k]])
            elif which < 0.9:
                k = rng.randrange(D); old = ('x', k, x[k]); x[k] = rng.choice([v for v in (-1, 0, 1) if v != x[k]])
            else:
                k = rng.randrange(D); old = ('y', k, y[k]); y[k] = rng.choice([v for v in (-1, 0, 1) if v != y[k]])
            s2 = score(a1, x, y)
            if s2 >= s and s2 > 0:
                stall = 0 if s2 > s else stall + 1; s = s2
            else:
                t, k, v = old
                if t == 'a': a1[k] = v
                elif t == 'x': x[k] = v
                else: y[k] = v
                stall += 1
        if s > best[0]: best = (s, (a1.reshape(D, D).tolist(), x.tolist(), y.tolist()))
    return best
if __name__ == "__main__":
    with Pool(9) as p: res = p.map(worker, range(7000 + D, 7009 + D))
    res.sort(key=lambda t: -t[0])
    print(f"D={D}: best per worker {[r[0] for r in res]}  (D^2-D+1 = {D*D-D+1})"); print("best:", res[0][1])
