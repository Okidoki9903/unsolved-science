"""Hill-climb for a qutrit CP map with primitivity index 8 (the Rahaman/Ekblad upper bound 2(D-1)^2).
Kraus entries in {-1,0,1}; d = 2 or 3 operators. Exact score = primitivity index (primidx.prim_index).
Usage: python climb_p.py d seconds"""
import sys, random, time
from multiprocessing import Pool
import primidx as P
d = int(sys.argv[1]); SECS = float(sys.argv[2])
def score(As):
    p, dims = P.prim_index(As, nmax=10)
    return (p or 0) + (0 if p else 0)
def worker(seed):
    rng = random.Random(seed); best = (0, None); t0 = time.time()
    while time.time() - t0 < SECS:
        As = [[[rng.choice((-1, 0, 0, 1)) for _ in range(3)] for _ in range(3)] for _ in range(d)]
        s = score(As); stall = 0
        while stall < 150 and time.time() - t0 < SECS:
            k, i, j = rng.randrange(d), rng.randrange(3), rng.randrange(3)
            old = As[k][i][j]; As[k][i][j] = rng.choice([v for v in (-1, 0, 1) if v != old])
            s2 = score(As)
            if s2 >= s and s2 > 0:
                stall = 0 if s2 > s else stall + 1; s = s2
            else:
                As[k][i][j] = old; stall += 1
            if s > best[0]: best = (s, [[r[:] for r in A] for A in As])
    return best
if __name__ == "__main__":
    with Pool(9) as pool: res = pool.map(worker, range(100 * d, 100 * d + 9))
    res.sort(key=lambda r: -r[0])
    print(f"d={d}: best per worker {[r[0] for r in res]}"); print("best:", res[0][1])
