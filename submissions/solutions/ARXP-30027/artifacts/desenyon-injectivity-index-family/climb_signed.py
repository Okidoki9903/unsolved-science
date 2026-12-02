"""Hill-climb over 0/1 pairs (A1, A2) in M_D to maximize the injectivity index (exact GF(p) screening).
Accepts moves that do not decrease the index (plateau walking); random restarts. Usage: python climb.py D seconds"""
import sys, time, random
import numpy as np
from multiprocessing import Pool
import injidx_modp as M

D = int(sys.argv[1]); SECS = float(sys.argv[2]); NMAX = D * D + 2 * D

def score(bits):
    A1 = bits[:D * D].reshape(D, D); A2 = bits[D * D:].reshape(D, D)
    r = M.index_mod([A1, A2], D, M.P1, NMAX)
    return r or 0

def worker(seed):
    rng = random.Random(seed); best, bestbits = 0, None; t0 = time.time()
    while time.time() - t0 < SECS:
        bits = np.array([rng.choice((-1, 1)) if rng.random() < 0.25 else 0 for _ in range(2 * D * D)], dtype=np.int64)
        s = score(bits); stall = 0
        while stall < 400 and time.time() - t0 < SECS:
            k = rng.randrange(2 * D * D); old = bits[k]; bits[k] = rng.choice([v for v in (-1, 0, 1) if v != old])
            s2 = score(bits)
            if s2 >= s and s2 > 0:
                if s2 > s: stall = 0
                s = s2
            else:
                bits[k] = old
            stall += 1
        if s > best:
            best, bestbits = s, bits.copy()
    return best, None if bestbits is None else bestbits.tolist()

if __name__ == "__main__":
    with Pool(9) as p:
        res = p.map(worker, range(9 * 1000 + D, 9 * 1000 + D + 9))
    res.sort(key=lambda t: -t[0])
    print(f"D={D}: best indices per worker: {[r[0] for r in res]}  (D^2-D+1 = {D*D-D+1}, D^2+2D-4 = {D*D+2*D-4})")
    b = res[0][1]; print("best pair:", np.array(b[:D*D]).reshape(D, D).tolist(), np.array(b[D*D:]).reshape(D, D).tolist())
