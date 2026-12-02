"""Case B probe: A1 = companion(chi) in the basis u_a = A1^a x, x = e_0, y_a = s_a, with s_b = 0 for every
b <= D-1 with (b+1) % m != 0 (the small generators of G all divisible by m). Hill-climb the injectivity index
(exact GF(p) screening). Usage: python caseB_climb.py D m seconds seed"""
import sys, time, random
import numpy as np
import injidx_modp as M
D, m, SECS, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
NMAX = D * D * D
free = [b for b in range(D) if (b + 1) % m == 0]
def build(c, s):
    A1 = np.zeros((D, D), dtype=np.int64)
    for a in range(D - 1): A1[a + 1, a] = 1
    A1[:, D - 1] = [-v for v in c]           # chi(t) = t^D + c_{D-1} t^{D-1} + ... + c_0
    x = np.zeros(D, dtype=np.int64); x[0] = 1
    y = np.zeros(D, dtype=np.int64)
    for b in free: y[b] = s[b]
    return A1, np.outer(x, y)
def score(c, s):
    A1, A2 = build(c, s)
    return M.index_mod([A1, A2], D, M.P1, NMAX) or 0
rng = random.Random(seed); best = 0; t0 = time.time(); R = 3
while time.time() - t0 < SECS:
    c = [rng.randint(-R, R) for _ in range(D)]; s = {b: rng.choice([v for v in range(-R, R + 1) if v]) for b in free}
    sc = score(c, s); stall = 0
    while stall < 200 and time.time() - t0 < SECS:
        c2, s2 = c[:], dict(s)
        if rng.random() < 0.7 or not free:
            k = rng.randrange(D); c2[k] = rng.randint(-R, R)
        else:
            k = rng.choice(free); s2[k] = rng.choice([v for v in range(-R, R + 1) if v])
        v = score(c2, s2)
        if v >= sc and v > 0:
            stall = 0 if v > sc else stall + 1; c, s, sc = c2, s2, v
        else:
            stall += 1
    if sc > best:
        best = sc; print(f"D={D} m={m} index={sc} (D^2-D+1={D*D-D+1}) chi_coeffs={c} s={s}", flush=True)
