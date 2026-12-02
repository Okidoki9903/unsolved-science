"""Regression: hb_lyap_h.interp equals the direct Taylor-Hendrickx-Glineur inequality on random 1D realizations,
for h = 1, 2, 3 (independent of hb_lyapunov)."""
import random, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
import itertools
import hb_lyap_h as Hh
mu, L = Fr(1, 100), Fr(1); c = 1 / (2 * (1 - mu / L))
def direct(fi, fj, xi, xj, gi, gj):
    dx, dg = xi - xj, gi - gj
    return fi - fj - gj * dx - c * (dg * dg / L + mu * dx * dx - 2 * (mu / L) * (gj - gi) * (xj - xi))
random.seed(7); ok = True
for h in (1, 2, 3):
    for _ in range(30):
        gam, bet = Fr(random.randint(1, 30), 10), Fr(random.randint(0, 9), 10)
        dim, pts, X, G, F = Hh.structure(gam, bet, h)
        vals = [Fr(random.randint(-9, 9), 7) for _ in range(dim)]
        fvals = [Fr(random.randint(0, 9)) for _ in range(h + 2)]
        ev = lambda v: sum(a * b for a, b in zip(v, vals))
        fv = lambda p: 0 if p == "*" else fvals[p + h]
        for i, j in itertools.permutations(pts, 2):
            lin, Q = Hh.interp(i, j, X, G, F, mu, L, dim)
            val = sum(a * b for a, b in zip(lin, fvals)) + sum(Q[p][q] * vals[p] * vals[q] for p in range(dim) for q in range(dim))
            ok &= val == direct(fv(i), fv(j), ev(X[i]), ev(X[j]), ev(G[i]), ev(G[j]))
print("hb_lyap_h interpolation regression:", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
