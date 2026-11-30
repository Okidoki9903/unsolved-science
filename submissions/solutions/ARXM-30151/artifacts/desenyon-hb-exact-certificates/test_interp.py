"""Regression test: the F_{mu,L} interpolation inequality used by hb_lyapunov.interp and hb_cycles_nd.ineq_coeffs
must equal the direct Taylor-Hendrickx-Glineur formula, and be tight on f = mu x^2 / 2.
(An earlier version had the sign of the -2(mu/L)<g_j-g_i, x_j-x_i> term flipped; this test catches that.)"""
import random, sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as Fr
import hb_lyapunov as H, hb_cycles_nd as N, hb_cycles as C
mu, L = Fr(1, 100), Fr(1); c = 1 / (2 * (1 - mu / L))
def direct(fi, fj, xi, xj, gi, gj):
    dx, dg = xi - xj, gi - gj
    return fi - fj - gj * dx - c * (dg * dg / L + mu * dx * dx - 2 * (mu / L) * (gj - gi) * (xj - xi))
ok = direct(mu / 2 * 9, mu / 2, Fr(3), Fr(1), 3 * mu, mu) == 0 and direct(L / 2 * 9, L / 2, Fr(3), Fr(1), 3 * L, L) == 0
g, b = Fr(3), Fr(9, 10); X = [Fr(1), Fr(1, 2), Fr(0)]; G = C.gradients(X, g, b)
pts = sorted(zip(X, G)); f = {pts[0][0]: Fr(0)}
for (xa, ga), (xb, gb) in zip(pts, pts[1:]): f[xb] = f[xa] + (ga + gb) / 2 * (xb - xa)
F = [f[x] for x in X]; W = [[X[p] * X[q] for q in range(3)] for p in range(3)]
ok &= all(F[i] - F[j] - sum(W[p][q] * N.ineq_coeffs(3, i, j, g, b, mu, L)[p][q] for p in range(3) for q in range(3))
          == direct(F[i], F[j], X[i], X[j], G[i], G[j]) for i in range(3) for j in range(3) if i != j)
random.seed(3)
for _ in range(50):
    gam, bet = Fr(random.randint(1, 30), 10), Fr(random.randint(0, 9), 10)
    Xv, Gv, Fv = H.point_vectors(gam, bet)
    vals = [Fr(random.randint(-9, 9), 7) for _ in range(5)]
    fv = {"star": Fr(0), "tm1": Fr(random.randint(0, 9)), "t": Fr(random.randint(0, 9)), "tp1": Fr(random.randint(0, 9))}
    ev = lambda vec: sum(a * v for a, v in zip(vec, vals))
    for i, j in H.pairs():
        lin, Q = H.interp(i, j, Xv, Gv, Fv, mu, L)
        val = sum(a * b for a, b in zip(lin, [fv["tm1"], fv["t"], fv["tp1"]])) + sum(Q[p][q] * vals[p] * vals[q] for p in range(5) for q in range(5))
        ok &= val == direct(fv[i], fv[j], ev(Xv[i]), ev(Xv[j]), ev(Gv[i]), ev(Gv[j]))
print("interpolation inequality regression:", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
