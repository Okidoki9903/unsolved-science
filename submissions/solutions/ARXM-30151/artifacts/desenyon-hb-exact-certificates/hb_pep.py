#!/usr/bin/env python3
"""Performance estimation (PEP) for heavy-ball on F_{mu,L}: worst case of f(x_N) - f* over ALL f in F_{mu,L} (any
dimension) and all starts with ||x_0 - x*|| <= 1, x_{-1} = x_0. Exact SDP formulation (Taylor-Hendrickx-Glineur
interpolation); values are numerical (SDP), used here to observe how the worst case evolves with N.
Gram basis: x_0, g_0, ..., g_N (x* = 0, g* = 0, f* = 0); x_{t+1} = x_t - gamma g_t + beta (x_t - x_{t-1})."""
import sys
from fractions import Fraction as Fr

import cvxpy as cp
import numpy as np


def pep(gamma, beta, mu, L, N):
    dim = N + 2                                     # x0, g0..gN
    e = np.eye(dim)
    X = [e[0]]                                      # x_0
    G = [e[1 + t] for t in range(N + 1)]
    xprev = e[0]
    for t in range(N):
        xn = X[t] - gamma * G[t] + beta * (X[t] - xprev)
        xprev = X[t]
        X.append(xn)
    pts = [(np.zeros(dim), np.zeros(dim), None)] + [(X[t], G[t], t) for t in range(N + 1)]
    W = cp.Variable((dim, dim), PSD=True)
    F = cp.Variable(N + 1)
    fv = lambda idx: 0 if idx is None else F[idx]  # noqa: E731
    c = 1 / (2 * (1 - mu / L))
    cons = [cp.quad_form(e[0], W) <= 1] if False else [W[0, 0] <= 1]
    for (xi, gi, i) in pts:
        for (xj, gj, j) in pts:
            if i == j:
                continue
            dx, dg = xi - xj, gi - gj
            M = (np.outer(gj, dx) + np.outer(dx, gj)) / 2 \
                + c * ((1 / L) * np.outer(dg, dg) + mu * np.outer(dx, dx) - (mu / L) * (np.outer(dg, dx) + np.outer(dx, dg)))
            cons.append(fv(i) - fv(j) - cp.trace(M @ W) >= 0)
    prob = cp.Problem(cp.Maximize(F[N]), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.value


if __name__ == "__main__":
    import warnings
    warnings.filterwarnings("ignore")
    gamma, beta, mu = (float(Fr(a)) for a in sys.argv[1:4])
    Ns = [int(n) for n in sys.argv[4].split(",")]
    for N in Ns:
        v = pep(gamma, beta, mu, 1.0, N)
        print(f"N={N:4d}  worst-case f(x_N)-f* = {v:.6e}", flush=True)
