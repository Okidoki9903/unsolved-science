#!/usr/bin/env python3
"""
Exact NON-EXISTENCE of heavy-ball K-cycles in ANY dimension (dual of the Gram SDP in hb_cycles_nd.py).

A K-cycle needs W >= 0 (Gram of x_0..x_{K-1}), spread(W) = <C, W> > 0 (C = I - 11^T/K), and f with
f_i - f_j - <Q_ij, W> >= 0 for all i != j.  Certificate: lam_ij >= 0 (rational) with
    sum_{i != j} lam_ij (e_i - e_j) = 0          (function values cancel)
    S := sum lam_ij Q_ij - tau C  is PSD,  tau > 0.
Then for any candidate: 0 <= sum lam_ij (f_i - f_j - <Q_ij,W>) = -<S, W> - tau <C, W> < 0. Contradiction.
All Q_ij and C annihilate the all-ones vector (HB and F_{mu,L} are translation invariant), so PSD of S is checked
exactly on the complement of 1 via the basis e_k - e_{K-1}.
"""
from __future__ import annotations

import sys
from fractions import Fraction as Fr

import hb_cycles_nd as ND
import hb_lyapunov as H


def basis_change(K):
    """B (K x (K-1)): columns e_k - e_{K-1}; spans the complement of 1 for translation-invariant forms."""
    return [[Fr(int(i == k)) - Fr(int(i == K - 1)) for k in range(K - 1)] for i in range(K)]


def reduce(S, B):
    K, r = len(B), len(B[0])
    return [[sum(B[p][a] * S[p][q] * B[q][b] for p in range(K) for q in range(K)) for b in range(r)] for a in range(r)]


def Cmat(K):
    return [[Fr(int(p == q)) - Fr(1, K) for q in range(K)] for p in range(K)]


def verify(K, gamma, beta, mu, L, lam, tau):
    gamma, beta, mu, L, tau = map(Fr, (gamma, beta, mu, L, tau))
    lam = {tuple(map(int, k.split(","))): Fr(v) for k, v in lam.items()}
    if tau <= 0 or any(v < 0 for v in lam.values()) or any(i == j for i, j in lam):
        return False, "sign conditions"
    flow = [Fr(0)] * K
    for (i, j), v in lam.items():
        flow[i] += v
        flow[j] -= v
    if any(flow):
        return False, "function values do not cancel"
    S = [[-tau * c for c in row] for row in Cmat(K)]
    for (i, j), v in lam.items():
        Q = ND.ineq_coeffs(K, i, j, gamma, beta, mu, L)
        S = [[S[p][q] + v * Q[p][q] for q in range(K)] for p in range(K)]
    if any(sum(S[p]) != 0 for p in range(K)):
        return False, "S does not annihilate the all-ones vector"
    return (H.psd_exact(reduce(S, basis_change(K))), "PSD on complement of 1 (exact)")


def find(K, gamma, beta, mu, L):
    import cvxpy as cp
    import numpy as np
    pairs = [(i, j) for i in range(K) for j in range(K) if i != j]
    Qs = {k: np.array([[float(v) for v in r] for r in ND.ineq_coeffs(K, k[0], k[1], Fr(gamma), Fr(beta), Fr(mu), Fr(L))]) for k in pairs}
    B = np.array([[float(v) for v in r] for r in basis_change(K)])
    C = np.array([[float(v) for v in r] for r in Cmat(K)])
    lam = {k: cp.Variable(nonneg=True) for k in pairs}
    tau = cp.Variable()
    S = sum(lam[k] * Qs[k] for k in pairs) - tau * C
    Sr = B.T @ S @ B
    cons = [(Sr + Sr.T) / 2 >> 0, sum(lam.values()) == 1]
    for i in range(K):
        cons.append(sum(lam[(i, j)] for j in range(K) if j != i) - sum(lam[(j, i)] for j in range(K) if j != i) == 0)
    prob = cp.Problem(cp.Maximize(tau), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        try:
            prob.solve(solver=cp.SCS, eps=1e-11, max_iters=500000)
        except Exception:
            return None, ("solver failed", None)
    if prob.status not in ("optimal", "optimal_inaccurate") or tau.value is None or tau.value <= 1e-12:
        return None, (prob.status, None if tau.value is None else float(tau.value))
    t = tau  # certify with tau/2 below (strict slack (tau/2) C on the complement of 1)
    for den in (10**8, 10**10, 10**12, 10**14, 10**16):
        lr = {k: max(Fr(0), Fr(float(v.value)).limit_denominator(den)) for k, v in lam.items()}
        # exact projection onto zero-flow: lam_ij -= (flow_i - flow_j)/(2K); then a uniform shift (zero flow) for lam >= 0
        flow = [Fr(0)] * K
        for (i, j), v in lr.items():
            flow[i] += v
            flow[j] -= v
        lr = {(i, j): v - (flow[i] - flow[j]) / (2 * K) for (i, j), v in lr.items()}
        shift = max(Fr(0), -min(lr.values()))
        lr = {k: v + shift for k, v in lr.items()}
        tq = Fr(float(tau.value) / 2).limit_denominator(den)
        cert = {"lam": {f"{i},{j}": str(v) for (i, j), v in lr.items() if v}, "tau": str(tq)}
        ok, _ = verify(K, gamma, beta, mu, L, cert["lam"], cert["tau"])
        if ok:
            return cert, ("ok", float(t.value))
    return None, ("rounding failed", float(t.value))


if __name__ == "__main__":
    import json
    import warnings
    warnings.filterwarnings("ignore")
    g, b, mu, Kmax = Fr(sys.argv[1]), Fr(sys.argv[2]), Fr(sys.argv[3]), int(sys.argv[4])
    out = {"gamma": str(g), "beta": str(b), "mu": str(mu), "L": "1", "certs": {}}
    for K in range(2, Kmax + 1):
        c, info = find(K, g, b, mu, Fr(1))
        print(K, info, flush=True)
        if c is None:
            break
        out["certs"][str(K)] = c
    out["Kmax"] = max([int(k) for k in out["certs"]] or [1])
    if len(sys.argv) > 5:
        json.dump(out, open(sys.argv[5], "w"))
