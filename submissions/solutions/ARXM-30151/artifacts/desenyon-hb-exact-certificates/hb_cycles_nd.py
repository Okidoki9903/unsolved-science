#!/usr/bin/env python3
"""
Heavy-ball K-cycles in ANY dimension: exact certificates via Gram matrices.

A K-cycle (x_0..x_{K-1}) in R^d forces g_t = ((1+beta)x_t - x_{t+1} - beta x_{t-1})/gamma = sum_s M[t][s] x_s.
It is realized by some f in F_{mu,L} iff there are values f_t with, for all i != j (Taylor-Hendrickx-Glineur):
  f_i >= f_j + <g_j, x_i - x_j> + c[(1/L)|g_i-g_j|^2 + mu|x_i-x_j|^2 - 2(mu/L)<g_j-g_i, x_j-x_i>],  c = 1/(2(1-mu/L)).
Every inner product is linear in the Gram matrix W = (<x_s, x_r>), so a certificate is a rational PSD W (trace 1)
plus rational f with all K(K-1) inequalities exact. A PSD W is the Gram matrix of vectors in R^{rank W}.
"""
from __future__ import annotations

import sys
from fractions import Fraction as Fr

import hb_lyapunov as H


def Mmat(K, gamma, beta):
    M = [[Fr(0)] * K for _ in range(K)]
    for t in range(K):
        M[t][t] += 1 + beta
        M[t][(t + 1) % K] -= 1
        M[t][(t - 1) % K] -= beta
    return [[v / gamma for v in r] for r in M]


def ineq_coeffs(K, i, j, gamma, beta, mu, L):
    """Return (fi_coef, fj_coef, Q) with inequality  f_i - f_j - <W, Q> >= 0  (Q symmetric K x K)."""
    M = Mmat(K, gamma, beta)
    c = 1 / (2 * (1 - mu / L))
    ex = [Fr(int(s == i)) - Fr(int(s == j)) for s in range(K)]        # x_i - x_j in coordinates of x's
    dg = [M[i][s] - M[j][s] for s in range(K)]                         # g_i - g_j
    gj = M[j]

    def sym(a, b):
        return [[(a[p] * b[q] + a[q] * b[p]) / 2 for q in range(K)] for p in range(K)]
    Q = [[Fr(0)] * K for _ in range(K)]
    for coef, a, b in ((Fr(1), gj, ex), (c / L, dg, dg), (c * mu, ex, ex), (-c * 2 * mu / L, dg, ex)):
        S = sym(a, b)
        Q = [[Q[p][q] + coef * S[p][q] for q in range(K)] for p in range(K)]
    return Q


def verify_nd(K, gamma, beta, mu, L, W, f):
    gamma, beta, mu, L = map(Fr, (gamma, beta, mu, L))
    W = [[Fr(v) for v in r] for r in W]
    f = [Fr(v) for v in f]
    if any(W[p][q] != W[q][p] for p in range(K) for q in range(K)) or not H.psd_exact(W):
        return False, "W not symmetric PSD"
    # spread = sum_t |x_t - mean|^2 = tr(W) - (1/K) sum_{p,q} W_pq ; must be > 0 (non-constant cycle)
    if sum(W[p][p] for p in range(K)) - sum(W[p][q] for p in range(K) for q in range(K)) / K <= 0:
        return False, "constant sequence (not a cycle)"
    for i in range(K):
        for j in range(K):
            if i == j:
                continue
            Q = ineq_coeffs(K, i, j, gamma, beta, mu, L)
            if f[i] - f[j] - sum(W[p][q] * Q[p][q] for p in range(K) for q in range(K)) < 0:
                return False, f"interpolation inequality ({i},{j}) violated"
    return True, f"exact {K}-cycle in dimension <= rank(W)"


def find_nd(K, gamma, beta, mu, L):
    import cvxpy as cp
    import numpy as np
    W = cp.Variable((K, K), symmetric=True)
    f = cp.Variable(K)
    s = cp.Variable()
    cons = [W >> 0, cp.trace(W) - cp.sum(W) / K == 1, s <= 1]
    Qs = {}
    for i in range(K):
        for j in range(K):
            if i != j:
                Q = ineq_coeffs(K, i, j, Fr(gamma), Fr(beta), Fr(mu), Fr(L))
                Qs[(i, j)] = Q
                cons.append(f[i] - f[j] - cp.trace(np.array([[float(v) for v in r] for r in Q]) @ W) >= s)
    prob = cp.Problem(cp.Maximize(s), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        return None, None
    if s.value is None:
        return None, None
    margin = float(s.value)
    if margin < -1e-9:
        return None, margin
    # rationalize: W rounded (symmetrized), then f solved exactly as a feasible potential (difference constraints)
    Wv = (W.value + W.value.T) / 2
    lam, U = np.linalg.eigh(Wv)
    keep = [i for i in range(K) if lam[i] > 1e-9 * max(1.0, lam[-1])]
    Vf = U[:, keep] * np.sqrt(lam[keep])           # W ~ V V^T, V is K x rank
    for den in (10**4, 10**6, 10**8, 10**10):
        V = [[Fr(float(Vf[p][q])).limit_denominator(den) for q in range(len(keep))] for p in range(K)]
        Wr = [[sum(V[p][r] * V[q][r] for r in range(len(keep))) for q in range(K)] for p in range(K)]  # exactly PSD
        # f_i - f_j >= w_ij := <W,Q_ij>: shortest-path potentials (Bellman-Ford), exact
        w = {k: sum(Wr[p][q] * Q[p][q] for p in range(K) for q in range(K)) for k, Q in Qs.items()}
        # constraint f_j <= f_i - w_ij : edge i -> j with length -w_ij; potentials = shortest distances from 0
        dist = [Fr(0)] * K
        for _ in range(K):
            for (i, j), wij in w.items():
                if dist[i] - wij < dist[j]:
                    dist[j] = dist[i] - wij
        if all(dist[i] - w[(i, j)] >= dist[j] for (i, j) in w):
            ok, _ = verify_nd(K, gamma, beta, mu, L, Wr, dist)
            if ok:
                return {"K": K, "W": [[str(v) for v in r] for r in Wr], "f": [str(v) for v in dist]}, margin
    return None, margin


if __name__ == "__main__":
    import warnings
    warnings.filterwarnings("ignore")
    g, b, mu, Kmax = Fr(sys.argv[1]), Fr(sys.argv[2]), Fr(sys.argv[3]), int(sys.argv[4])
    for K in range(2, Kmax + 1):
        c, m = find_nd(K, g, b, mu, Fr(1))
        print(K, "margin", None if m is None else round(m, 6), "CERT" if c else "")
        if c:
            break
