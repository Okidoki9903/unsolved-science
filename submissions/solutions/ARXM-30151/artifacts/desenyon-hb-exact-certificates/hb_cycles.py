#!/usr/bin/env python3
"""
Heavy-ball cycles in dimension one: exact certificates (ARXM-30151, Open problem 2 of arXiv:2502.19916).

HB_{gamma,beta}:  x_{t+1} = x_t - gamma f'(x_t) + beta (x_t - x_{t-1}),  f in F_{mu,L} (L-smooth, mu-strongly convex).
A K-cycle is a K-periodic HB trajectory (x_0..x_{K-1}) of some f in F_{mu,L}. The gradients it needs are forced:
    g_t = ((1+beta) x_t - x_{t+1} - beta x_{t-1}) / gamma        (indices mod K)
In dimension one such an f exists iff, after sorting the points, equal points have equal g and every
consecutive pair satisfies  mu (x_b - x_a) <= g_b - g_a <= L (x_b - x_a).
(Necessity: f' is mu/L-bi-Lipschitz monotone. Sufficiency: take f' piecewise linear through the points, slope mu
outside their hull, and integrate.) A K-cycle on R is also a cycle on R^d (embed on a line), so every
certificate below is a lower-bound witness that HB does NOT converge for (gamma, beta) on F_{mu,L}.

verify_cycle()  : exact (fractions.Fraction) check of a rational certificate.  No floating point.
find_cycle()    : LP search (scipy) over orderings given by rotation number p/K, then exact rationalization.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction as Fr

try:  # search only; the verifier needs nothing
    import numpy as np
    from scipy.optimize import linprog
except ImportError:  # pragma: no cover
    np = None


def gradients(X, gamma, beta):
    K = len(X)
    return [((1 + beta) * X[t] - X[(t + 1) % K] - beta * X[(t - 1) % K]) / gamma for t in range(K)]


def verify_cycle(X, gamma, beta, mu, L):
    """Exact check. Returns (ok, message)."""
    X = [Fr(v) for v in X]
    gamma, beta, mu, L = map(Fr, (gamma, beta, mu, L))
    if not (0 < mu <= L and gamma > 0):
        return False, "need 0 < mu <= L, gamma > 0"
    K = len(X)
    if K < 2 or len(set(X)) < 2:
        return False, "cycle must have at least two distinct points"
    G = gradients(X, gamma, beta)
    pts = sorted(set(zip(X, G)))
    xs = [p[0] for p in pts]
    if len(set(xs)) != len(xs):
        return False, "two equal points with different gradients"
    for (xa, ga), (xb, gb) in zip(pts, pts[1:]):
        d, dg = xb - xa, gb - ga
        if not (mu * d <= dg <= L * d):
            return False, f"slope {dg / d} outside [{mu}, {L}] between x={xa} and x={xb}"
    return True, f"exact {K}-cycle with {len(pts)} distinct points"


def orderings(K, max_p=None):
    """Candidate sort orders for rotation numbers p/K (gcd(p,K)=1): sort t by cos(2 pi p t / K + phase)."""
    seen = set()
    for p in range(1, (K + 1) // 2 + 1):
        if math.gcd(p, K) != 1 or (max_p and p > max_p):
            continue
        for phase in (0.0, math.pi / K):
            key = [math.cos(2 * math.pi * p * t / K + phase) for t in range(K)]
            order = tuple(sorted(range(K), key=lambda t: (key[t], t)))
            if order not in seen:
                seen.add(order)
                yield p, order


def lp_cycle(K, order, gamma, beta, mu, L):
    """Find X with sorted order `order`, x_max - x_min = 1, satisfying the 1D interpolation constraints."""
    # g = M X / gamma, M = (1+beta) I - J - beta J^{-1}
    M = np.zeros((K, K))
    for t in range(K):
        M[t, t] += 1 + beta
        M[t, (t + 1) % K] -= 1
        M[t, (t - 1) % K] -= beta
    M /= gamma
    A, b = [], []
    for a, c in zip(order, order[1:]):
        e = np.zeros(K); e[c] += 1; e[a] -= 1          # d = x_c - x_a >= 0
        dg = M[c] - M[a]
        A.append(-e); b.append(0.0)
        A.append(mu * e - dg); b.append(0.0)            # mu d <= dg
        A.append(dg - L * e); b.append(0.0)             # dg <= L d
    Aeq = np.zeros((2, K)); Aeq[0, order[-1]] = 1; Aeq[0, order[0]] = -1; Aeq[1, order[0]] = 1
    res = linprog(np.zeros(K), A_ub=np.array(A), b_ub=np.array(b), A_eq=Aeq, b_eq=[1.0, 0.0],
                  bounds=[(None, None)] * K, method="highs")
    return res.x if res.status == 0 else None


def exact_from_float(Xf, K, order, gamma, beta, mu, L):
    for den in (10**4, 10**6, 10**8, 10**10):
        X = [Fr(v).limit_denominator(den) for v in Xf]
        ok, _ = verify_cycle(X, gamma, beta, mu, L)
        if ok:
            return X
    return exact_from_active(Xf, K, order, gamma, beta, mu, L)


def _rows(K, order, gamma, beta, mu, L):
    """Exact constraint rows (a, kind) with a.X >= 0 (kind 'ineq') for the 1D interpolation LP."""
    M = [[Fr(0)] * K for _ in range(K)]
    for t in range(K):
        M[t][t] += 1 + beta
        M[t][(t + 1) % K] -= 1
        M[t][(t - 1) % K] -= beta
    M = [[v / gamma for v in row] for row in M]
    rows = []
    for a, c in zip(order, order[1:]):
        e = [Fr(0)] * K
        e[c] += 1
        e[a] -= 1
        dg = [M[c][i] - M[a][i] for i in range(K)]
        rows.append(e)                                          # d >= 0
        rows.append([dg[i] - mu * e[i] for i in range(K)])      # dg - mu d >= 0
        rows.append([L * e[i] - dg[i] for i in range(K)])       # L d - dg >= 0
    return rows


def exact_from_active(Xf, K, order, gamma, beta, mu, L, tol=1e-7):
    """Solve exactly the system {active rows = 0, x_max - x_min = 1, x_min = 0} at the float vertex."""
    gamma, beta, mu, L = map(Fr, (gamma, beta, mu, L))
    rows = _rows(K, order, gamma, beta, mu, L)
    act = [r for r in rows if abs(sum(float(a) * x for a, x in zip(r, Xf))) <= tol * (1 + sum(abs(float(a)) for a in r))]
    norm1 = [Fr(0)] * K
    norm1[order[-1]] += 1
    norm1[order[0]] -= 1
    norm2 = [Fr(0)] * K
    norm2[order[0]] = Fr(1)
    A = act + [norm1, norm2]
    b = [Fr(0)] * len(act) + [Fr(1), Fr(0)]
    # Gaussian elimination (exact); pick the solution closest to the float one among the affine solution set
    m = len(A)
    Mx = [row[:] + [bb] for row, bb in zip(A, b)]
    piv, r = [], 0
    for c in range(K):
        pr = next((i for i in range(r, m) if Mx[i][c] != 0), None)
        if pr is None:
            continue
        Mx[r], Mx[pr] = Mx[pr], Mx[r]
        Mx[r] = [v / Mx[r][c] for v in Mx[r]]
        for i in range(m):
            if i != r and Mx[i][c] != 0:
                f = Mx[i][c]
                Mx[i] = [x - f * y for x, y in zip(Mx[i], Mx[r])]
        piv.append(c)
        r += 1
    if any(all(v == 0 for v in Mx[i][:K]) and Mx[i][K] != 0 for i in range(r, m)):
        return None
    free = [c for c in range(K) if c not in piv]
    X = [Fr(0)] * K
    for c in free:  # free coordinates: take rounded float values
        X[c] = Fr(Xf[c]).limit_denominator(10**6)
    for i, c in enumerate(piv):
        X[c] = Mx[i][K] - sum(Mx[i][f] * X[f] for f in free)
    ok, _ = verify_cycle(X, gamma, beta, mu, L)
    return X if ok else None


def find_cycle(gamma, beta, mu, L, Kmax=40, max_p=None):
    g, b, m, l = (float(v) for v in (gamma, beta, mu, L))
    for K in range(2, Kmax + 1):
        for p, order in orderings(K, max_p):
            Xf = lp_cycle(K, order, g, b, m, l)
            if Xf is None:
                continue
            X = exact_from_float(Xf, K, order, gamma, beta, mu, L)
            if X is not None:
                return K, p, X
    return None


if __name__ == "__main__":
    gamma, beta, mu, L = (Fr(a) for a in sys.argv[1:5])
    r = find_cycle(gamma, beta, mu, L, Kmax=int(sys.argv[5]) if len(sys.argv) > 5 else 40)
    print(r if r is None else (r[0], r[1], [str(v) for v in r[2]], verify_cycle(r[2], gamma, beta, mu, L)))
