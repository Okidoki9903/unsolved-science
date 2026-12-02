#!/usr/bin/env python3
"""
Exact PEP-style Lyapunov certificates for heavy-ball on F_{mu,L} (ARXM-30151, arXiv:2502.19916 Open problem 2).

Lyapunov form (as in arXiv:2502.19916, from Taylor-Van Scoy-Lessard 2018):
    V_t = l1 (f_t - f*) + l2 (f_{t-1} - f*) + q(x_{t-1}-x*, g_{t-1}, x_t-x*, g_t),   q homogeneous quadratic (P, 4x4)
Claims certified, for ALL f in F_{mu,L} in ANY dimension and all HB iterates:
    (A) V_{t+1} <= rho V_t          (B) f_{t+1} - f* <= V_{t+1}
so f(x_t) - f* <= rho^{t-1} V_1 and, if rho < 1, HB converges linearly.

Gram/S-procedure certificate: with x* = 0, g* = 0, f* = 0 and basis (x_{t-1}, x_t, g_{t-1}, g_t, g_{t+1}),
x_{t+1} = (1+beta) x_t - beta x_{t-1} - gamma g_t, every interpolation inequality I_ij >= 0 of F_{mu,L}
(Taylor-Hendrickx-Glineur 2017) between points i,j in {*, t-1, t, t+1} is "linear part in (f_{t-1}, f_t, f_{t+1})
+ quadratic form in the basis". (A) holds if  V_{t+1} - rho V_t + sum lam_ij I_ij = -S_A  with lam >= 0,
its linear part identically 0 and S_A PSD; likewise (B) with multipliers nu. Since the identity holds as polynomials
in inner products, it holds in every dimension.

verify_lyapunov() checks a rational certificate exactly (Fractions, exact LDL^T). find_lyapunov() searches by SDP.
"""
from __future__ import annotations

import itertools
from fractions import Fraction as Fr

POINTS = ["star", "tm1", "t", "tp1"]
NB = 5  # basis x_{t-1}, x_t, g_{t-1}, g_t, g_{t+1}


def point_vectors(gamma, beta):
    z = [Fr(0)] * NB

    def e(i):
        v = [Fr(0)] * NB
        v[i] = Fr(1)
        return v
    xtp1 = [-beta, 1 + beta, Fr(0), -gamma, Fr(0)]
    X = {"star": z, "tm1": e(0), "t": e(1), "tp1": xtp1}
    G = {"star": z, "tm1": e(2), "t": e(3), "tp1": e(4)}
    F = {"star": [Fr(0)] * 3, "tm1": [Fr(1), 0, 0], "t": [Fr(0), 1, 0], "tp1": [Fr(0), 0, 1]}
    F = {k: [Fr(v) for v in f] for k, f in F.items()}
    return X, G, F


def outer(a, b):
    """symmetrized a b^T"""
    return [[(a[i] * b[j] + a[j] * b[i]) / 2 for j in range(NB)] for i in range(NB)]


def madd(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(len(A))] for i in range(len(A))]


def mscale(A, s):
    return [[s * v for v in row] for row in A]


def zeros():
    return [[Fr(0)] * NB for _ in range(NB)]


def interp(i, j, X, G, F, mu, L):
    """I_ij = f_i - f_j - <g_j, x_i - x_j> - c[(1/L)|g_i-g_j|^2 + mu|x_i-x_j|^2 - 2(mu/L)<g_j-g_i, x_j-x_i>] >= 0."""
    c = 1 / (2 * (1 - mu / L))
    dx = [a - b for a, b in zip(X[i], X[j])]
    dg = [a - b for a, b in zip(G[i], G[j])]
    lin = [a - b for a, b in zip(F[i], F[j])]
    Q = mscale(outer(G[j], dx), -1)
    Q = madd(Q, mscale(outer(dg, dg), -c / L))
    Q = madd(Q, mscale(outer(dx, dx), -c * mu))
    Q = madd(Q, mscale(outer(dg, dx), c * 2 * mu / L))  # -c * (-2(mu/L)<g_j-g_i, x_j-x_i>) = +2c(mu/L)<dg, dx>
    return lin, Q


def pairs():
    return [(i, j) for i, j in itertools.permutations(POINTS, 2)]


def V_parts(l1, l2, P, which, X, G):
    """linear (3) and quadratic (5x5) parts of V_t (which='t') or V_{t+1} (which='tp1')."""
    if which == "t":
        vecs = [X["tm1"], G["tm1"], X["t"], G["t"]]
        lin = [l2, l1, Fr(0)]
    else:
        vecs = [X["t"], G["t"], X["tp1"], G["tp1"]]
        lin = [Fr(0), l2, l1]
    Q = zeros()
    for a in range(4):
        for b in range(4):
            if P[a][b]:
                Q = madd(Q, mscale(outer(vecs[a], vecs[b]), P[a][b]))
    return lin, Q


def span_basis(vectors):
    """Exact row basis T (r x NB) of the span of `vectors` and a right inverse Tp (NB x r) with T Tp = I."""
    rows = []
    for v in vectors:
        w = list(v)
        for r in rows:
            piv = next(i for i, x in enumerate(r) if x != 0)
            if w[piv]:
                f = w[piv] / r[piv]
                w = [a - f * b for a, b in zip(w, r)]
        if any(w):
            rows.append(w)
    r = len(rows)
    TTt = [[sum(a * b for a, b in zip(rows[i], rows[j])) for j in range(r)] for i in range(r)]
    inv = _inverse(TTt)
    Tp = [[sum(rows[k][i] * inv[k][j] for k in range(r)) for j in range(r)] for i in range(NB)]
    return rows, Tp


def _inverse(A):
    n = len(A)
    M = [row[:] + [Fr(int(i == j)) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[p] = M[p], M[c]
        M[c] = [v / M[c][c] for v in M[c]]
        for i in range(n):
            if i != c and M[i][c]:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return [row[n:] for row in M]


def reduce_form(Q, T, Tp):
    """Q' = Tp^T Q Tp; exact check that Q == T^T Q' T (Q lives on span T)."""
    r = len(T)
    Qr = [[sum(Tp[a][i] * Q[a][b] * Tp[b][j] for a in range(NB) for b in range(NB)) for j in range(r)] for i in range(r)]
    back = [[sum(T[i][a] * Qr[i][j] * T[j][b] for i in range(r) for j in range(r)) for b in range(NB)] for a in range(NB)]
    return Qr, back == Q


B_POINTS = ["star", "t", "tp1"]


def b_pairs():
    return [(i, j) for i, j in itertools.permutations(B_POINTS, 2)]


def psd_exact(G):
    n = len(G)
    A = [row[:] for row in G]
    alive = list(range(n))
    while alive:
        k = alive.pop(0)
        d = A[k][k]
        if d < 0:
            return False
        if d == 0:
            if any(A[k][j] != 0 for j in alive):
                return False
            continue
        for i in alive:
            if A[i][k]:
                f = A[i][k] / d
                for j in alive:
                    A[i][j] -= f * A[k][j]
    return True


def residuals(cert, gamma, beta, mu, L):
    gamma, beta, mu, L = map(Fr, (gamma, beta, mu, L))
    rho = Fr(cert["rho"])
    l1, l2 = Fr(cert["l1"]), Fr(cert["l2"])
    P = [[Fr(v) for v in row] for row in cert["P"]]
    lam = {tuple(k.split(",")): Fr(v) for k, v in cert["lam"].items()}
    nu = {tuple(k.split(",")): Fr(v) for k, v in cert["nu"].items()}
    X, G, F = point_vectors(gamma, beta)
    lt, Qt = V_parts(l1, l2, P, "t", X, G)
    l1p, Q1p = V_parts(l1, l2, P, "tp1", X, G)
    # (A)
    linA = [a - rho * b for a, b in zip(l1p, lt)]
    QA = madd(Q1p, mscale(Qt, rho), -1)
    for (i, j), w in lam.items():
        li, Qi = interp(i, j, X, G, F, mu, L)
        linA = [a + w * b for a, b in zip(linA, li)]
        QA = madd(QA, mscale(Qi, w))
    # (B): f_{t+1} - V_{t+1} + sum nu I = -S_B
    linB = [Fr(0) - a for a in l1p]
    linB[2] += 1
    QB = mscale(Q1p, -1)
    for (i, j), w in nu.items():
        li, Qi = interp(i, j, X, G, F, mu, L)
        linB = [a + w * b for a, b in zip(linB, li)]
        QB = madd(QB, mscale(Qi, w))
    return rho, lam, nu, P, linA, QA, linB, QB


def verify_lyapunov(cert, gamma, beta, mu, L):
    rho, lam, nu, P, linA, QA, linB, QB = residuals(cert, gamma, beta, mu, L)
    X, G, _ = point_vectors(Fr(gamma), Fr(beta))
    TA, TpA = span_basis([X[k] for k in POINTS] + [G[k] for k in POINTS])
    TB, TpB = span_basis([X[k] for k in B_POINTS] + [G[k] for k in B_POINTS])
    QAr, okA = reduce_form(mscale(QA, -1), TA, TpA)
    QBr, okB = reduce_form(mscale(QB, -1), TB, TpB)
    checks = {
        "nu only on pairs of {*, t, t+1}": all(set(k) <= set(B_POINTS) for k in nu),
        "(A) form lives on its span": okA,
        "(B) form lives on its span": okB,
        "0 <= rho < 1": 0 <= rho < 1,
        "P symmetric": all(P[a][b] == P[b][a] for a in range(4) for b in range(4)),
        "lambda >= 0": all(v >= 0 for v in lam.values()),
        "nu >= 0": all(v >= 0 for v in nu.values()),
        "(A) linear part == 0": all(v == 0 for v in linA),
        "(A) quadratic part NSD (exact, on span)": psd_exact(QAr),
        "(B) linear part == 0": all(v == 0 for v in linB),
        "(B) quadratic part NSD (exact, on span)": psd_exact(QBr),
    }
    return all(checks.values()), checks


# ------------------------------------------------------------------ search (numpy / cvxpy)


def find_lyapunov(gamma, beta, mu, L, rho):
    import cvxpy as cp
    import numpy as np
    g, b, m, l, r = (float(v) for v in (gamma, beta, mu, L, rho))
    X, Gv, F = point_vectors(Fr(gamma), Fr(beta))
    toF = lambda M: np.array([[float(v) for v in row] for row in M])  # noqa: E731
    I = {(i, j): interp(i, j, X, Gv, F, Fr(mu), Fr(L)) for i, j in pairs()}
    l1, l2 = cp.Variable(), cp.Variable()
    P = cp.Variable((4, 4), symmetric=True)
    lam = {k: cp.Variable(nonneg=True) for k in I}
    nu = {k: cp.Variable(nonneg=True) for k in b_pairs()}
    s = cp.Variable()
    TA, TpA = span_basis([X[k] for k in POINTS] + [Gv[k] for k in POINTS])
    TB, TpB = span_basis([X[k] for k in B_POINTS] + [Gv[k] for k in B_POINTS])
    TpAf, TpBf = toF(TpA), toF(TpB)

    def Vq(which):
        vecs = ([X["tm1"], Gv["tm1"], X["t"], Gv["t"]] if which == "t" else [X["t"], Gv["t"], X["tp1"], Gv["tp1"]])
        Vm = np.array([[float(v) for v in vec] for vec in vecs])  # 4 x 5
        return Vm.T @ P @ Vm
    QA = Vq("tp1") - r * Vq("t") + sum(lam[k] * toF(I[k][1]) for k in I)
    QB = -Vq("tp1") + sum(nu[k] * toF(I[k][1]) for k in nu)
    linA = [(l2 if c == 1 else 0) + (l1 if c == 2 else 0) - r * ((l2 if c == 0 else 0) + (l1 if c == 1 else 0))
            + sum(lam[k] * float(I[k][0][c]) for k in I) for c in range(3)]
    linB = [(1 if c == 2 else 0) - ((l2 if c == 1 else 0) + (l1 if c == 2 else 0))
            + sum(nu[k] * float(I[k][0][c]) for k in nu) for c in range(3)]
    cons = [v == 0 for v in linA + linB]
    RA = TpAf.T @ (-(QA + QA.T) / 2) @ TpAf
    RB = TpBf.T @ (-(QB + QB.T) / 2) @ TpBf
    cons += [(RA + RA.T) / 2 - s * np.eye(len(TA)) >> 0, (RB + RB.T) / 2 - s * np.eye(len(TB)) >> 0, s <= 1e-2]
    cons += [cp.abs(l1) <= 1e3, cp.abs(l2) <= 1e3, cp.norm(P, "fro") <= 1e3]
    prob = cp.Problem(cp.Maximize(s), cons)
    try:
        prob.solve(solver=cp.CLARABEL)
    except Exception:
        return None
    if prob.status not in ("optimal", "optimal_inaccurate") or s.value is None or s.value <= 1e-9:
        return None
    return {"l1": l1.value, "l2": l2.value, "P": P.value, "lam": {k: v.value for k, v in lam.items()},
            "nu": {k: v.value for k, v in nu.items()}, "rho": rho}


def rationalize(num, gamma, beta, mu, L):
    """Round, zero tiny multipliers, then fix the 6 linear equalities exactly by solving for l1, l2 and the
    largest multipliers (exact Gaussian elimination); check everything exactly."""
    for den in (10**5, 10**7, 10**9):
        R = lambda v: Fr(float(v)).limit_denominator(den)  # noqa: E731
        cert = {"rho": str(Fr(num["rho"])), "l1": R(num["l1"]), "l2": R(num["l2"]),
                "P": [[R((num["P"][a][b] + num["P"][b][a]) / 2) for b in range(4)] for a in range(4)],
                "lam": {k: (R(v) if v > 1e-7 else Fr(0)) for k, v in num["lam"].items()},
                "nu": {k: (R(v) if v > 1e-7 else Fr(0)) for k, v in num["nu"].items()}}
        # free variables to repair the linear equalities: A uses l1, l2 + one lam; B uses one nu (l's shared).
        cert = _repair(cert, gamma, beta, mu, L)
        if cert is None:
            continue
        out = {"rho": cert["rho"], "l1": str(cert["l1"]), "l2": str(cert["l2"]),
               "P": [[str(v) for v in row] for row in cert["P"]],
               "lam": {",".join(k): str(v) for k, v in cert["lam"].items() if v},
               "nu": {",".join(k): str(v) for k, v in cert["nu"].items() if v}}
        ok, _ = verify_lyapunov(out, gamma, beta, mu, L)
        if ok:
            return out
    return None


def _solve(A, b):
    """exact least-norm-free solve of a square/over system by Gaussian elimination; returns None if inconsistent."""
    n, m = len(A), len(A[0])
    M = [row[:] + [bb] for row, bb in zip(A, b)]
    piv, r = [], 0
    for c in range(m):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [v / M[r][c] for v in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * bb for a, bb in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    if any(all(v == 0 for v in M[i][:m]) and M[i][m] != 0 for i in range(r, n)):
        return None
    x = [Fr(0)] * m
    for i, c in enumerate(piv):
        x[c] = M[i][m]
    return x


def _repair(cert, gamma, beta, mu, L):
    gamma, beta, mu, L = map(Fr, (gamma, beta, mu, L))
    X, G, F = point_vectors(gamma, beta)
    I = {k: interp(k[0], k[1], X, G, F, mu, L)[0] for k in pairs()}
    rho = Fr(cert["rho"])
    lam_keys = sorted((k for k in cert["lam"] if cert["lam"][k] > 0), key=lambda k: -cert["lam"][k])
    nu_keys = sorted((k for k in cert["nu"] if cert["nu"][k] > 0), key=lambda k: -cert["nu"][k])
    # unknowns: l1, l2, lam[k] for top 3 lam keys, nu[k] for top 3 nu keys (others fixed)
    fl, fn = lam_keys[:3], nu_keys[:3]
    cols = 2 + len(fl) + len(fn)
    A, b = [], []
    for c in range(3):  # (A) linear part
        row = [Fr(0)] * cols
        row[0] = (1 if c == 2 else 0) - rho * (1 if c == 1 else 0)
        row[1] = (1 if c == 1 else 0) - rho * (1 if c == 0 else 0)
        for idx, k in enumerate(fl):
            row[2 + idx] = I[k][c]
        rhs = -sum(cert["lam"][k] * I[k][c] for k in cert["lam"] if k not in fl)
        A.append(row), b.append(rhs)
    for c in range(3):  # (B) linear part
        row = [Fr(0)] * cols
        row[0] = -(1 if c == 2 else 0)
        row[1] = -(1 if c == 1 else 0)
        for idx, k in enumerate(fn):
            row[2 + len(fl) + idx] = I[k][c]
        rhs = -(1 if c == 2 else 0) - sum(cert["nu"][k] * I[k][c] for k in cert["nu"] if k not in fn)
        A.append(row), b.append(rhs)
    # least-change: start from rounded values, solve for correction exactly via normal equations on free vars
    x0 = [cert["l1"], cert["l2"]] + [cert["lam"][k] for k in fl] + [cert["nu"][k] for k in fn]
    res = [bb - sum(a * x for a, x in zip(row, x0)) for row, bb in zip(A, b)]
    AAt = [[sum(A[i][k] * A[j][k] for k in range(cols)) for j in range(6)] for i in range(6)]
    y = _solve(AAt, res)
    if y is None:
        return None
    dx = [sum(A[i][k] * y[i] for i in range(6)) for k in range(cols)]
    x = [a + d for a, d in zip(x0, dx)]
    if any(v < 0 for v in x[2:]):
        return None
    cert = dict(cert)
    cert["lam"], cert["nu"] = dict(cert["lam"]), dict(cert["nu"])
    cert["l1"], cert["l2"] = x[0], x[1]
    for idx, k in enumerate(fl):
        cert["lam"][k] = x[2 + idx]
    for idx, k in enumerate(fn):
        cert["nu"][k] = x[2 + len(fl) + idx]
    return cert


def certify(gamma, beta, mu, L, rho):
    num = find_lyapunov(gamma, beta, mu, L, rho)
    if num is None:
        return None
    return rationalize(num, gamma, beta, mu, L)


if __name__ == "__main__":
    import json
    import sys
    gamma, beta, mu, L, rho = (Fr(a) for a in sys.argv[1:6])
    c = certify(gamma, beta, mu, L, rho)
    print(json.dumps(c, indent=1) if c else None)
    if c:
        print(verify_lyapunov(c, gamma, beta, mu, L))
