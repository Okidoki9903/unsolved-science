#!/usr/bin/env python3
"""
Exact NON-EXISTENCE certificates for heavy-ball Lyapunov functions of the arXiv:2502.19916 form (rho = 1).

Primal (hb_lyapunov.py): find z = (l1, l2, P (10 sym entries), lam (12) >= 0, nu (6) >= 0) with
    E z = e                 (the 6 linear "function value" equations of conditions (A) and (B))
    R_A(z) >= 0, R_B(z) >= 0 (PSD; the negated residual forms of (A), (B) reduced to their spans, linear in z)
Farkas-type alternative (weak duality, so a certificate is a PROOF of infeasibility):
    Y_A >= 0, Y_B >= 0 (PSD), w in R^6 such that, writing c_k = <R_A[e_k], Y_A> + <R_B[e_k], Y_B> + w . E[:, k],
    c_k = 0 for the free coordinates (l1, l2, P), c_k <= 0 for lam, nu, and w . e = 1.
Proof: for feasible z, sum_k c_k z_k = <R_A(z),Y_A> + <R_B(z),Y_B> + w.Ez >= 0 + w.e = 1, but the left side is
sum over lam,nu of c_k z_k <= 0. Contradiction.

Why rho = 1 suffices: a rho < 1 certificate yields a rho = 1 certificate, since (1-rho) V_t is itself a
nonnegative combination of interpolation inequalities and PSD forms (condition (B) one step earlier together with
I_{t,*} >= 0). So a rho = 1 non-existence certificate excludes every rho <= 1.

verify_farkas() is exact (Fractions, exact LDL^T). find_farkas() searches by SDP (cvxpy) and rationalizes.
"""
from __future__ import annotations

from fractions import Fraction as Fr

import hb_lyapunov as H


def coords():
    c = [("l1",), ("l2",)] + [("P", a, b) for a in range(4) for b in range(a, 4)]
    c += [("lam",) + k for k in H.pairs()] + [("nu",) + k for k in H.b_pairs()]
    return c


def unit_cert(k, rho):
    """certificate dict with a single coordinate set to 1 (others 0)."""
    cert = {"rho": str(rho), "l1": "0", "l2": "0", "P": [["0"] * 4 for _ in range(4)], "lam": {}, "nu": {}}
    if k[0] in ("l1", "l2"):
        cert[k[0]] = "1"
    elif k[0] == "P":
        a, b = k[1], k[2]
        cert["P"][a][b] = "1"
        cert["P"][b][a] = "1"   # symmetric matrix unit (off-diagonal coordinate counts both entries)
    elif k[0] == "lam":
        cert["lam"][",".join(k[1:])] = "1"
    else:
        cert["nu"][",".join(k[1:])] = "1"
    return cert


def linear_data(gamma, beta, mu, L, rho=Fr(1)):
    """For each coordinate k: (linA_k, linB_k, RA_k, RB_k) exactly; plus the constant parts (from z = 0)."""
    gamma, beta, mu, L = map(Fr, (gamma, beta, mu, L))
    X, G, _ = H.point_vectors(gamma, beta)
    TA, TpA = H.span_basis([X[p] for p in H.POINTS] + [G[p] for p in H.POINTS])
    TB, TpB = H.span_basis([X[p] for p in H.B_POINTS] + [G[p] for p in H.B_POINTS])

    def parts(cert):
        _, _, _, _, linA, QA, linB, QB = H.residuals(cert, gamma, beta, mu, L)
        RA, _ = H.reduce_form(H.mscale(QA, -1), TA, TpA)
        RB, _ = H.reduce_form(H.mscale(QB, -1), TB, TpB)
        return linA + linB, RA, RB
    lin0, RA0, RB0 = parts(unit_cert(("l1",), rho) | {"l1": "0"})
    data = []
    for k in coords():
        lin, RA, RB = parts(unit_cert(k, rho))
        data.append((k, [a - b for a, b in zip(lin, lin0)],
                     [[a - b for a, b in zip(r, s)] for r, s in zip(RA, RA0)],
                     [[a - b for a, b in zip(r, s)] for r, s in zip(RB, RB0)]))
    # constant: lin0 (only linB has the f_{t+1} coefficient 1); RA0, RB0 should be 0
    return data, lin0, RA0, RB0, len(TA), len(TB)


def ip(A, B):
    return sum(A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A)))


def verify_farkas(fc, gamma, beta, mu, L):
    data, lin0, RA0, RB0, rA, rB = linear_data(gamma, beta, mu, L)
    YA = [[Fr(v) for v in row] for row in fc["YA"]]
    YB = [[Fr(v) for v in row] for row in fc["YB"]]
    w = [Fr(v) for v in fc["w"]]
    e = [-v for v in lin0]       # E z + lin0 = 0  <=>  E z = -lin0 = e
    checks = {
        "constant residual forms are zero": all(v == 0 for r in RA0 + RB0 for v in r),
        "Y_A symmetric": all(YA[i][j] == YA[j][i] for i in range(rA) for j in range(rA)),
        "Y_B symmetric": all(YB[i][j] == YB[j][i] for i in range(rB) for j in range(rB)),
        "Y_A PSD (exact)": H.psd_exact(YA),
        "Y_B PSD (exact)": H.psd_exact(YB),
        "w . e == 1": sum(a * b for a, b in zip(w, e)) == 1,
    }
    free_ok, sign_ok = True, True
    for k, lin, RA, RB in data:
        c = ip(RA, YA) + ip(RB, YB) + sum(a * b for a, b in zip(w, lin))
        if k[0] in ("l1", "l2", "P"):
            free_ok &= (c == 0)
        else:
            sign_ok &= (c <= 0)
    checks["c_k == 0 for free coordinates (l, P)"] = free_ok
    checks["c_k <= 0 for multipliers (lam, nu)"] = sign_ok
    return all(checks.values()), checks


def find_farkas(gamma, beta, mu, L):
    import cvxpy as cp
    import numpy as np
    data, lin0, RA0, RB0, rA, rB = linear_data(gamma, beta, mu, L)
    f = lambda M: np.array([[float(v) for v in row] for row in M])  # noqa: E731
    YA = cp.Variable((rA, rA), symmetric=True)
    YB = cp.Variable((rB, rB), symmetric=True)
    w = cp.Variable(6)
    t = cp.Variable()
    e = np.array([-float(v) for v in lin0])
    cons = [YA - t * np.eye(rA) >> 0, YB - t * np.eye(rB) >> 0, w @ e == 1, t <= 1,
            cp.trace(YA) + cp.trace(YB) <= 1e4]
    for k, lin, RA, RB in data:
        c = cp.trace(f(RA) @ YA) + cp.trace(f(RB) @ YB) + w @ np.array([float(v) for v in lin])
        cons.append(c == 0 if k[0] in ("l1", "l2", "P") else c <= -t)
    prob = cp.Problem(cp.Maximize(t), cons)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ("optimal", "optimal_inaccurate") or t.value is None or t.value <= 1e-9:
        return None, (prob.status, t.value)
    num = (YA.value, YB.value, w.value)
    # rationalize + exact projection onto the affine equalities (free c_k = 0, w.e = 1)
    for den in (10**4, 10**6, 10**8, 10**10):
        fc = _project(num, data, lin0, rA, rB, den)
        if fc is not None:
            ok, _ = verify_farkas(fc, gamma, beta, mu, L)
            if ok:
                return fc, ("ok", t.value)
    return None, ("rounding failed", t.value)


def _project(num, data, lin0, rA, rB, den):
    YAv, YBv, wv = num
    R = lambda v: Fr(float(v)).limit_denominator(den)  # noqa: E731
    idxA = [(i, j) for i in range(rA) for j in range(i, rA)]
    idxB = [(i, j) for i in range(rB) for j in range(i, rB)]
    u = [R((YAv[i][j] + YAv[j][i]) / 2) for i, j in idxA] + [R((YBv[i][j] + YBv[j][i]) / 2) for i, j in idxB] + [R(x) for x in wv]
    n = len(u)

    def row_for(RA, RB, lin):
        r = []
        for i, j in idxA:
            r.append(RA[i][j] * (1 if i == j else 2))
        for i, j in idxB:
            r.append(RB[i][j] * (1 if i == j else 2))
        return r + list(lin)
    A, b = [], []
    for k, lin, RA, RB in data:
        if k[0] in ("l1", "l2", "P"):
            A.append(row_for(RA, RB, lin)), b.append(Fr(0))
    A.append([Fr(0)] * (len(idxA) + len(idxB)) + [-v for v in lin0]), b.append(Fr(1))
    # drop dependent rows
    rows, rhs, basis = [], [], []
    for r, bb in zip(A, b):
        v, vb = r[:], bb
        for (bv, bbv, piv) in basis:
            if v[piv]:
                fct = v[piv] / bv[piv]
                v = [x - fct * y for x, y in zip(v, bv)]
                vb -= fct * bbv
        if any(v):
            piv = next(i for i, x in enumerate(v) if x)
            basis.append((v, vb, piv))
            rows.append(r), rhs.append(bb)
        elif vb != 0:
            return None
    m = len(rows)
    res = [bb - sum(a * x for a, x in zip(r, u)) for r, bb in zip(rows, rhs)]
    AAt = [[sum(rows[i][k] * rows[j][k] for k in range(n)) for j in range(m)] for i in range(m)]
    y = H._solve(AAt, res)
    if y is None:
        return None
    u = [u[k] + sum(rows[i][k] * y[i] for i in range(m)) for k in range(n)]
    YA = [[Fr(0)] * rA for _ in range(rA)]
    YB = [[Fr(0)] * rB for _ in range(rB)]
    p = 0
    for i, j in idxA:
        YA[i][j] = YA[j][i] = u[p]; p += 1
    for i, j in idxB:
        YB[i][j] = YB[j][i] = u[p]; p += 1
    w = u[p:]
    return {"YA": [[str(v) for v in r] for r in YA], "YB": [[str(v) for v in r] for r in YB], "w": [str(v) for v in w]}


if __name__ == "__main__":
    import json
    import sys
    import warnings
    warnings.filterwarnings("ignore")
    g, b, mu = Fr(sys.argv[1]), Fr(sys.argv[2]), Fr(sys.argv[3])
    fc, info = find_farkas(g, b, mu, Fr(1))
    print("search:", info)
    if fc:
        print(verify_farkas(fc, g, b, mu, Fr(1)))
        json.dump({"gamma": str(g), "beta": str(b), "mu": str(mu), "L": "1", "farkas": fc},
                  open(sys.argv[4] if len(sys.argv) > 4 else "farkas.json", "w"), indent=1)
