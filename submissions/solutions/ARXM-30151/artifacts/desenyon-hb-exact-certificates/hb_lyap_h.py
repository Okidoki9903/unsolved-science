#!/usr/bin/env python3
"""Lyapunov certificates with HISTORY h for heavy-ball on F_{mu,L} (h = 1 is the arXiv:2502.19916 family).
V_t = sum_{i=0..h} l_i (f_{t-i} - f*) + q(x_{t-h..t}, g_{t-h..t}),  conditions
  (A) V_{t+1} <= rho V_t     (B) f_{t+1} - f* <= V_{t+1}     for all f in F_{mu,L}, any dimension.
S-procedure over interpolation inequalities among {*, t-h, ..., t+1}.
Gram basis (dim h+4): x_{t-h}, x_{t-h+1}, g_{t-h}, ..., g_{t+1}; later iterates follow from the HB recursion.
Exact rational check of a certificate: verify_h(); numerical search: search_h()."""
from __future__ import annotations

import itertools
from fractions import Fraction as Fr

import hb_lyapunov as H


def structure(gamma, beta, h):
    """Return dim, list of point labels, X[label], G[label], F-index map (over f_{t-h}..f_{t+1})."""
    dim = h + 4
    e = lambda i: [Fr(int(k == i)) for k in range(dim)]  # noqa: E731
    labels = list(range(-h, 2))                    # time offsets t-h .. t+1
    X = {-h: e(0), -h + 1: e(1)}
    G = {s: e(2 + (s + h)) for s in labels}
    for s in range(-h + 1, 1):                     # x_{s+1} = (1+beta) x_s - beta x_{s-1} - gamma g_s
        X[s + 1] = [(1 + beta) * a - beta * b - gamma * c for a, b, c in zip(X[s], X[s - 1], G[s])]
    X["*"] = [Fr(0)] * dim
    G["*"] = [Fr(0)] * dim
    nf = len(labels)
    F = {s: [Fr(int(k == s + h)) for k in range(nf)] for s in labels}
    F["*"] = [Fr(0)] * nf
    return dim, ["*"] + labels, X, G, F


def interp(i, j, X, G, F, mu, L, dim):
    c = 1 / (2 * (1 - mu / L))
    dx = [a - b for a, b in zip(X[i], X[j])]
    dg = [a - b for a, b in zip(G[i], G[j])]
    lin = [a - b for a, b in zip(F[i], F[j])]
    def outer(a, b):
        return [[(a[p] * b[q] + a[q] * b[p]) / 2 for q in range(dim)] for p in range(dim)]
    Q = [[Fr(0)] * dim for _ in range(dim)]
    for coef, a, b in ((Fr(-1), G[j], dx), (-c / L, dg, dg), (-c * mu, dx, dx), (c * 2 * mu / L, dg, dx)):
        O = outer(a, b)
        Q = [[Q[p][q] + coef * O[p][q] for q in range(dim)] for p in range(dim)]
    return lin, Q


def state_vectors(X, G, h, shift):
    """state at time t+shift: x_{t+shift-h..t+shift}, g_{t+shift-h..t+shift}"""
    return [X[s] for s in range(shift - h, shift + 1)] + [G[s] for s in range(shift - h, shift + 1)]


def search_h(gamma, beta, mu, L, h, rho, margin_cap=1e-2):
    import cvxpy as cp
    import numpy as np
    dim, pts, X, G, F = structure(Fr(gamma), Fr(beta), h)
    nf = h + 2
    toF = lambda M: np.array([[float(v) for v in row] for row in M])  # noqa: E731
    pairsA = [(i, j) for i, j in itertools.permutations(pts, 2)]
    ptsB = ["*"] + list(range(-h + 1, 2))
    pairsB = [(i, j) for i, j in itertools.permutations(ptsB, 2)]
    I = {k: interp(k[0], k[1], X, G, F, Fr(mu), Fr(L), dim) for k in pairsA}
    ns = 2 * (h + 1)
    P = cp.Variable((ns, ns), symmetric=True)
    l = cp.Variable(h + 1)                          # coefficient of f_{t-i} in V_t, i = 0..h
    lam = {k: cp.Variable(nonneg=True) for k in pairsA}
    nu = {k: cp.Variable(nonneg=True) for k in pairsB}
    s = cp.Variable()

    def Vparts(shift):
        St = toF(state_vectors(X, G, h, shift))      # ns x dim
        Q = St.T @ P @ St
        lin = [0] * nf
        for i in range(h + 1):                       # f_{t+shift-i} has index (shift - i) + h
            lin[shift - i + h] = lin[shift - i + h] + l[i]
        return lin, Q
    lt, Qt = Vparts(0)
    l1, Q1 = Vparts(1)
    QA = Q1 - rho * Qt + sum(lam[k] * toF(I[k][1]) for k in pairsA)
    QB = -Q1 + sum(nu[k] * toF(I[k][1]) for k in pairsB)
    linA = [l1[c] - rho * lt[c] + sum(lam[k] * float(I[k][0][c]) for k in pairsA) for c in range(nf)]
    linB = [(1 if c == nf - 1 else 0) - l1[c] + sum(nu[k] * float(I[k][0][c]) for k in pairsB) for c in range(nf)]
    TA, TpA = H.span_basis([X[p] for p in pts] + [G[p] for p in pts]) if dim == 5 else _span(X, G, pts, dim)
    TB, TpB = _span(X, G, ptsB, dim)
    RA = toF(TpA).T @ (-(QA + QA.T) / 2) @ toF(TpA)
    RB = toF(TpB).T @ (-(QB + QB.T) / 2) @ toF(TpB)
    cons = [v == 0 for v in linA + linB]
    cons += [(RA + RA.T) / 2 - s * np.eye(len(TA)) >> 0, (RB + RB.T) / 2 - s * np.eye(len(TB)) >> 0, s <= margin_cap,
             cp.norm(P, "fro") + cp.norm(l, 1) <= 1e3]
    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL)
    return prob.status, (None if s.value is None else float(s.value))


def _span(X, G, pts, dim):
    vecs = [X[p] for p in pts] + [G[p] for p in pts]
    rows = []
    for v in vecs:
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
    inv = H._inverse(TTt)
    Tp = [[sum(rows[k][i] * inv[k][j] for k in range(r)) for j in range(r)] for i in range(dim)]
    return rows, Tp


if __name__ == "__main__":
    import sys
    import warnings
    warnings.filterwarnings("ignore")
    g, b, mu, rho = (Fr(a) for a in sys.argv[1:5])
    for h in [int(x) for x in sys.argv[5].split(",")]:
        st, m = search_h(g, b, mu, Fr(1), h, rho)
        print(f"h={h}: status={st}, best margin={m}")


# ------------------------------------------------------------------ exact certificate (any h)


def residuals_h(cert, gamma, beta, mu, L, h):
    gamma, beta, mu, L = map(Fr, (gamma, beta, mu, L))
    dim, pts, X, G, F = structure(gamma, beta, h)
    nf = h + 2
    rho = Fr(cert["rho"])
    l = [Fr(v) for v in cert["l"]]
    P = [[Fr(v) for v in row] for row in cert["P"]]
    lam = {_key(k): Fr(v) for k, v in cert["lam"].items()}
    nu = {_key(k): Fr(v) for k, v in cert["nu"].items()}

    def Vparts(shift):
        St = state_vectors(X, G, h, shift)
        Q = [[sum(St[a][p] * P[a][b] * St[b][q] for a in range(len(St)) for b in range(len(St)) if P[a][b])
              for q in range(dim)] for p in range(dim)]
        lin = [Fr(0)] * nf
        for i in range(h + 1):
            lin[shift - i + h] += l[i]
        return lin, Q
    lt, Qt = Vparts(0)
    l1, Q1 = Vparts(1)
    linA = [a - rho * b for a, b in zip(l1, lt)]
    QA = [[Q1[p][q] - rho * Qt[p][q] for q in range(dim)] for p in range(dim)]
    for k, w in lam.items():
        li, Qi = interp(k[0], k[1], X, G, F, mu, L, dim)
        linA = [a + w * b for a, b in zip(linA, li)]
        QA = [[QA[p][q] + w * Qi[p][q] for q in range(dim)] for p in range(dim)]
    linB = [Fr(0) - a for a in l1]
    linB[nf - 1] += 1
    QB = [[-Q1[p][q] for q in range(dim)] for p in range(dim)]
    for k, w in nu.items():
        li, Qi = interp(k[0], k[1], X, G, F, mu, L, dim)
        linB = [a + w * b for a, b in zip(linB, li)]
        QB = [[QB[p][q] + w * Qi[p][q] for q in range(dim)] for p in range(dim)]
    return dim, pts, X, G, rho, lam, nu, P, linA, QA, linB, QB


def _key(k):
    return tuple(x if x == "*" else int(x) for x in k.split(","))


def verify_h(cert, gamma, beta, mu, L, h):
    dim, pts, X, G, rho, lam, nu, P, linA, QA, linB, QB = residuals_h(cert, gamma, beta, mu, L, h)
    ptsB = ["*"] + list(range(-h + 1, 2))
    TA, TpA = _span(X, G, pts, dim)
    TB, TpB = _span(X, G, ptsB, dim)
    neg = lambda M: [[-v for v in r] for r in M]  # noqa: E731
    QAr, okA = _reduce(neg(QA), TA, TpA, dim)
    QBr, okB = _reduce(neg(QB), TB, TpB, dim)
    ns = 2 * (h + 1)
    checks = {
        "0 <= rho < 1": 0 <= rho < 1,
        "P symmetric": all(P[a][b] == P[b][a] for a in range(ns) for b in range(ns)),
        "lambda >= 0": all(v >= 0 for v in lam.values()),
        "nu >= 0 and only on {*, t-h+1..t+1}": all(v >= 0 for v in nu.values()) and all(set(k) <= set(ptsB) for k in nu),
        "(A) linear part == 0": all(v == 0 for v in linA),
        "(B) linear part == 0": all(v == 0 for v in linB),
        "(A) form lives on its span": okA, "(B) form lives on its span": okB,
        "(A) NSD (exact LDL^T on span)": H.psd_exact(QAr),
        "(B) NSD (exact LDL^T on span)": H.psd_exact(QBr),
    }
    return all(checks.values()), checks


def _reduce(Q, T, Tp, dim):
    r = len(T)
    Qr = [[sum(Tp[a][i] * Q[a][b] * Tp[b][j] for a in range(dim) for b in range(dim)) for j in range(r)] for i in range(r)]
    back = [[sum(T[i][a] * Qr[i][j] * T[j][b] for i in range(r) for j in range(r)) for b in range(dim)] for a in range(dim)]
    return Qr, back == Q


def certify_h(gamma, beta, mu, L, h, rho):
    """numerical SDP -> rational rounding -> exact repair of the linear equalities -> exact verification"""
    import cvxpy as cp
    import numpy as np
    dim, pts, X, G, F = structure(Fr(gamma), Fr(beta), h)
    nf = h + 2
    toF = lambda M: np.array([[float(v) for v in row] for row in M])  # noqa: E731
    pairsA = list(itertools.permutations(pts, 2))
    ptsB = ["*"] + list(range(-h + 1, 2))
    pairsB = list(itertools.permutations(ptsB, 2))
    I = {k: interp(k[0], k[1], X, G, F, Fr(mu), Fr(L), dim) for k in pairsA}
    ns = 2 * (h + 1)
    P = cp.Variable((ns, ns), symmetric=True); l = cp.Variable(h + 1)
    lam = {k: cp.Variable(nonneg=True) for k in pairsA}; nu = {k: cp.Variable(nonneg=True) for k in pairsB}
    s = cp.Variable()
    def Vp(shift):
        St = toF(state_vectors(X, G, h, shift)); lin = [0] * nf
        for i in range(h + 1):
            lin[shift - i + h] = lin[shift - i + h] + l[i]
        return lin, St.T @ P @ St
    lt, Qt = Vp(0); l1, Q1 = Vp(1)
    QA = Q1 - float(rho) * Qt + sum(lam[k] * toF(I[k][1]) for k in pairsA)
    QB = -Q1 + sum(nu[k] * toF(I[k][1]) for k in pairsB)
    linA = [l1[c] - float(rho) * lt[c] + sum(lam[k] * float(I[k][0][c]) for k in pairsA) for c in range(nf)]
    linB = [(1 if c == nf - 1 else 0) - l1[c] + sum(nu[k] * float(I[k][0][c]) for k in pairsB) for c in range(nf)]
    TA, TpA = _span(X, G, pts, dim); TB, TpB = _span(X, G, ptsB, dim)
    RA = toF(TpA).T @ (-(QA + QA.T) / 2) @ toF(TpA); RB = toF(TpB).T @ (-(QB + QB.T) / 2) @ toF(TpB)
    cons = [v == 0 for v in linA + linB] + [(RA + RA.T) / 2 - s * np.eye(len(TA)) >> 0,
                                           (RB + RB.T) / 2 - s * np.eye(len(TB)) >> 0, s <= 1e-2,
                                           cp.norm(P, "fro") + cp.norm(l, 1) <= 1e3]
    cp.Problem(cp.Maximize(s), cons).solve(solver=cp.CLARABEL)
    if s.value is None or s.value <= 1e-9:
        return None
    for den in (10**6, 10**8, 10**10):
        R = lambda v: Fr(float(v)).limit_denominator(den)  # noqa: E731
        lv = [R(v) for v in l.value]
        Pv = [[R((P.value[a][b] + P.value[b][a]) / 2) for b in range(ns)] for a in range(ns)]
        lamv = {k: R(v.value) for k, v in lam.items() if v.value > 1e-8}
        nuv = {k: R(v.value) for k, v in nu.items() if v.value > 1e-8}
        # exact minimal-norm repair of the 2*nf linear equalities over variables (l, lam, nu)
        keysL = list(lamv); keysN = list(nuv)
        nvar = (h + 1) + len(keysL) + len(keysN)
        A, b = [], []
        for c in range(nf):
            row = [Fr(0)] * nvar
            for i in range(h + 1):
                row[i] += (1 if (1 - i + h) == c else 0) - rho * (1 if (0 - i + h) == c else 0)
            for idx, k in enumerate(keysL):
                row[h + 1 + idx] = I[k][0][c]
            A.append(row); b.append(Fr(0))
        for c in range(nf):
            row = [Fr(0)] * nvar
            for i in range(h + 1):
                row[i] -= (1 if (1 - i + h) == c else 0)
            for idx, k in enumerate(keysN):
                row[h + 1 + len(keysL) + idx] = I[k][0][c]
            A.append(row); b.append(-(1 if c == nf - 1 else 0))
        x0 = lv + [lamv[k] for k in keysL] + [nuv[k] for k in keysN]
        res = [bb - sum(a * x for a, x in zip(row, x0)) for row, bb in zip(A, b)]
        m = len(A)
        AAt = [[sum(A[i][k] * A[j][k] for k in range(nvar)) for j in range(m)] for i in range(m)]
        y = H._solve(AAt, res)
        if y is None:
            continue
        x = [x0[k] + sum(A[i][k] * y[i] for i in range(m)) for k in range(nvar)]
        if any(v < 0 for v in x[h + 1:]):
            continue
        cert = {"h": h, "rho": str(rho), "l": [str(v) for v in x[:h + 1]], "P": [[str(v) for v in r] for r in Pv],
                "lam": {",".join(map(str, k)): str(x[h + 1 + i]) for i, k in enumerate(keysL) if x[h + 1 + i]},
                "nu": {",".join(map(str, k)): str(x[h + 1 + len(keysL) + i]) for i, k in enumerate(keysN) if x[h + 1 + len(keysL) + i]}}
        ok, _ = verify_h(cert, gamma, beta, mu, L, h)
        if ok:
            return cert
    return None
