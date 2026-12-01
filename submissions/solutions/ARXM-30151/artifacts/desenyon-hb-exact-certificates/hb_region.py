#!/usr/bin/env python3
"""
REGION certificates for heavy-ball: ONE history-h Lyapunov certificate valid for EVERY (gamma, beta) in a box.

Setting as in hb_lyap_h.py (F_{mu,L}, L = 1). With the certificate (rho, l, P, lam, nu) fixed:
  * the linear (function-value) parts of conditions (A) and (B) do not depend on (gamma, beta), so they are checked
    once, exactly;
  * the quadratic residual forms are polynomial matrices in (u, v) = (gamma - gc, beta - bc), computed exactly.
Write R(u, v) = R0 + sum_{(i,j) != 0} C_ij u^i v^j (in a parameter-free coordinate frame: the full Gram basis for (A),
and the basis without g_{t-h} for (B), valid when beta != 0 on the box). If
      -R0 - eps*I  is PSD (exact LDL^T)   and   sum_{(i,j) != 0} ||C_ij||_F * wg^i * wb^j <= eps   (exact rationals),
then -R(u, v) is PSD for all |u| <= wg, |v| <= wb (since ||.||_2 <= ||.||_F). Hence the SAME V certifies linear
convergence of heavy-ball at every point of the box.
"""
from __future__ import annotations

import itertools
import math
from fractions import Fraction as Fr

import hb_lyap_h as Hh
import hb_lyapunov as H

# ---------------- bivariate polynomials in (u, v): dict {(i, j): Fraction}


def padd(a, b, s=1):
    r = dict(a)
    for k, c in b.items():
        r[k] = r.get(k, 0) + s * c
    return {k: c for k, c in r.items() if c}


def pmul(a, b):
    r = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            r[(i + k, j + l)] = r.get((i + k, j + l), 0) + c * d
    return {k: c for k, c in r.items() if c}


def pconst(c):
    return {(0, 0): Fr(c)} if c else {}


def pscale(a, s):
    return {k: c * s for k, c in a.items() if c * s}


def structure_poly(gc, bc, h):
    """Like hb_lyap_h.structure but entries are polynomials in (u, v), gamma = gc + u, beta = bc + v."""
    dim = h + 4
    e = lambda i: [pconst(int(k == i)) for k in range(dim)]  # noqa: E731
    gam = {(0, 0): Fr(gc), (1, 0): Fr(1)}
    bet = {(0, 0): Fr(bc), (0, 1): Fr(1)}
    one_b = padd(pconst(1), bet)
    labels = list(range(-h, 2))
    X = {-h: e(0), -h + 1: e(1)}
    G = {s: e(2 + (s + h)) for s in labels}
    for s in range(-h + 1, 1):
        X[s + 1] = [padd(padd(pmul(one_b, a), pmul(bet, b), -1), pmul(gam, c), -1) for a, b, c in zip(X[s], X[s - 1], G[s])]
    X["*"] = [{} for _ in range(dim)]
    G["*"] = [{} for _ in range(dim)]
    nf = h + 2
    F = {s: [Fr(int(k == s + h)) for k in range(nf)] for s in labels}
    F["*"] = [Fr(0)] * nf
    return dim, ["*"] + labels, X, G, F


def outer_p(a, b, dim):
    return [[padd(pmul(a[p], b[q]), pmul(a[q], b[p])) and pscale(padd(pmul(a[p], b[q]), pmul(a[q], b[p])), Fr(1, 2))
             for q in range(dim)] for p in range(dim)]


def interp_p(i, j, X, G, F, mu, L, dim):
    c = 1 / (2 * (1 - mu / L))
    dx = [padd(a, b, -1) for a, b in zip(X[i], X[j])]
    dg = [padd(a, b, -1) for a, b in zip(G[i], G[j])]
    lin = [a - b for a, b in zip(F[i], F[j])]
    Q = [[{} for _ in range(dim)] for _ in range(dim)]
    for coef, a, b in ((Fr(-1), G[j], dx), (-c / L, dg, dg), (-c * mu, dx, dx), (c * 2 * mu / L, dg, dx)):
        O = outer_p(a, b, dim)
        Q = [[padd(Q[p][q], pscale(O[p][q], coef)) for q in range(dim)] for p in range(dim)]
    return lin, Q


def residuals_poly(cert, gc, bc, mu, L, h):
    dim, pts, X, G, F = structure_poly(gc, bc, h)
    nf = h + 2
    rho = Fr(cert["rho"])
    l = [Fr(v) for v in cert["l"]]
    P = [[Fr(v) for v in row] for row in cert["P"]]
    lam = {Hh._key(k): Fr(v) for k, v in cert["lam"].items()}
    nu = {Hh._key(k): Fr(v) for k, v in cert["nu"].items()}

    def Vparts(shift):
        St = [X[s] for s in range(shift - h, shift + 1)] + [G[s] for s in range(shift - h, shift + 1)]
        Q = [[{} for _ in range(dim)] for _ in range(dim)]
        for a in range(len(St)):
            for b in range(len(St)):
                if P[a][b]:
                    for p in range(dim):
                        for q in range(dim):
                            if St[a][p] and St[b][q]:
                                Q[p][q] = padd(Q[p][q], pscale(pmul(St[a][p], St[b][q]), P[a][b]))
        lin = [Fr(0)] * nf
        for i in range(h + 1):
            lin[shift - i + h] += l[i]
        return lin, Q
    lt, Qt = Vparts(0)
    l1, Q1 = Vparts(1)
    linA = [a - rho * b for a, b in zip(l1, lt)]
    QA = [[padd(Q1[p][q], pscale(Qt[p][q], rho), -1) for q in range(dim)] for p in range(dim)]
    for k, w in lam.items():
        li, Qi = interp_p(k[0], k[1], X, G, F, Fr(mu), Fr(L), dim)
        linA = [a + w * b for a, b in zip(linA, li)]
        QA = [[padd(QA[p][q], pscale(Qi[p][q], w)) for q in range(dim)] for p in range(dim)]
    linB = [Fr(0) - a for a in l1]
    linB[nf - 1] += 1
    QB = [[pscale(Q1[p][q], -1) for q in range(dim)] for p in range(dim)]
    for k, w in nu.items():
        li, Qi = interp_p(k[0], k[1], X, G, F, Fr(mu), Fr(L), dim)
        linB = [a + w * b for a, b in zip(linB, li)]
        QB = [[padd(QB[p][q], pscale(Qi[p][q], w)) for q in range(dim)] for p in range(dim)]
    return dim, rho, lam, nu, linA, QA, linB, QB


def frob_upper(entries):
    """rational upper bound on sqrt(sum c^2)"""
    s = sum(c * c for c in entries)
    if s == 0:
        return Fr(0)
    D = 10**12
    num = s.numerator * D * D
    r = math.isqrt(num // s.denominator) + 1
    return Fr(r, D)


def verify_box(cert, gc, bc, wg, wb, mu, L, h, eps):
    gc, bc, wg, wb, mu, L, eps = map(Fr, (gc, bc, wg, wb, mu, L, eps))
    if not (bc - wb > 0 or bc + wb < 0):
        return False, {"beta != 0 on box": False}
    dim, rho, lam, nu, linA, QA, linB, QB = residuals_poly(cert, gc, bc, mu, L, h)
    gidx = 2                                    # coordinate of g_{t-h}
    keepB = [k for k in range(dim) if k != gidx]
    checks = {"0 <= rho < 1": 0 <= rho < 1, "lambda, nu >= 0": all(v >= 0 for v in list(lam.values()) + list(nu.values())),
              "nu only on {*, t-h+1..t+1}": all(set(k) <= set(["*"] + list(range(-h + 1, 2))) for k in nu),
              "(A) linear part == 0": all(v == 0 for v in linA), "(B) linear part == 0": all(v == 0 for v in linB),
              "(B) has no g_{t-h} entries": all(not QB[gidx][q] and not QB[q][gidx] for q in range(dim))}
    for name, Q, idx in (("A", QA, list(range(dim))), ("B", QB, keepB)):
        R0 = [[-Q[p][q].get((0, 0), Fr(0)) for q in idx] for p in idx]
        Rm = [[R0[a][b] - (eps if a == b else 0) for b in range(len(idx))] for a in range(len(idx))]
        checks[f"({name}) -R(center) - eps I PSD (exact)"] = H.psd_exact(Rm)
        mons = set()
        for p in idx:
            for q in idx:
                mons |= set(Q[p][q])
        mons.discard((0, 0))
        bound = Fr(0)
        for (i, j) in mons:
            bound += frob_upper([Q[p][q].get((i, j), Fr(0)) for p in idx for q in idx]) * wg ** i * wb ** j
        checks[f"({name}) variation bound <= eps"] = bound <= eps
        checks[f"({name}) variation bound"] = float(bound)
    ok = all(v for k, v in checks.items() if not k.endswith("variation bound"))
    return ok, checks


def certify_box(gc, bc, wg, wb, mu, L, h, rho):
    """center certificate (with margin) from hb_lyap_h.certify_h, then box check with eps halving."""
    cert = Hh.certify_h(Fr(gc), Fr(bc), Fr(mu), Fr(L), h, Fr(rho))
    if cert is None:
        return None, "no center certificate"
    for k in range(1, 30):
        eps = Fr(1, 2 ** k)
        ok, ch = verify_box(cert, gc, bc, wg, wb, mu, L, h, eps)
        if ok:
            return {"cert": cert, "eps": str(eps)}, ch
        if not ch.get("(A) -R(center) - eps I PSD (exact)", True) or not ch.get("(B) -R(center) - eps I PSD (exact)", True):
            continue
        return None, ch
    return None, "no eps"


if __name__ == "__main__":
    import json
    import sys
    import warnings
    warnings.filterwarnings("ignore")
    gc, bc, wg, wb, mu = (Fr(a) for a in sys.argv[1:6])
    h = int(sys.argv[6]); rho = Fr(sys.argv[7]) if len(sys.argv) > 7 else Fr(999, 1000)
    res, info = certify_box(gc, bc, wg, wb, mu, Fr(1), h, rho)
    print("BOX CERTIFIED" if res else "not certified", json.dumps(info if isinstance(info, dict) else {"info": info}, default=str)[:600])


def center_cert_scaled(gc, bc, mu, L, h, rho, normcap):
    """hb_lyap_h-style SDP with margin uncapped and certificate size bounded by normcap (P, l, lam, nu)."""
    import cvxpy as cp
    import numpy as np
    dim, pts, X, G, F = Hh.structure(Fr(gc), Fr(bc), h)
    nf = h + 2
    toF = lambda M: np.array([[float(v) for v in row] for row in M])  # noqa: E731
    pairsA = list(itertools.permutations(pts, 2))
    ptsB = ["*"] + list(range(-h + 1, 2))
    pairsB = list(itertools.permutations(ptsB, 2))
    I = {k: Hh.interp(k[0], k[1], X, G, F, Fr(mu), Fr(L), dim) for k in pairsA}
    ns = 2 * (h + 1)
    P = cp.Variable((ns, ns), symmetric=True); l = cp.Variable(h + 1)
    lam = {k: cp.Variable(nonneg=True) for k in pairsA}; nu = {k: cp.Variable(nonneg=True) for k in pairsB}
    s = cp.Variable()
    def Vp(shift):
        St = toF(Hh.state_vectors(X, G, h, shift)); lin = [0] * nf
        for i in range(h + 1):
            lin[shift - i + h] = lin[shift - i + h] + l[i]
        return lin, St.T @ P @ St
    lt, Qt = Vp(0); l1, Q1 = Vp(1)
    QA = Q1 - float(rho) * Qt + sum(lam[k] * toF(I[k][1]) for k in pairsA)
    QB = -Q1 + sum(nu[k] * toF(I[k][1]) for k in pairsB)
    linA = [l1[c] - float(rho) * lt[c] + sum(lam[k] * float(I[k][0][c]) for k in pairsA) for c in range(nf)]
    linB = [(1 if c == nf - 1 else 0) - l1[c] + sum(nu[k] * float(I[k][0][c]) for k in pairsB) for c in range(nf)]
    keepB = [k for k in range(dim) if k != 2]
    RA = -(QA + QA.T) / 2
    RB = (-(QB + QB.T) / 2)[np.ix_(keepB, keepB)]
    cons = [v == 0 for v in linA + linB] + [RA - s * np.eye(dim) >> 0, RB - s * np.eye(len(keepB)) >> 0,
            cp.norm(P, "fro") + cp.norm(l, 1) + sum(lam.values()) + sum(nu.values()) <= normcap]
    cp.Problem(cp.Maximize(s), cons).solve(solver=cp.CLARABEL)
    if s.value is None or s.value <= 1e-9:
        return None
    # rationalize + exact repair (reuse hb_lyap_h machinery by temporarily delegating)
    return {"P": P.value, "l": l.value, "lam": {k: v.value for k, v in lam.items()}, "nu": {k: v.value for k, v in nu.items()}, "s": float(s.value)}


def exactify(num, gc, bc, mu, L, h, rho):
    """round + exact minimal-norm repair of linear equalities (same as hb_lyap_h.certify_h tail)."""
    dim, pts, X, G, F = Hh.structure(Fr(gc), Fr(bc), h)
    nf = h + 2
    pairsA = list(itertools.permutations(pts, 2))
    I = {k: Hh.interp(k[0], k[1], X, G, F, Fr(mu), Fr(L), dim) for k in pairsA}
    ns = 2 * (h + 1)
    for den in (10**8, 10**10, 10**12):
        R = lambda v: Fr(float(v)).limit_denominator(den)  # noqa: E731
        lv = [R(v) for v in num["l"]]
        Pv = [[R((num["P"][a][b] + num["P"][b][a]) / 2) for b in range(ns)] for a in range(ns)]
        lamv = {k: R(v) for k, v in num["lam"].items() if v > 1e-10}
        nuv = {k: R(v) for k, v in num["nu"].items() if v > 1e-10}
        keysL, keysN = list(lamv), list(nuv)
        nvar = (h + 1) + len(keysL) + len(keysN)
        A, b = [], []
        for c in range(nf):
            row = [Fr(0)] * nvar
            for i in range(h + 1):
                row[i] += (1 if (1 - i + h) == c else 0) - Fr(rho) * (1 if (0 - i + h) == c else 0)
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
        return {"h": h, "rho": str(rho), "l": [str(v) for v in x[:h + 1]], "P": [[str(v) for v in r] for r in Pv],
                "lam": {",".join(map(str, k)): str(x[h + 1 + i]) for i, k in enumerate(keysL) if x[h + 1 + i]},
                "nu": {",".join(map(str, k)): str(x[h + 1 + len(keysL) + i]) for i, k in enumerate(keysN) if x[h + 1 + len(keysL) + i]}}
    return None


def best_box(gc, bc, mu, L, h, rho, normcap=100):
    """largest square half-width w (binary search over powers) certified by a single center certificate."""
    num = center_cert_scaled(gc, bc, mu, L, h, rho, normcap)
    if num is None:
        return None, None
    cert = exactify(num, gc, bc, mu, L, h, rho)
    if cert is None:
        return None, None
    eps = Fr(num["s"] / 2).limit_denominator(10**9)
    best = None
    w = Fr(1, 2 ** 20)
    while w < 1:
        ok, ch = verify_box(cert, gc, bc, w, w, mu, L, h, eps)
        if not ok:
            break
        best = (w, cert, eps)
        w *= 2
    return best, num["s"]


def verify_box_corners(cert, gc, bc, wg, wb, mu, L, h, corners=None):
    """Sharper box test. R(u,v) = R_aff(u,v) + R_hi(u,v) with R_aff affine. Let delta = sum_{i+j>=2} ||C_ij||_F wg^i wb^j.
    If -R_aff(corner) - delta*I is PSD at all 4 corners (exact), then by convexity -R_aff(u,v) - delta*I is PSD on the box,
    and since ||R_hi(u,v)||_2 <= delta there, -R(u,v) is PSD on the whole box.
    corners: optional list of vertices (gamma, beta) of a convex polygon contained in the box |u| <= wg, |v| <= wb;
    the affine part is then checked at those vertices instead, and the conclusion holds on that polygon."""
    gc, bc, wg, wb, mu, L = map(Fr, (gc, bc, wg, wb, mu, L))
    if not (bc - wb > 0 or bc + wb < 0):
        return False, {"beta != 0 on box": False}
    dim, rho, lam, nu, linA, QA, linB, QB = residuals_poly(cert, gc, bc, mu, L, h)
    keepB = [k for k in range(dim) if k != 2]
    checks = {"0 <= rho < 1": 0 <= rho < 1, "lambda, nu >= 0": all(v >= 0 for v in list(lam.values()) + list(nu.values())),
              "nu only on {*, t-h+1..t+1}": all(set(k) <= set(["*"] + list(range(-h + 1, 2))) for k in nu),
              "(A) linear part == 0": all(v == 0 for v in linA), "(B) linear part == 0": all(v == 0 for v in linB),
              "(B) has no g_{t-h} entries": all(not QB[2][q] and not QB[q][2] for q in range(dim))}
    for name, Q, idx in (("A", QA, list(range(dim))), ("B", QB, keepB)):
        mons = set()
        for p in idx:
            for q in idx:
                mons |= set(Q[p][q])
        delta = sum((frob_upper([Q[p][q].get(m, Fr(0)) for p in idx for q in idx]) * wg ** m[0] * wb ** m[1]
                     for m in mons if m[0] + m[1] >= 2), Fr(0))
        ok_c = True
        uvs = ([(su * wg, sv * wb) for su, sv in itertools.product((-1, 1), repeat=2)] if corners is None
               else [(Fr(g) - gc, Fr(b) - bc) for g, b in corners])
        if corners is not None and not all(abs(u) <= wg and abs(v) <= wb for u, v in uvs):
            return False, {"polygon inside bounding box": False}
        for u, v in uvs:
            M = [[-(Q[p][q].get((0, 0), Fr(0)) + Q[p][q].get((1, 0), Fr(0)) * u + Q[p][q].get((0, 1), Fr(0)) * v)
                  - (delta if p == q else 0) for q in idx] for p in idx]
            ok_c &= H.psd_exact(M)
        checks[f"({name}) corners PSD with higher-order margin"] = ok_c
        checks[f"({name}) higher-order bound"] = float(delta)
    ok = all(v for k, v in checks.items() if not k.endswith("bound"))
    return ok, checks


def best_box_corners(gc, bc, mu, L, h, rho, normcap=100):
    num = center_cert_scaled(gc, bc, mu, L, h, rho, normcap)
    if num is None:
        return None, None
    cert = exactify(num, gc, bc, mu, L, h, rho)
    if cert is None:
        return None, None
    best = None
    w = Fr(1, 2 ** 20)
    while w < 1:
        ok, ch = verify_box_corners(cert, gc, bc, w, w, mu, L, h)
        if not ok:
            break
        best = (w, cert)
        w *= 2
    return best, num["s"]


def robust_cert(gc, bc, w, mu, L, h, rho, normcap=100, corners=None):
    """SDP whose certificate must work at the 4 corners of the box (gc +- w, bc +- w) simultaneously."""
    import cvxpy as cp
    import numpy as np
    if corners is None:
        corners = [(Fr(gc) + su * Fr(w), Fr(bc) + sv * Fr(w)) for su in (-1, 1) for sv in (-1, 1)]
    h_ = h
    ns = 2 * (h_ + 1)
    P = cp.Variable((ns, ns), symmetric=True); l = cp.Variable(h_ + 1)
    # multipliers are shared across corners (the certificate is parameter-independent)
    dim0, pts0, _, _, _ = Hh.structure(corners[0][0], corners[0][1], h_)
    pairsA = list(itertools.permutations(pts0, 2))
    ptsB = ["*"] + list(range(-h_ + 1, 2))
    pairsB = list(itertools.permutations(ptsB, 2))
    lam = {k: cp.Variable(nonneg=True) for k in pairsA}; nu = {k: cp.Variable(nonneg=True) for k in pairsB}
    s = cp.Variable()
    cons = [cp.norm(P, "fro") + cp.norm(l, 1) + sum(lam.values()) + sum(nu.values()) <= normcap]
    toF = lambda M: np.array([[float(v) for v in row] for row in M])  # noqa: E731
    nf = h_ + 2
    first = True
    for (g, b) in corners:
        dim, pts, X, G, F = Hh.structure(g, b, h_)
        I = {k: Hh.interp(k[0], k[1], X, G, F, Fr(mu), Fr(L), dim) for k in pairsA}
        def Vp(shift):
            St = toF(Hh.state_vectors(X, G, h_, shift)); lin = [0] * nf
            for i in range(h_ + 1):
                lin[shift - i + h_] = lin[shift - i + h_] + l[i]
            return lin, St.T @ P @ St
        lt, Qt = Vp(0); l1, Q1 = Vp(1)
        QA = Q1 - float(rho) * Qt + sum(lam[k] * toF(I[k][1]) for k in pairsA)
        QB = -Q1 + sum(nu[k] * toF(I[k][1]) for k in pairsB)
        if first:   # linear parts are parameter-independent
            cons += [v == 0 for v in [l1[c] - float(rho) * lt[c] + sum(lam[k] * float(I[k][0][c]) for k in pairsA) for c in range(nf)]]
            cons += [v == 0 for v in [(1 if c == nf - 1 else 0) - l1[c] + sum(nu[k] * float(I[k][0][c]) for k in pairsB) for c in range(nf)]]
            first = False
        keepB = [k for k in range(dim) if k != 2]
        cons += [-(QA + QA.T) / 2 - s * np.eye(dim) >> 0, (-(QB + QB.T) / 2)[np.ix_(keepB, keepB)] - s * np.eye(len(keepB)) >> 0]
    cp.Problem(cp.Maximize(s), cons).solve(solver=cp.CLARABEL)
    if s.value is None or s.value <= 1e-9:
        return None
    return {"P": P.value, "l": l.value, "lam": {k: v.value for k, v in lam.items()}, "nu": {k: v.value for k, v in nu.items()}, "s": float(s.value)}


def certify_box_robust(gc, bc, w, mu, L, h, rho, normcap=100):
    num = robust_cert(gc, bc, w, mu, L, h, rho, normcap)
    if num is None:
        return None, "robust SDP infeasible"
    cert = exactify(num, gc, bc, mu, L, h, rho)
    if cert is None:
        return None, "exactify failed"
    ok, ch = verify_box_corners(cert, gc, bc, w, w, mu, L, h)
    return (cert if ok else None), ch


def largest_robust_box(gc, bc, mu, L, h, rho, normcap=100):
    best = None
    w = Fr(1, 2 ** 14)
    while w < Fr(1, 4):
        c, ch = certify_box_robust(gc, bc, w, mu, L, h, rho, normcap)
        if c is None:
            break
        best = (w, c)
        w *= 2
    return best
