#!/usr/bin/env python3
"""
CELL certificates for heavy-ball on F_{mu,L} (L = 1): exact classification of whole REGIONS of (gamma, beta), not points.

Coordinates. Write gamma = 2 t (1 + beta). The stability triangle of HB on quadratics, 0 < beta < 1, 0 < gamma < 2(1+beta),
is the unit square 0 < t, beta < 1. A cell is a rectangle [t0, t1] x [b0, b1] in (t, beta); its image in the
(gamma, beta) plane is the trapezoid with vertices (2 t (1+b), b), t in {t0, t1}, b in {b0, b1} (its t-edges lie on lines
through (0, -1), its beta-edges are horizontal), so it is CONVEX with those 4 vertices.
Its (gamma, beta)-area is (t1 - t0)(b1 - b0)(2 + b0 + b1), exactly; the whole triangle has area 3.

CYCLE cells. Fix a 1D cycle X. Its forced gradients are g_t = ((1+b)x_t - x_{t+1} - b x_{t-1}) / gamma, so the 1D
interpolation constraints  mu d <= g_c - g_a <= L d  (d = x_c - x_a >= 0 for consecutive sorted points) are, times gamma,
LINEAR in (gamma, beta), and the sorted order of the x's does not depend on (gamma, beta). So X is a cycle on a convex
polygon as soon as it is one at the vertices. Exact check: verify_cycle_cell.

CONVERGENCE cells. One history-h Lyapunov certificate (rho, l, P, lam, nu) for the whole trapezoid: hb_region's test with
the affine part checked at the 4 trapezoid vertices (convexity) and the higher-order part bounded by exact Frobenius
norms over a box containing the trapezoid. Exact check: verify_lyap_cell.
"""
from __future__ import annotations

from fractions import Fraction as Fr

import hb_cycles as C

try:
    import numpy as np
    from scipy.optimize import linprog
except ImportError:  # pragma: no cover
    np = None


def verts(rect):
    t0, t1, b0, b1 = map(Fr, rect)
    return [(2 * t * (1 + b), b) for t in (t0, t1) for b in (b0, b1)]


def area(rect):
    t0, t1, b0, b1 = map(Fr, rect)
    return (t1 - t0) * (b1 - b0) * (2 + b0 + b1)


def grid_rect(i, j, NG):
    h = Fr(1, 2 * NG)
    return (Fr(j, NG) - h, Fr(j, NG) + h, Fr(i, NG) - h, Fr(i, NG) + h)


def split(rect):
    t0, t1, b0, b1 = map(Fr, rect)
    tm, bm = (t0 + t1) / 2, (b0 + b1) / 2
    return [(t0, tm, b0, bm), (tm, t1, b0, bm), (t0, tm, bm, b1), (tm, t1, bm, b1)]


def center(rect):
    t0, t1, b0, b1 = map(Fr, rect)
    t, b = (t0 + t1) / 2, (b0 + b1) / 2
    return 2 * t * (1 + b), b


def valid_rect(rect):
    t0, t1, b0, b1 = map(Fr, rect)
    return 0 < t0 < t1 < 1 and 0 < b0 < b1 < 1


# ---------------- cycles

def sorted_order(X, gamma, beta):
    G = C.gradients(X, gamma, beta)
    return [t for _, _, t in sorted((X[t], G[t], t) for t in range(len(X)))]


def verify_cycle_cell(X, rect, mu, L):
    if not valid_rect(rect):
        return False, "bad rectangle"
    X = [Fr(v) for v in X]
    for (g, b) in verts(rect):
        ok, msg = C.verify_cycle(X, g, b, mu, L)
        if not ok:
            return False, f"vertex ({g}, {b}): {msg}"
    return True, f"{len(X)}-cycle valid on the whole cell"


def lp_robust(K, order, V, mu, L):
    """max margin s: X with fixed order, x_max - x_min = 1, all constraints at all vertices V with slack s."""
    rows, rhs = [], []
    for (g, b) in V:
        g, b = float(g), float(b)
        M = np.zeros((K, K))
        for t in range(K):
            M[t, t] += 1 + b
            M[t, (t + 1) % K] -= 1
            M[t, (t - 1) % K] -= b
        for a, c in zip(order, order[1:]):
            e = np.zeros(K); e[c] += 1; e[a] -= 1
            dg = M[c] - M[a]                                  # = gamma (g_c - g_a)
            rows.append(np.append(mu * g * e - dg, 1.0)); rhs.append(0.0)
            rows.append(np.append(dg - L * g * e, 1.0)); rhs.append(0.0)
            rows.append(np.append(-e, 1.0)); rhs.append(0.0)
    Aeq = np.zeros((2, K + 1)); Aeq[0, order[-1]] = 1; Aeq[0, order[0]] = -1; Aeq[1, order[0]] = 1
    cobj = np.zeros(K + 1); cobj[-1] = -1
    res = linprog(cobj, A_ub=np.array(rows), b_ub=np.array(rhs), A_eq=Aeq, b_eq=[1.0, 0.0],
                  bounds=[(None, None)] * K + [(None, 1.0)], method="highs")
    if res.status != 0 or res.x[-1] <= 1e-12:
        return None
    return res.x[:K], res.x[-1]


def certify_cycle_cell(rect, mu, L, X0=None, Kmax=40):
    V = verts(rect)
    cands = []
    if X0 is not None:
        Xc = [Fr(v) for v in X0]
        g, b = center(rect)
        cands.append((len(Xc), sorted_order(Xc, g, b)))
    for K in range(2, Kmax + 1):
        for _, order in C.orderings(K):
            cands.append((K, list(order)))
    for K, order in cands:
        r = lp_robust(K, order, V, float(mu), float(L))
        if r is None:
            continue
        Xf, s = r
        for den in (10**3, 10**4, 10**6, 10**8):
            X = [Fr(v).limit_denominator(den) for v in Xf]
            if verify_cycle_cell(X, rect, Fr(mu), Fr(L))[0]:
                return {"X": [str(v) for v in X]}
    return None


# ---------------- convergence (history-h Lyapunov)

def _box(rect):
    gc, bc = center(rect)
    V = verts(rect)
    return gc, bc, max(abs(g - gc) for g, _ in V), max(abs(b - bc) for _, b in V), V


def certify_lyap_cell(rect, mu, L, h=1, rho=Fr(9999, 10000), normcap=100):
    import hb_region as R
    gc, bc, wg, wb, V = _box(rect)
    num = R.robust_cert(gc, bc, None, mu, L, h, rho, normcap, corners=V)
    if num is None:
        return None
    cert = R.exactify(num, gc, bc, mu, L, h, rho)
    if cert is None:
        return None
    return {"cert": cert} if R.verify_box_corners(cert, gc, bc, wg, wb, mu, L, h, corners=V)[0] else None


def verify_lyap_cell(cert, rect, mu, L):
    import hb_region as R
    if not valid_rect(rect):
        return False, "bad rectangle"
    gc, bc, wg, wb, V = _box(rect)
    return R.verify_box_corners(cert, gc, bc, wg, wb, mu, L, int(cert["h"]), corners=V)


# ---------------- compact exact repair (small denominators)

def compact_cert(cert, rect, mu, L, den=10**8):
    """Round l, lam, nu to denominators <= den, then restore the (parameter-free) linear equalities EXACTLY by
    re-solving for a few pivot unknowns (largest multipliers first). The equality coefficients lie in {0, +-1, rho},
    so the result keeps small denominators. Returns a certificate that still has to pass verify_lyap_cell."""
    import itertools as it
    import hb_lyap_h as Hh
    h = int(cert["h"]); rho = Fr(cert["rho"]); nf = h + 2
    gc, bc = center(rect)
    dim, pts, X, G, F = Hh.structure(gc, bc, h)
    R = lambda v: Fr(v).limit_denominator(den)  # noqa: E731
    lamv = {Hh._key(k): R(Fr(v)) for k, v in cert["lam"].items()}
    nuv = {Hh._key(k): R(Fr(v)) for k, v in cert["nu"].items()}
    lv = [R(Fr(v)) for v in cert["l"]]
    keysL, keysN = list(lamv), list(nuv)
    lin = {k: Hh.interp(k[0], k[1], X, G, F, Fr(mu), Fr(L), dim)[0] for k in set(keysL) | set(keysN)}
    nvar = (h + 1) + len(keysL) + len(keysN)
    A, b = [], []
    for c in range(nf):
        row = [Fr(0)] * nvar
        for i in range(h + 1):
            row[i] += (1 if (1 - i + h) == c else 0) - rho * (1 if (0 - i + h) == c else 0)
        for idx, k in enumerate(keysL):
            row[h + 1 + idx] = lin[k][c]
        A.append(row); b.append(Fr(0))
    for c in range(nf):
        row = [Fr(0)] * nvar
        for i in range(h + 1):
            row[i] -= (1 if (1 - i + h) == c else 0)
        for idx, k in enumerate(keysN):
            row[h + 1 + len(keysL) + idx] = lin[k][c]
        A.append(row); b.append(-Fr(1 if c == nf - 1 else 0))
    x = lv + [lamv[k] for k in keysL] + [nuv[k] for k in keysN]
    # pivot order: the l's (free sign) first, then multipliers by decreasing size
    order = list(range(h + 1)) + sorted(range(h + 1, nvar), key=lambda q: -x[q])
    M = [row[:] for row in A]; rhs = b[:]
    piv = []
    r = 0
    for q in order:
        pr = next((i for i in range(r, len(M)) if M[i][q] != 0), None)
        if pr is None:
            continue
        M[r], M[pr] = M[pr], M[r]; rhs[r], rhs[pr] = rhs[pr], rhs[r]
        f = M[r][q]; M[r] = [v / f for v in M[r]]; rhs[r] /= f
        for i in range(len(M)):
            if i != r and M[i][q] != 0:
                g = M[i][q]; M[i] = [a - g * c for a, c in zip(M[i], M[r])]; rhs[i] -= g * rhs[r]
        piv.append(q); r += 1
    if any(rhs[i] != 0 for i in range(r, len(M))):
        return None
    free = [q for q in range(nvar) if q not in piv]
    for i, q in enumerate(piv):
        x[q] = rhs[i] - sum(M[i][f] * x[f] for f in free)
    if any(v < 0 for v in x[h + 1:]):
        return None
    out = dict(cert)
    out["l"] = [str(v) for v in x[:h + 1]]
    out["lam"] = {",".join(map(str, k)): str(x[h + 1 + i]) for i, k in enumerate(keysL) if x[h + 1 + i]}
    out["nu"] = {",".join(map(str, k)): str(x[h + 1 + len(keysL) + i]) for i, k in enumerate(keysN) if x[h + 1 + len(keysL) + i]}
    out["P"] = [[str(R(Fr(v))) for v in row] for row in cert["P"]]
    return out
