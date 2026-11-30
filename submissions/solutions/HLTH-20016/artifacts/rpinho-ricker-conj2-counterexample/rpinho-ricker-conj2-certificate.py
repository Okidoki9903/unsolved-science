#!/usr/bin/env python3
"""HLTH-20016 (Luis, Axioms 13 (2024) 246, doi:10.3390/axioms13040246): a counterexample to Conjecture 2.

Conjecture 2: if alpha(t+p) = alpha(t), 0 < alpha(t) < 1, 0 < sigma^2 < 2 and c1 != 0, then a locally
asymptotically stable p-periodic cycle of the evolutionary Ricker model is globally asymptotically stable.

Model (1) of the paper, single species:
    x(t+1) = x(t) exp(alpha(t) - u(t)^2/2 - c0 x(t)),   u(t+1) = (1 - sigma^2) u(t) - c1 sigma^2 x(t).

Parameters (exact rationals): p = 3, alpha = (4/5, 7/10, 1/5), c0 = 1/40, c1 = -3/10, sigma^2 = 3/2.
They satisfy every hypothesis of Conjecture 2 (and sigma^2 = 3/2 is inside the range 1 < sigma^2 < 2 of Theorem 2).

This script proves with interval arithmetic (mpmath.iv, outward rounding, 40 digits):
  A. a 3-periodic cycle C3 exists and is unique in a small box (Krawczyk test on F3 - id),
  B. a 6-periodic orbit C6 exists and is unique in another small box (Krawczyk test on F6 - id),
  C. both are locally asymptotically stable: for every matrix in the interval enclosure of the monodromy
     matrix, Jury's conditions det < 1 and |trace| < 1 + det hold (both eigenvalues inside the unit circle),
  D. every point of both orbits lies in the open first quadrant x > 0, u > 0 (the region where Theorem 2
     places its cycle when c1 < 0), and the boxes of C6 are disjoint from the boxes of C3.
So C3 is a locally asymptotically stable 3-periodic cycle, and C6 together with its basin (an open set,
since C6 is stable) never approaches C3: C3 is not globally asymptotically stable. Nor can any other
cycle be, since C3 and C6 are two disjoint attractors. Conjecture 2 fails as stated.
"""
from mpmath import iv, mp

iv.dps = 40
mp.dps = 40
Q = lambda a, b=1: iv.mpf(a) / b
AL = [Q(4, 5), Q(7, 10), Q(1, 5)]
C0, C1, S2 = Q(1, 40), Q(-3, 10), Q(3, 2)


def F(t, z):
    x, u = z
    return (x * iv.exp(AL[t % 3] - u ** 2 / 2 - C0 * x), (1 - S2) * u - C1 * S2 * x)


def J(t, z):
    x, u = z
    e = iv.exp(AL[t % 3] - u ** 2 / 2 - C0 * x)
    return [[e * (1 - C0 * x), -u * x * e], [-C1 * S2, 1 - S2]]


def mul(A, B):
    return [[A[i][0] * B[0][j] + A[i][1] * B[1][j] for j in range(2)] for i in range(2)]


def flow(z, k):
    """image and interval Jacobian of the k-step map starting at phase 0, plus the orbit boxes"""
    D = [[Q(1), Q(0)], [Q(0), Q(1)]]
    orbit = []
    for t in range(k):
        orbit.append(z)
        D = mul(J(t, z), D)
        z = F(t, z)
    return z, D, orbit


def mid(a):
    return (a.a + a.b) / 2 if hasattr(a, 'a') else a


def krawczyk(center, k, r):
    m = (Q(mp.mpf(center[0])), Q(mp.mpf(center[1])))
    X = (m[0] + iv.mpf([-r, r]), m[1] + iv.mpf([-r, r]))
    Pm, Dm, _ = flow(m, k)
    G = (Pm[0] - m[0], Pm[1] - m[1])
    # Y = approximate inverse of (DPhi(m) - I), as exact point intervals
    a, b = mp.mpf(mid(Dm[0][0]).a) - 1, mp.mpf(mid(Dm[0][1]).a)
    c, d = mp.mpf(mid(Dm[1][0]).a), mp.mpf(mid(Dm[1][1]).a) - 1
    det = a * d - b * c
    Y = [[Q(d / det), Q(-b / det)], [Q(-c / det), Q(a / det)]]
    PX, DX, orbit = flow(X, k)
    A = [[DX[0][0] - 1, DX[0][1]], [DX[1][0], DX[1][1] - 1]]
    YA = mul(Y, A)
    R = [[(1 if i == j else 0) - YA[i][j] for j in range(2)] for i in range(2)]
    dx = (X[0] - m[0], X[1] - m[1])
    K = tuple(m[i] - (Y[i][0] * G[0] + Y[i][1] * G[1]) + R[i][0] * dx[0] + R[i][1] * dx[1] for i in range(2))
    inside = all(X[i].a < K[i].a and K[i].b < X[i].b for i in range(2))
    return inside, X, DX, orbit


def jury(M):
    tr = M[0][0] + M[1][1]
    det = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return (det.b < 1) and (abs(tr).b < 1 + det.a), tr, det


def disjoint(A, B):
    return A[0].b < B[0].a or B[0].b < A[0].a or A[1].b < B[1].a or B[1].b < A[1].a


def main():
    # numerical phase-0 points (from forward iteration + Newton in double precision); boxes of radius 1e-9
    c3 = ('3.036915763791943', '1.320069052098940')
    c6 = ('2.501795659277105', '1.773914426940541')
    ok3, X3, D3, O3 = krawczyk(c3, 3, mp.mpf('1e-9'))
    ok6, X6, D6, O6 = krawczyk(c6, 6, mp.mpf('1e-9'))
    print(f"A. Krawczyk F3: K(X) inside X: {ok3}   box x in {X3[0]}, u in {X3[1]}")
    print(f"B. Krawczyk F6: K(X) inside X: {ok6}   box x in {X6[0]}, u in {X6[1]}")
    s3, tr3, de3 = jury(D3)
    s6, tr6, de6 = jury(D6)
    print(f"C. C3 monodromy: trace in {tr3}, det in {de3}, Jury holds: {s3}")
    print(f"   C6 monodromy: trace in {tr6}, det in {de6}, Jury holds: {s6}")
    quad = all(z[0].a > 0 and z[1].a > 0 for z in O3 + O6)
    sep = all(disjoint(a, b) for a in O6 for b in O3)
    # minimal period of C6 is 6: its phase-0 box and the box three steps later are disjoint
    per6 = disjoint(O6[0], O6[3])
    print(f"D. all orbit boxes in open first quadrant: {quad}; C6 boxes disjoint from C3 boxes: {sep}; C6 not 3-periodic: {per6}")
    print("   min u over both orbits >", min(float(z[1].a) for z in O3 + O6))
    ok = ok3 and ok6 and s3 and s6 and quad and sep and per6
    print("CERTIFIED: Conjecture 2 fails at p=3, alpha=(4/5,7/10,1/5), c0=1/40, c1=-3/10, sigma^2=3/2" if ok else "NOT CERTIFIED")
    raise SystemExit(0 if ok else 1)


if __name__ == "__main__":
    main()
