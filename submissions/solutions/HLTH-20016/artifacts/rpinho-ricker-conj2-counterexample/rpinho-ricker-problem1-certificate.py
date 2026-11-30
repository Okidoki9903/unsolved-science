#!/usr/bin/env python3
"""HLTH-20016 (Luis, Axioms 13 (2024) 246), Problem 1: are Theorems 1 and 2 extendable when alpha(t) > 1?

Not in general. Autonomous single-species model (1) with alpha = 12/5 > 1, c0 = 11/5, c1 = -9/10,
sigma^2 = 27/25 (inside the 1 < sigma^2 < 2 range of Theorem 1, c1 < 0):
  - the interior equilibrium E* = (x*, -c1 x*), x* = (-c0 + sqrt(c0^2 + 2 alpha c1^2)) / c1^2, is locally
    asymptotically stable (Krawczyk + Jury, interval arithmetic);
  - a locally asymptotically stable 3-cycle coexists with it (Krawczyk on F^3 - id + Jury);
  - the boxes are disjoint, so E* is not globally asymptotically stable.
"""
from mpmath import iv, mp

iv.dps = 40
mp.dps = 40
Q = lambda a, b=1: iv.mpf(a) / b
AL = [Q(12, 5)] * 3
C0, C1, S2 = Q(11, 5), Q(-9, 10), Q(27, 25)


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
    import math
    a, c0, c1 = 12 / 5, 11 / 5, -9 / 10
    xs = (-c0 + math.sqrt(c0 * c0 + 2 * a * c1 * c1)) / (c1 * c1)
    okE, XE, DE, OE = krawczyk((repr(xs), repr(-c1 * xs)), 1, mp.mpf('1e-9'))
    ok3, X3, D3, O3 = krawczyk(('1.795727229', '0.383602417'), 3, mp.mpf('1e-6'))
    sE, trE, deE = jury(DE)
    s3, tr3, de3 = jury(D3)
    print(f"E*: Krawczyk {okE}, x in {XE[0]}, u in {XE[1]}; trace {trE}, det {deE}, Jury {sE}")
    print(f"3-cycle: Krawczyk {ok3}, x in {X3[0]}, u in {X3[1]}; trace {tr3}, det {de3}, Jury {s3}")
    sep = all(disjoint(XE, b) for b in O3)
    print(f"3-cycle boxes disjoint from E*: {sep}; all x > 0: {all(z[0].a > 0 for z in O3 + OE)}")
    ok = okE and ok3 and sE and s3 and sep
    print("CERTIFIED: alpha = 12/5 > 1, stable E* coexists with a stable 3-cycle" if ok else "NOT CERTIFIED")
    raise SystemExit(0 if ok else 1)


if __name__ == "__main__":
    main()
