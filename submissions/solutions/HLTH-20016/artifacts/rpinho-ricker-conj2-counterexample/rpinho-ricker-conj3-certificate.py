#!/usr/bin/env python3
"""HLTH-20016 (Luis, Axioms 13 (2024) 246): counterexamples to Conjecture 3, and to Theorem 3 as stated.

Autonomous evolutionary Ricker competition model (3), n = 2:
    x_i' = x_i exp(alpha_i - u_i^2/2 - sum_j c_ij x_j),   u_i' = (1 - sigma_i^2) u_i - sigma_i^2 c_i x_i.

Theorem 3 (as stated): the interior fixed point E* is globally asymptotically stable if it is locally
asymptotically stable and 0 < alpha_i < 1, 1 < sigma_i^2 < 2, c_i != 0.  Conjecture 3: the same for sigma_i^2 < 1.

Mechanism: the trait cost c_i^2 x_i^2 / 2 makes the interior equations alpha_i - c_i^2 x_i^2/2 - sum_j c_ij x_j = 0
nonlinear, so a locally stable interior equilibrium can coexist with a locally stable boundary equilibrium
(species 2 excluded). Interior points near the boundary equilibrium converge to it, so E* is not globally stable.

Example A (Conjecture 3, sigma^2 < 1) and Example B (Theorem 3 range, 1 < sigma^2 < 2), exact rationals, all
c_ij > 0, c_1, c_2 < 0, 0 < alpha_i < 1. For each, with mpmath interval arithmetic (40 digits):
  - Krawczyk test: a unique fixed point of F in a box around the interior equilibrium E* (x_1, x_2 > 0) and
    a unique fixed point in a box around the boundary equilibrium B = (x_1*, 0, -c_1 x_1*, 0);
  - both locally asymptotically stable: the infinity norm of the 256th power (8 squarings) of the interval Jacobian is < 1;
  - the two boxes are disjoint.
B is a hyperbolic sink of the full 4-dimensional map, so its basin contains a neighbourhood of B, which
includes interior points (x_2 > 0, u_2 > 0). Those orbits converge to B, not to E*.
"""
import numpy as np
from mpmath import iv, mp
from scipy.optimize import fsolve

iv.dps = 40
mp.dps = 40
Q = lambda a, b=1: iv.mpf(a) / b

EXAMPLES = {
    "A (Conjecture 3: sigma^2 < 1)": dict(al=[(2, 5), (71, 100)], C=[[(11, 10), (3, 1)], [(11, 5), (12, 25)]],
                                          c=[(-43, 100), (-11, 1)], s2=[(13, 25), (41, 50)]),
    "B (Theorem 3 range: 1 < sigma^2 < 2)": dict(al=[(2, 5), (99, 100)], C=[[(6, 5), (23, 10)], [(33, 10), (13, 25)]],
                                                 c=[(-43, 100), (-49, 5)], s2=[(17, 10), (13, 10)]),
}


def mulN(A, B):
    n = len(A)
    return [[sum((A[i][k] * B[k][j] for k in range(n)), Q(0)) for j in range(n)] for i in range(n)]


def make(ex):
    al = [Q(*a) for a in ex['al']]; C = [[Q(*v) for v in r] for r in ex['C']]
    c = [Q(*v) for v in ex['c']]; s2 = [Q(*v) for v in ex['s2']]

    def F(z):
        x, u = z[:2], z[2:]
        return [x[i] * iv.exp(al[i] - u[i] ** 2 / 2 - C[i][0] * x[0] - C[i][1] * x[1]) for i in range(2)] + \
               [(1 - s2[i]) * u[i] - s2[i] * c[i] * x[i] for i in range(2)]

    def J(z):
        x, u = z[:2], z[2:]
        M = [[Q(0)] * 4 for _ in range(4)]
        for i in range(2):
            e = iv.exp(al[i] - u[i] ** 2 / 2 - C[i][0] * x[0] - C[i][1] * x[1])
            for j in range(2):
                M[i][j] = (e if i == j else Q(0)) - x[i] * e * C[i][j]
            M[i][2 + i] = -u[i] * x[i] * e
            M[2 + i][i] = -s2[i] * c[i]
            M[2 + i][2 + i] = 1 - s2[i]
        return M
    return F, J


def krawczyk(F, J, center, r):
    m = [Q(mp.mpf(v)) for v in center]
    X = [mi + iv.mpf([-r, r]) for mi in m]
    Fm = F(m); G = [Fm[i] - m[i] for i in range(4)]
    Jm = J(m)
    A0 = np.array([[float(mp.mpf(Jm[i][j].a)) - (1 if i == j else 0) for j in range(4)] for i in range(4)])
    Yf = np.linalg.inv(A0); Y = [[Q(mp.mpf(Yf[i][j])) for j in range(4)] for i in range(4)]
    JX = J(X)
    YA = mulN(Y, [[JX[i][j] - (1 if i == j else 0) for j in range(4)] for i in range(4)])
    dx = [X[i] - m[i] for i in range(4)]
    K = [m[i] - sum((Y[i][j] * G[j] for j in range(4)), Q(0))
         + sum((((1 if i == j else 0) - YA[i][j]) * dx[j] for j in range(4)), Q(0)) for i in range(4)]
    return all(X[i].a < K[i].a and K[i].b < X[i].b for i in range(4)), X, JX


def norm_pow(M, k):
    """infinity-norm bound of M^(2^k) by repeated squaring"""
    P = M
    for _ in range(k):
        P = mulN(P, P)
    return max(sum((abs(P[i][j]).b for j in range(4)), mp.mpf(0)) for i in range(4))


def floats(ex):
    al = np.array([a / b for a, b in ex['al']]); C = np.array([[a / b for a, b in r] for r in ex['C']])
    c = np.array([a / b for a, b in ex['c']])
    return al, C, c


def main():
    allok = True
    for name, ex in EXAMPLES.items():
        F, J = make(ex)
        al, C, c = floats(ex)
        # interior equilibria (float), then pick the locally stable one
        sols = []
        for g in np.linspace(0.01, 1.5, 15):
            for h in np.linspace(0.01, 1.5, 15):
                s, info, ier, _ = fsolve(lambda x: al - c * c * x * x / 2 - C @ x, [g, h], full_output=True, xtol=1e-15)
                if ier == 1 and (s > 1e-6).all() and not any(np.allclose(s, t, atol=1e-9) for t in sols):
                    sols.append(s)
        x1 = (-C[0, 0] + np.sqrt(C[0, 0] ** 2 + 2 * al[0] * c[0] ** 2)) / c[0] ** 2
        boundary = [x1, 0.0, -c[0] * x1, 0.0]
        print(f"Example {name}: interior equilibria found (float): {[tuple(np.round(s, 6)) for s in sols]}")
        res = []
        for s in sols:
            ok, X, JX = krawczyk(F, J, [*s, *(-c * s)], mp.mpf('1e-10'))
            nb = norm_pow(JX, 8)
            res.append((ok, nb, X, s))
        stable = [t for t in res if t[0] and t[1] < 1]
        okb, XB, JB = krawczyk(F, J, boundary, mp.mpf('1e-10'))
        nB = norm_pow(JB, 8)
        print(f"  interior E*: Krawczyk {[t[0] for t in res]}, ||J^256||_inf bounds {[float(t[1]) for t in res]}")
        print(f"  boundary B = ({x1:.6f}, 0, {-c[0]*x1:.6f}, 0): Krawczyk {okb}, ||J^256||_inf < {float(nB):.4g}")
        ok = bool(stable) and okb and nB < 1 and all(any(XB[i].b < E[2][i].a or E[2][i].b < XB[i].a for i in range(4)) for E in stable)
        ok = ok and all(E[2][0].a > 0 and E[2][1].a > 0 for E in stable)
        print(f"  => locally stable interior E* at x = {tuple(np.round(stable[0][3], 6)) if stable else None} coexists with a locally stable boundary equilibrium: {ok}")
        allok = allok and ok
    print("CERTIFIED" if allok else "NOT CERTIFIED")
    raise SystemExit(0 if allok else 1)


if __name__ == "__main__":
    main()
