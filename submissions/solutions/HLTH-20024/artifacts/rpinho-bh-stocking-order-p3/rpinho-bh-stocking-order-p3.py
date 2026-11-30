"""HLTH-20024, Open Problem 3.1 (AlSharawi 2012 / AlSharawi & Amleh 2016), Beverton-Holt case, p = 3.

Model (survey Eq. 3.3): x_{n+1} = K mu x_n / (K + (mu-1) x_n) + h_n, mu > 1, K > 0, h_n >= 0,
3-periodic stocking (h_0, h_1, h_2), not all zero. It has a globally attracting 3-cycle.
Rotations of (h_0, h_1, h_2) give the same cycle, so the only other order is (h_0, h_2, h_1).

Claim (exact): with u = x/K, eta_j = h_j/K,
  sum over the cycle for (h0,h1,h2)  -  sum for (h0,h2,h1)
    = K mu^2 (mu-1)^2 (eta0-eta1)(eta1-eta2)(eta2-eta0) / (Q01 Q02 Q12),
  Q_ab = (mu-1)^2 eta_a eta_b + (mu^2-1)(eta_a+eta_b) + mu^2 + mu + 1 > 0.
So the averages differ by that over 3, and the order in which the quotas increase cyclically
(h0 < h1 < h2 up to rotation) always gives the strictly larger average (equal only if two quotas are equal).

Why the square roots cancel: g_h(u) = mu u/(1+(mu-1)u) + h is the Moebius map of
M_h = N + h E with N = [[mu,0],[mu-1,1]], E = [[mu-1,1],[0,0]]. For three such matrices
tr(ABC) - tr(ACB) = tr(A[B,C]) and [B,C] is a multiple of [N,E], with tr(N[N,E]) = tr(E[N,E]) = 0.
So every rotation of both orders has the same trace and determinant mu^3, hence the same
discriminant. The script checks the rest with exact algebra.

Checks (exit 0 = all pass):
  1. trace equality and the exact identity above (sympy, symbolic in mu, eta0, eta1, eta2);
  2. the survey's own worked example (mu=2, K=3, h=(1, 2, 2+h)): difference of averages
     27 h (h+1) / (46 (11h+103)(5h+46));
  3. 1,000 random cases: forward iteration vs the formula (error < 1e-9 of the average).
"""
import sys
import numpy as np
import sympy as sp

mu, e0, e1, e2, s = sp.symbols('mu eta0 eta1 eta2 s', positive=True)
c = mu - 1

def M(h):
    return sp.Matrix([[mu + c * h, h], [c, 1]])

def prod(hs):
    P = sp.eye(2)
    for h in hs:
        P = M(h) * P
    return P

def cycle_sum(hs):
    """Sum of the attracting 3-cycle, as rational part + s * coefficient (s = sqrt(common discriminant))."""
    rat, coef = 0, 0
    for r in range(3):
        a, b, cc, d = prod(hs[r:] + hs[:r])
        # fixed point of (a u + b)/(cc u + d): cc u^2 + (d-a) u - b = 0; b, cc > 0, so one positive root
        rat += (a - d) / (2 * cc)
        coef += 1 / (2 * cc)
    return sp.cancel(sp.together(rat)), sp.cancel(sp.together(coef))

def check_symbolic():
    A, B = [e0, e1, e2], [e0, e2, e1]
    for r in range(3):
        assert sp.expand(prod(A[r:] + A[:r]).trace() - prod(B).trace()) == 0
        assert sp.expand(prod(B[r:] + B[:r]).trace() - prod(B).trace()) == 0
    assert sp.expand(prod(A).det() - mu ** 3) == 0
    rA, cA = cycle_sum(A)
    rB, cB = cycle_sum(B)
    assert sp.cancel(sp.together(cA - cB)) == 0
    Q = lambda a, b: (mu - 1) ** 2 * a * b + (mu ** 2 - 1) * (a + b) + mu ** 2 + mu + 1
    F = mu ** 2 * (mu - 1) ** 2 * (e0 - e1) * (e1 - e2) * (e2 - e0) / (Q(e0, e1) * Q(e0, e2) * Q(e1, e2))
    assert sp.cancel(sp.together(rA - rB - F)) == 0
    return F

def check_survey_example(F):
    h = sp.Symbol('h', positive=True)
    K = 3
    D = sp.simplify(sp.Rational(K, 3) * F.subs({mu: 2, e0: sp.Rational(1, 3), e1: sp.Rational(2, 3), e2: (2 + h) / 3}))
    target = 27 * h * (h + 1) / (46 * (11 * h + 103) * (5 * h + 46))
    assert sp.simplify(D - target) == 0
    return D

def check_numeric(F, n=1000):
    f = sp.lambdify((mu, e0, e1, e2), F, 'math')
    rng = np.random.default_rng(3)
    worst = 0.0
    def avg(m, K, hs):
        x = K
        for _ in range(400):
            for hn in hs:
                x = K * m * x / (K + (m - 1) * x) + hn
        tot = 0.0
        for hn in hs:
            tot += x
            x = K * m * x / (K + (m - 1) * x) + hn
        return tot / 3
    for _ in range(n):
        m = 1 + 10 ** rng.uniform(-1.5, 1.5)
        K = 10 ** rng.uniform(-1, 2)
        hs = list(K * 10 ** rng.uniform(-2, 1, 3))
        d_sim = avg(m, K, hs) - avg(m, K, [hs[0], hs[2], hs[1]])
        d_for = K / 3 * f(m, *(np.array(hs) / K))
        worst = max(worst, abs(d_sim - d_for) / avg(m, K, hs))   # error relative to the average
    assert worst < 1e-9, worst
    return worst

if __name__ == "__main__":
    F = check_symbolic()
    print("1. exact identity: sum(h0,h1,h2) - sum(h0,h2,h1) =", sp.factor(F), "(K = 1)")
    print("2. survey example reproduced:", check_survey_example(F))
    print("3. numeric check, worst error relative to the average:", check_numeric(F))
    print("PASS")
    sys.exit(0)
