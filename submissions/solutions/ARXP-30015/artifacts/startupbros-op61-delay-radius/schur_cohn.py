"""Exact Schur-Cohn root count (real rational polynomials): #roots in open unit disk D of p, when no unit-circle root
shows up in the recursion (|p_k(0)| != |lc_k| at every step). Rule: Tp = p0*p - lc*p*  (p* = reversed coefficients), degree drops by 1;
#D(p) = #D(Tp) + [|p0| < |lc|]. Tested against numpy.roots in test_schur_cohn()."""
from fractions import Fraction as F
def charpoly_coeffs(C):
    """Faddeev-LeVerrier over Fractions: returns [1, c1, ..., cn] for det(zI - C)."""
    n = len(C); coeffs = [F(1)]; Mk = [[F(0)]*n for _ in range(n)]
    I = [[F(1) if i == j else F(0) for j in range(n)] for i in range(n)]
    ck = F(1)
    for k in range(1, n+1):
        # M_k = C*M_{k-1} + c_{k-1} I
        Mk = [[sum(C[i][t]*Mk[t][j] for t in range(n) if Mk[t][j] != 0 and C[i][t] != 0) + ck*I[i][j] for j in range(n)] for i in range(n)]
        CM = [[sum(C[i][t]*Mk[t][j] for t in range(n) if C[i][t] != 0 and Mk[t][j] != 0) for j in range(n)] for i in range(n)]
        ck = -sum(CM[i][i] for i in range(n))/k
        coeffs.append(ck)
    return coeffs  # highest degree first
def count_inside(coeffs):
    """coeffs highest-first, nonzero leading. Returns (#roots in D, ok); ok=False on a unit-circle tie.
    Rouche on |z|=1 (|p*|=|p|): if |p0|>|lc|, #D(p)=#D(Tp); if |p0|<|lc|, #D(p)=deg p - #D(Tp)."""
    p = list(coeffs)
    if len(p) == 1: return 0, True
    lc, p0 = p[0], p[-1]
    if abs(lc) == abs(p0): return 0, False
    t = [p0*a - lc*b for a, b in zip(p, p[::-1])]
    assert t[0] == 0
    t = t[1:]
    while len(t) > 1 and t[0] == 0: t = t[1:]
    if len(t) == 1 and t[0] == 0: return 0, False
    sub, ok = count_inside(t)
    if not ok: return 0, False
    return (sub if abs(p0) > abs(lc) else len(p)-1-sub), True
def test_schur_cohn():
    import random, numpy as np
    random.seed(3)
    for _ in range(300):
        n = random.randint(1, 8)
        co = [F(1)] + [F(random.randint(-30, 30), 10) for _ in range(n)]
        ins, ok = count_inside(co)
        if not ok: continue
        r = np.roots([float(c) for c in co]); assert ins == int((abs(r) < 1).sum()), (co, ins, r)
    return True
if __name__ == "__main__":
    print(test_schur_cohn())
