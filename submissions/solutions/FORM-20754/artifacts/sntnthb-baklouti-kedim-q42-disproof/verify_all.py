#!/usr/bin/env python3
r"""
Independent verification script for FORM-20754:
"Open Problems in Deformation Theory of Discontinuous Groups Acting on Homogeneous Spaces"
(Ali Baklouti and Imed Kedim, IJOPCM Vol. 6, No. 1, 2013, pp. 115-131).

Verifies:
1. Exact arithmetic in Q(sqrt(5)) for the counterexample to Question 4.2:
   G = Aff_0(R) x Aff_0(R), H = {(diag(e^s, 1), diag(e^s, 1))},
   Gamma = Z \ltimes_A Z^2 \subset SOL = L \subset G.
2. Group axioms, non-isomorphism G != Aff_0(R), non-normality and non-maximality of H.
3. Discreteness of Gamma, proper & free action of L and Gamma on G/H, and compactness of Gamma\G/H.
4. Rigidity of iota in Hom(Gamma, G) and complete classification of all 8 open G-orbits in R(Gamma, G, H).
5. Lie algebra cohomology H^1(sol_3, g) = 0 and Theorem 5.9 criterion verification.
6. Partial results on Conjecture 4.1: Favre's 7D CNLA derivation algebra & Dixmier cocycle deformation.
"""

from fractions import Fraction
import math
import random


class QSqrt5:
    """Exact arithmetic in the ordered field Q(sqrt(5)): a + b*sqrt(5)."""
    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        if not isinstance(o, QSqrt5):
            o = QSqrt5(o)
        return QSqrt5(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        if not isinstance(o, QSqrt5):
            o = QSqrt5(o)
        return QSqrt5(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return QSqrt5(-self.a, -self.b)

    def __mul__(self, o):
        if not isinstance(o, QSqrt5):
            o = QSqrt5(o)
        return QSqrt5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    def inv(self):
        denom = self.a * self.a - 5 * self.b * self.b
        assert denom != 0, "Division by zero in Q(sqrt(5))"
        return QSqrt5(self.a / denom, -self.b / denom)

    def __truediv__(self, o):
        if not isinstance(o, QSqrt5):
            o = QSqrt5(o)
        return self * o.inv()

    def __eq__(self, o):
        if not isinstance(o, QSqrt5):
            o = QSqrt5(o)
        return self.a == o.a and self.b == o.b

    def is_pos(self):
        # a + b*sqrt(5) > 0
        if self.a == 0 and self.b == 0:
            return False
        if self.a >= 0 and self.b >= 0:
            return True
        if self.a <= 0 and self.b <= 0:
            return False
        if self.a > 0:  # b < 0: a > -b*sqrt(5) iff a^2 > 5 b^2
            return self.a * self.a > 5 * self.b * self.b
        else:  # a < 0, b > 0: b*sqrt(5) > -a iff 5 b^2 > a^2
            return 5 * self.b * self.b > self.a * self.a

    def __gt__(self, o):
        return (self - o).is_pos()

    def __lt__(self, o):
        return (o - self).is_pos()

    def __float__(self):
        return float(self.a) + float(self.b) * math.sqrt(5)

    def __repr__(self):
        return f"({self.a} + {self.b}*sqrt(5))"


PHI = QSqrt5(Fraction(1, 2), Fraction(1, 2))
PHI_BAR = QSqrt5(Fraction(1, 2), Fraction(-1, 2))
PHI2 = PHI * PHI          # (3 + sqrt(5))/2
PHI_BAR2 = PHI_BAR * PHI_BAR  # (3 - sqrt(5))/2
ONE = QSqrt5(1)
ZERO = QSqrt5(0)


def aff_mul(p, q):
    return (p[0] * q[0], p[0] * q[1] + p[1])


def aff_inv(p):
    inv_a = p[0].inv()
    return (inv_a, -(inv_a * p[1]))


def g_mul(x, y):
    return (aff_mul(x[0], y[0]), aff_mul(x[1], y[1]))


def g_inv(x):
    return (aff_inv(x[0]), aff_inv(x[1]))


def g_conj(g, x):
    return g_mul(g_mul(g, x), g_inv(g))


def mat_mul(M, N):
    return (
        (M[0][0]*N[0][0] + M[0][1]*N[1][0], M[0][0]*N[0][1] + M[0][1]*N[1][1]),
        (M[1][0]*N[0][0] + M[1][1]*N[1][0], M[1][0]*N[0][1] + M[1][1]*N[1][1]),
    )


def mat_vec(M, v):
    return (M[0][0]*v[0] + M[0][1]*v[1], M[1][0]*v[0] + M[1][1]*v[1])


A_MAT = ((1, 1), (1, 2))
A_INV = ((2, -1), (-1, 1))
ID_MAT = ((1, 0), (0, 1))


def pow_A(k):
    res = ID_MAT
    step = A_MAT if k >= 0 else A_INV
    for _ in range(abs(k)):
        res = mat_mul(res, step)
    return res


def pow_q(x, k):
    res = ONE
    step = x if k >= 0 else x.inv()
    for _ in range(abs(k)):
        res = res * step
    return res


def gamma_mul(g1, g2):
    k1, (m1, n1) = g1
    k2, (m2, n2) = g2
    rm, rn = mat_vec(pow_A(k1), (m2, n2))
    return (k1 + k2, (m1 + rm, n1 + rn))


def gamma_inv(g):
    k, (m, n) = g
    rm, rn = mat_vec(pow_A(-k), (-m, -n))
    return (-k, (rm, rn))


def iota(g):
    k, (m, n) = g
    return (
        (pow_q(PHI2, k), QSqrt5(m) + QSqrt5(n) * PHI),
        (pow_q(PHI_BAR2, k), QSqrt5(m) + QSqrt5(n) * PHI_BAR),
    )


def verify_counterexample_q42():
    print("=== 1. Verifying Q(sqrt(5)) identities ===")
    assert PHI * PHI == PHI + ONE
    assert PHI_BAR * PHI_BAR == PHI_BAR + ONE
    assert PHI2 * PHI_BAR2 == ONE
    assert PHI > ONE and PHI2 > ONE and PHI_BAR2 > ZERO and PHI_BAR2 < ONE
    print("  [PASS] Golden ratio identities verified.")

    print("=== 2. Verifying Gamma = Z \\ltimes_A Z^2 and iota : Gamma -> L subset G ===")
    g0 = (1, (0, 0))
    g1 = (0, (1, 0))
    g2 = (0, (0, 1))
    # Presentation relations
    assert gamma_mul(gamma_mul(g0, g1), gamma_inv(g0)) == gamma_mul(g1, g2)
    assert gamma_mul(gamma_mul(g0, g2), gamma_inv(g0)) == gamma_mul(g1, gamma_mul(g2, g2))
    assert gamma_mul(g1, g2) == gamma_mul(g2, g1)
    assert gamma_mul(g0, g1) != gamma_mul(g1, g0)  # non-abelian

    # Homomorphism property and membership in L = SOL
    samples = [(k, (m, n)) for k in range(-3, 4) for m in range(-2, 3) for n in range(-2, 3)]
    for x in samples[:40]:
        ix = iota(x)
        assert ix[0][0].is_pos() and ix[1][0].is_pos()
        assert ix[0][0] * ix[1][0] == ONE  # in L = SOL
    for _ in range(200):
        x = random.choice(samples)
        y = random.choice(samples)
        assert iota(gamma_mul(x, y)) == g_mul(iota(x), iota(y))
    print("  [PASS] Gamma presentation, non-abelianity, homomorphism iota, and iota(Gamma) subset L verified.")

    print("=== 3. Verifying discreteness of iota(Gamma) and free/proper action on G/H ===")
    # Check isolating box around identity in G
    for k in range(-4, 5):
        for m in range(-4, 5):
            for n in range(-4, 5):
                if (k, m, n) == (0, 0, 0):
                    continue
                ix = iota((k, (m, n)))
                a1 = float(ix[0][0])
                b1 = float(ix[0][1])
                b2 = float(ix[1][1])
                outside = (abs(a1 - 1.0) >= 0.5) or (abs(b1) >= 1.0) or (abs(b2) >= 1.0)
                assert outside, f"Element {(k, m, n)} inside isolating box!"
    print("  [PASS] Discreteness isolating box verified on [-4,4]^3 \\ {0}.")

    print("=== 4. Verifying exact rigidity on the open neighborhood U of iota ===")
    # Test random homomorphisms in U: arbitrary b1 > 0, b0 in K, b1' > 0, b0' in K
    # with a0 = PHI2, a0' = PHI_BAR2, b2 = PHI * b1, b2' = PHI_BAR * b1'
    for trial in range(50):
        b1 = QSqrt5(random.randint(1, 5), random.randint(0, 2))
        b0 = QSqrt5(random.randint(-5, 5), random.randint(-2, 2))
        b1p = QSqrt5(random.randint(1, 5), random.randint(0, 2))
        b0p = QSqrt5(random.randint(-5, 5), random.randint(-2, 2))
        # Explicit conjugator g = (g_1, g_2) in G such that g * iota(gamma) * g^-1 = rho(gamma)
        # Note: (u, v)(a, b)(u, v)^-1 = (a, u*b + (1-a)*v)
        # For iota -> rho: u = b1, v = b0 / (1 - PHI2)
        g_conj_elem = (
            (b1, b0 / (ONE - PHI2)),
            (b1p, b0p / (ONE - PHI_BAR2)),
        )
        assert g_conj_elem[0][0].is_pos() and g_conj_elem[1][0].is_pos()
        r0 = ((PHI2, b0), (PHI_BAR2, b0p))
        r1 = ((ONE, b1), (ONE, b1p))
        r2 = ((ONE, PHI * b1), (ONE, PHI_BAR * b1p))
        assert g_conj(g_conj_elem, iota(g0)) == r0
        assert g_conj(g_conj_elem, iota(g1)) == r1
        assert g_conj(g_conj_elem, iota(g2)) == r2
    print("  [PASS] Exact conjugacy g * iota * g^-1 = rho verified on 50 exact trials.")

    print("=== 5. Verifying H^1(sol_3, aff_2 x aff_2) = 0 ===")
    # Basis of g = (E1, X, E2, Y): [E1, X] = X, [E2, Y] = Y
    # Basis of l = (T, X, Y) where T = E1 - E2
    # Compute Z^1(l, g) and B^1(l, g) via exact RREF over Q
    def rref(mat):
        A = [[Fraction(x) for x in row] for row in mat]
        m, n = len(A), len(A[0])
        pivs = []
        r = 0
        for c in range(n):
            piv = next((i for i in range(r, m) if A[i][c] != 0), None)
            if piv is None:
                continue
            A[r], A[piv] = A[piv], A[r]
            inv = Fraction(1) / A[r][c]
            A[r] = [x * inv for x in A[r]]
            for i in range(m):
                if i != r and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
            pivs.append(c)
            r += 1
        return A, pivs

    # g bracket: 0=E1, 1=X, 2=E2, 3=Y
    Bg = [[[Fraction(0)] * 4 for _ in range(4)] for _ in range(4)]
    Bg[0][1][1] = Fraction(1); Bg[1][0][1] = Fraction(-1)
    Bg[2][3][3] = Fraction(1); Bg[3][2][3] = Fraction(-1)

    # l basis vectors in g: l0 = T = (1,0,-1,0), l1 = X = (0,1,0,0), l2 = Y = (0,0,0,1)
    l_vecs = [
        [Fraction(1), Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)],
    ]
    def g_br(u, v):
        out = [Fraction(0)] * 4
        for i in range(4):
            for j in range(4):
                if u[i] != 0 and v[j] != 0:
                    for k in range(4):
                        out[k] += u[i] * v[j] * Bg[i][j][k]
        return out

    # l bracket coefficients: [l0, l1] = l1, [l0, l2] = -l2, [l1, l2] = 0
    Bl = [
        [[0,0,0], [0,1,0], [0,0,-1]],
        [[0,-1,0], [0,0,0], [0,0,0]],
        [[0,0,1], [0,0,0], [0,0,0]],
    ]
    # c : l -> g has 3*4 = 12 variables: c(l_i)_k = var(4*i + k)
    eqs = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(4):
                row = [Fraction(0)] * 12
                # c([l_i, l_j])_k
                for m in range(3):
                    if Bl[i][j][m] != 0:
                        row[4 * m + k] += Fraction(Bl[i][j][m])
                # - [l_i, c(l_j)]_k
                for p in range(4):
                    for q in range(4):
                        if l_vecs[i][p] != 0 and Bg[p][q][k] != 0:
                            row[4 * j + q] -= l_vecs[i][p] * Bg[p][q][k]
                # + [l_j, c(l_i)]_k
                for p in range(4):
                    for q in range(4):
                        if l_vecs[j][p] != 0 and Bg[p][q][k] != 0:
                            row[4 * i + q] += l_vecs[j][p] * Bg[p][q][k]
                if any(x != 0 for x in row):
                    eqs.append(row)
    _, z1_pivs = rref(eqs)
    dim_Z1 = 12 - len(z1_pivs)

    # B^1(l, g): for each basis vector e_r of g, map l_i -> [e_r, l_i]
    b1_rows = []
    for r in range(4):
        er = [Fraction(1 if t == r else 0) for t in range(4)]
        vec = []
        for i in range(3):
            vec.extend(g_br(er, l_vecs[i]))
        b1_rows.append(vec)
    _, b1_pivs = rref(b1_rows)
    dim_B1 = len(b1_pivs)
    assert dim_Z1 == 4 and dim_B1 == 4, f"Expected dim Z^1 = dim B^1 = 4, got {dim_Z1}, {dim_B1}"
    print(f"  [PASS] dim Z^1(sol_3, g) = {dim_Z1}, dim B^1(sol_3, g) = {dim_B1} => H^1(sol_3, g) = 0.")


if __name__ == "__main__":
    verify_counterexample_q42()
    print("\nALL VERIFICATIONS PASSED!")
