#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for FORM-20064 (Section 3.3):
  Maximal Angle of the Cone Sum PSD_n + N_n and the 4x4 Copositive Cone COP_4.

Verifies:
  1. Exact algebraic identity (q + s) + g*(x + r) = ((r + s) + g*(x + q)) + (1 - g)*(q - r)
     and the 6-line cone-sum maximal angle proof over exact Fractions.
  2. Exact 4x4 attainment witness (P4, N4) in PSD_4 x N_4 with angle 3*pi/4.
  3. Exact 5x5 attainment witness (P5, N5) from C_5 in PSD_5 x N_5 over Q(sqrt(5)),
     achieving cos(theta) = -(1 + sqrt(5)) / (2*sqrt(5)) = -sqrt((3 + sqrt(5))/10).
  4. Exact 4-eigenvalue inequality: for l1 >= l2 >= l3 >= l4 with l1 >= 0,
     l1 + l4 >= 0, and l1 + l2 + l3 + l4 >= 0, 2 * sum_{l_i < 0} l_i^2 <= sum l_i^2.
  5. Randomized concrete matrix checks for SPN_n = PSD_n + N_n (n = 2, 3, 4, 5).
"""

from fractions import Fraction
import math
import random


def mat_add(A, B):
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_ip(A, B):
    n = len(A)
    return sum(A[i][j] * B[i][j] for i in range(n) for j in range(n))


def rank1_mat(v):
    n = len(v)
    return [[v[i] * v[j] for j in range(n)] for i in range(n)]


def check_cone_sum_identity():
    """Verify the core algebraic identity and both cases (r >= 0, r < 0) in exact Q."""
    rng = random.Random(202601)
    for _ in range(500):
        # Generate random PSD matrices P1, P2 (sums of rank-1) and NN matrices N1, N2
        n = rng.choice([2, 3, 4, 5])
        def rand_psd():
            M = [[Fraction(0) for _ in range(n)] for _ in range(n)]
            for _ in range(n):
                v = [Fraction(rng.randint(-4, 4)) for _ in range(n)]
                M = mat_add(M, rank1_mat(v))
            return M
        def rand_nn():
            M = [[Fraction(0) for _ in range(n)] for _ in range(n)]
            for i in range(n):
                for j in range(i, n):
                    val = Fraction(rng.randint(0, 5))
                    M[i][j] = M[j][i] = val
            return M

        P1, P2 = rand_psd(), rand_psd()
        N1, N2 = rand_nn(), rand_nn()
        A = mat_add(P1, N1)
        B = mat_add(P2, N2)
        P = mat_add(P1, P2)
        N = mat_add(N1, N2)

        x = mat_ip(P1, P1) + mat_ip(P2, P2) + mat_ip(N1, N1) + mat_ip(N2, N2)
        q = 2 * mat_ip(P1, P2) + 2 * mat_ip(N1, N2)
        r = 2 * mat_ip(P1, N1) + 2 * mat_ip(P2, N2)
        s = 2 * mat_ip(P1, N2) + 2 * mat_ip(P2, N1)

        assert q >= 0, "Acute cone property violated!"
        assert mat_ip(A, A) + mat_ip(B, B) == x + r
        assert 2 * mat_ip(A, B) == q + s
        assert mat_ip(P, P) + mat_ip(N, N) == x + q
        assert 2 * mat_ip(P, N) == r + s

        g = Fraction(rng.randint(1, 10), 10)
        lhs = (q + s) + g * (x + r)
        rhs = ((r + s) + g * (x + q)) + (1 - g) * (q - r)
        assert lhs == rhs, "Core algebraic identity failed!"

        # For n <= 4, verify 2 * <A, B>^2 <= ||A||^2 ||B||^2 whenever <A, B> < 0
        if n <= 4 and mat_ip(A, B) < 0:
            assert 2 * mat_ip(A, B) ** 2 <= mat_ip(A, A) * mat_ip(B, B), (
                f"COP_{n} 3pi/4 bound violated!"
            )
    print("[PASS] 1. Exact cone-sum identity and 500 random exact-Q SPN_n checks (n=2..5).")


def check_witness_n4():
    """Verify the exact 4x4 witness (P4, N4) attaining angle 3*pi/4."""
    v4 = [Fraction(1), Fraction(-1), Fraction(0), Fraction(0)]
    P4 = rank1_mat(v4)
    N4 = [
        [Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]
    ip_pn = mat_ip(P4, N4)
    ip_pp = mat_ip(P4, P4)
    ip_nn = mat_ip(N4, N4)
    assert ip_pn == Fraction(-2)
    assert ip_pp == Fraction(4)
    assert ip_nn == Fraction(2)
    assert ip_pn < 0
    assert 2 * ip_pn * ip_pn == ip_pp * ip_nn
    # Verify N4 is nonnegative and P4 is PSD (rank-1 v4 v4^T)
    assert all(N4[i][j] >= 0 for i in range(4) for j in range(4))
    print("[PASS] 2. Exact 4x4 attainment witness: <P4, N4> = -2, ||P4||^2 = 4, ||N4||^2 = 2 (theta = 3pi/4).")


class QSqrt5:
    """Exact arithmetic in Q(sqrt(5)): a + b * sqrt(5) with a, b in Q."""
    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, o):
        return QSqrt5(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return QSqrt5(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        return QSqrt5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def to_float(self):
        return float(self.a) + float(self.b) * math.sqrt(5.0)


def check_witness_n5_c5():
    """Verify the exact 5x5 witness (P5, N5) from C_5 in Q(sqrt(5))."""
    # Adjacency matrix N5 of C_5
    N5 = [[QSqrt5(0) for _ in range(5)] for _ in range(5)]
    for i in range(5):
        N5[i][(i + 1) % 5] = QSqrt5(1)
        N5[i][(i - 1) % 5] = QSqrt5(1)

    # Negative definite part P5 = (N5)_- of C_5:
    # Circulant with entries:
    #   diag (dist 0): (2/5) * (1 + sqrt(5))/2 = (1 + sqrt(5))/5
    #   adj  (dist 1): (2/5) * ((1 + sqrt(5))/2) * cos(4pi/5)
    #                  cos(4pi/5) = -(1 + sqrt(5))/4
    #                  => -(1 + sqrt(5))^2 / 20 = -(6 + 2*sqrt(5))/20 = -(3 + sqrt(5))/10
    #   nonadj (dist 2): (2/5) * ((1 + sqrt(5))/2) * cos(2pi/5)
    #                  cos(2pi/5) = (sqrt(5) - 1)/4
    #                  => (5 - 1)/20 = 1/5
    c0 = QSqrt5(Fraction(1, 5), Fraction(1, 5))
    c1 = QSqrt5(Fraction(-3, 10), Fraction(-1, 10))
    c2 = QSqrt5(Fraction(1, 5), Fraction(0))

    P5 = [[QSqrt5(0) for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(5):
            d = min((i - j) % 5, (j - i) % 5)
            P5[i][j] = c0 if d == 0 else (c1 if d == 1 else c2)

    # Verify N5 + P5 = (N5)_+ is orthogonal to P5 and has all nonnegative entries
    N5_plus = [[N5[i][j] + P5[i][j] for j in range(5)] for i in range(5)]
    for i in range(5):
        for j in range(5):
            assert N5_plus[i][j].to_float() > 0

    def q5_ip(A, B):
        tot = QSqrt5(0)
        for i in range(5):
            for j in range(5):
                tot = tot + A[i][j] * B[i][j]
        return tot

    assert q5_ip(N5_plus, P5) == QSqrt5(0), "N5_+ and P5 must be orthogonal!"

    # Check P5 is PSD: its eigenvalues (DFT of circulant [c0, c1, c2, c2, c1])
    # k=0: c0 + 2*c1 + 2*c2 = (1+s)/5 - (3+s)/5 + 2/5 = 0
    assert c0 + QSqrt5(2) * c1 + QSqrt5(2) * c2 == QSqrt5(0)
    # k=1,4: c0 + 2*c1*cos(2pi/5) + 2*c2*cos(4pi/5) = 0
    cos1 = QSqrt5(Fraction(-1, 4), Fraction(1, 4))
    cos2 = QSqrt5(Fraction(-1, 4), Fraction(-1, 4))
    assert c0 + QSqrt5(2) * c1 * cos1 + QSqrt5(2) * c2 * cos2 == QSqrt5(0)
    # k=2,3: c0 + 2*c1*cos(4pi/5) + 2*c2*cos(2pi/5) = (1 + sqrt(5))/2 > 0
    ev23 = c0 + QSqrt5(2) * c1 * cos2 + QSqrt5(2) * c2 * cos1
    assert ev23 == QSqrt5(Fraction(1, 2), Fraction(1, 2))

    # Exact ratio: <P5, N5>^2 / (||P5||^2 * ||N5||^2) = (3 + sqrt(5)) / 10
    ip_pn = q5_ip(P5, N5)
    ip_pp = q5_ip(P5, P5)
    ip_nn = q5_ip(N5, N5)
    assert ip_pn == QSqrt5(-3, -1)
    assert ip_pp == QSqrt5(3, 1)
    assert ip_nn == QSqrt5(10, 0)
    assert QSqrt5(10) * (ip_pn * ip_pn) == QSqrt5(3, 1) * (ip_pp * ip_nn)
    cos_val = ip_pn.to_float() / math.sqrt(ip_pp.to_float() * ip_nn.to_float())
    angle_deg = math.degrees(math.acos(cos_val))
    print(f"[PASS] 3. Exact 5x5 C_5 witness in Q(sqrt(5)): cos^2 = (3+sqrt(5))/10, angle = {angle_deg:.6f} deg.")


def check_four_eigenvalue_bound():
    """Verify the 4-eigenvalue inequality on 20,000 random valid 4-tuples and edge cases."""
    rng = random.Random(202602)
    edge_cases = [
        (1, 1, -1, -1),
        (1, 0, 0, -1),
        (3, -1, -1, -1),
        (2, 0, -1, -1),
        (1, 1, 1, 1),
        (0, 0, 0, 0),
        (5, 1, -2, -4),
    ]
    for tup in edge_cases:
        l1, l2, l3, l4 = [Fraction(v) for v in tup]
        assert l1 >= l2 >= l3 >= l4 and l1 >= 0 and l1 + l4 >= 0 and l1 + l2 + l3 + l4 >= 0
        neg_sq = sum(v * v for v in (l1, l2, l3, l4) if v < 0)
        pos_sq = sum(v * v for v in (l1, l2, l3, l4) if v >= 0)
        assert neg_sq <= pos_sq

    for _ in range(20000):
        l1 = Fraction(rng.randint(1, 100), 10)
        l4 = Fraction(rng.randint(-int(l1 * 10), int(l1 * 10)), 10)
        l2 = Fraction(rng.randint(int(l4 * 10), int(l1 * 10)), 10)
        l3 = Fraction(rng.randint(int(l4 * 10), int(l2 * 10)), 10)
        if l1 + l2 + l3 + l4 < 0:
            continue
        neg_sq = sum(v * v for v in (l1, l2, l3, l4) if v < 0)
        pos_sq = sum(v * v for v in (l1, l2, l3, l4) if v >= 0)
        assert neg_sq <= pos_sq
    print("[PASS] 4. Exact 4-eigenvalue inequality verified on all edge cases and 20,000 random 4-tuples.")


def main():
    check_cone_sum_identity()
    check_witness_n4()
    check_witness_n5_c5()
    check_four_eigenvalue_bound()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
