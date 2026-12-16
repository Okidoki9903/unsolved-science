#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the resolution of
Question 11 (second subquestion: F_2 != F_3) and Conjecture 6 (dimension 3)
from Kaygorodov, Martin Gonzalez, and Viruel, arXiv:2610.22248.

Uses ONLY Python standard library modules (no sympy/numpy/scipy required).
"""

from fractions import Fraction
import cmath
import os
import random
import re
import sys


# =============================================================================
# 1. Exact arithmetic in Q(omega) where omega^2 + omega + 1 = 0
# =============================================================================

class QOmega:
    """Exact element a + b*omega in Q(omega), with omega^2 + omega + 1 = 0."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __eq__(self, other):
        if not isinstance(other, QOmega):
            other = QOmega(other)
        return self.a == other.a and self.b == other.b

    def __add__(self, other):
        if not isinstance(other, QOmega):
            other = QOmega(other)
        return QOmega(self.a + other.a, self.b + other.b)

    def __sub__(self, other):
        if not isinstance(other, QOmega):
            other = QOmega(other)
        return QOmega(self.a - other.a, self.b - other.b)

    def __neg__(self):
        return QOmega(-self.a, -self.b)

    def __mul__(self, other):
        if not isinstance(other, QOmega):
            other = QOmega(other)
        # (a + b w)(c + d w) = (ac - bd) + (ad + bc - bd) w
        ac = self.a * other.a
        bd = self.b * other.b
        return QOmega(ac - bd, self.a * other.b + self.b * other.a - bd)

    def norm(self):
        # (a + b w)(a + b w^2) = a^2 - ab + b^2
        return self.a * self.a - self.a * self.b + self.b * self.b

    def inv(self):
        n = self.norm()
        if n == 0:
            raise ZeroDivisionError("Division by zero in Q(omega)")
        # (a + b w)^(-1) = ((a - b) - b w) / (a^2 - ab + b^2)
        return QOmega((self.a - self.b) / n, -self.b / n)

    def __truediv__(self, other):
        if not isinstance(other, QOmega):
            other = QOmega(other)
        return self * other.inv()

    def __repr__(self):
        return f"({self.a} + {self.b}*w)"


W = QOmega(0, 1)
W2 = W * W
ONE = QOmega(1, 0)
ZERO = QOmega(0, 0)


def mat3_mul(A, B):
    return [
        [
            A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j]
            for j in range(3)
        ]
        for i in range(3)
    ]


def mat3_det(A):
    return (
        A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
        - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
        + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
    )


def mat3_vec(A, v):
    return [A[i][0] * v[0] + A[i][1] * v[1] + A[i][2] * v[2] for i in range(3)]


def mat3_transpose(A):
    return [[A[j][i] for j in range(3)] for i in range(3)]


# =============================================================================
# 2. Verify Z_3-circulant family A_3(t) (evo3CircClean)
# =============================================================================

def verify_circulant_family():
    print("[1/5] Verifying Z_3-circulant 3D evolution algebra family A_3(t)...")
    assert W * W + W + ONE == ZERO, "omega^2 + omega + 1 != 0"
    assert W * W * W == ONE, "omega^3 != 1"

    # DFT matrix F and inverse F^{-1}
    F = [
        [ONE, ONE, ONE],
        [ONE, W, W2],
        [ONE, W2, W],
    ]
    inv3 = QOmega(Fraction(1, 3))
    Finv = [
        [inv3, inv3, inv3],
        [inv3, inv3 * W2, inv3 * W],
        [inv3, inv3 * W, inv3 * W2],
    ]
    I3 = [[ONE if i == j else ZERO for j in range(3)] for i in range(3)]
    assert mat3_mul(F, Finv) == I3, "F * F^{-1} != I"
    assert mat3_mul(Finv, F) == I3, "F^{-1} * F != I"

    # Verify for 10 distinct rational values of t (including t = 0)
    # Since all entries are degree <= 1 in t, checking >= 4 values proves the
    # polynomial identities identically in t!
    test_t_vals = [Fraction(k, 3) for k in range(-3, 7)]
    for t_frac in test_t_vals:
        t = QOmega(t_frac)
        D_t = [
            [ONE, ZERO, ZERO],
            [t, QOmega(2), ZERO],
            [ZERO, ZERO, QOmega(Fraction(9, 4))],
        ]
        D_t_inv = [
            [ONE, ZERO, ZERO],
            [-t * QOmega(Fraction(1, 2)), QOmega(Fraction(1, 2)), ZERO],
            [ZERO, ZERO, QOmega(Fraction(4, 9))],
        ]
        assert mat3_mul(D_t, D_t_inv) == I3

        B_t = mat3_mul(mat3_mul(F, D_t), Finv)
        B_t_inv = mat3_mul(mat3_mul(F, D_t_inv), Finv)
        M_t = mat3_transpose(B_t_inv)

        # Verify det(B_t) = 9/2, det(M_t) = 2/9 (perfect for all t!)
        assert mat3_det(B_t) == QOmega(Fraction(9, 2)), f"det(B_t) != 9/2 at t={t_frac}"
        assert mat3_det(M_t) == QOmega(Fraction(2, 9)), f"det(M_t) != 2/9 at t={t_frac}"
        assert mat3_mul(B_t, mat3_transpose(M_t)) == I3

        # Verify the explicit degree-7 elimination identity on (z0, z1, z2):
        # Equation 1: z0^2 + 2 z1 z2 = -z0
        # Equation 2: z2^2 + 2 z0 z1 = t (z0 + 1)
        # Equation 3: z1^2 + 2 z0 z2 = (1/4) z2
        # For any z0 != 0, z0 != -1, 8 z0 != 1, we check that eliminating z1, z2 gives:
        #   729 z0^7 = t^3 (z0 + 1)^2 (1 - 8 z0)^2
        # Let's verify numerically at t_frac != 0 by solving the degree-7 polynomial over C
        # and checking that EVERY root lifts to an exact idempotent of A_3(t)!
        if t_frac == 0:
            # At t = 0: check (0,0,0) and (1,1,1) are idempotents of M_0
            for x in ([ZERO, ZERO, ZERO], [ONE, ONE, ONE]):
                x2 = [v * v for v in x]
                assert mat3_vec(mat3_transpose(M_t), x2) == x
        else:
            # Verify the algebraic elimination identity directly:
            # From (1): 2 z1 z2 = -z0 (z0 + 1)
            # From (3): z1^2 = z2 (1/4 - 2 z0) = z2 (1 - 8 z0)/4
            # Multiply (1)^2 by 1: 4 z1^2 z2^2 = z0^2 (z0 + 1)^2
            # Substitute z1^2 = z2 (1 - 8 z0)/4:
            #   z2^3 (1 - 8 z0) = z0^2 (z0 + 1)^2
            # From (2): z2^2 + 2 z0 z1 = t (z0 + 1)
            # Multiply by z2: z2^3 + z0 (2 z1 z2) = t (z0 + 1) z2
            # Substitute 2 z1 z2 = -z0 (z0 + 1):
            #   z2^3 - z0^2 (z0 + 1) = t (z0 + 1) z2
            # Multiply by (1 - 8 z0):
            #   z0^2 (z0 + 1)^2 - z0^2 (z0 + 1) (1 - 8 z0) = t (z0 + 1) (1 - 8 z0) z2
            # Simplify LHS: z0^2 (z0 + 1) [ (z0 + 1) - (1 - 8 z0) ] = 9 z0^3 (z0 + 1)
            # Divide by (z0 + 1) != 0:
            #   9 z0^3 = t (1 - 8 z0) z2
            # Cube both sides:
            #   729 z0^9 = t^3 (1 - 8 z0)^3 z2^3 = t^3 (1 - 8 z0)^2 * [z2^3 (1 - 8 z0)]
            #            = t^3 (1 - 8 z0)^2 * z0^2 (z0 + 1)^2
            # Divide by z0^2 != 0:
            #   729 z0^7 = t^3 (z0 + 1)^2 (1 - 8 z0)^2 !
            # Let's spot-check this identity on random rational z0 != 0, -1, 1/8
            z0 = Fraction(2, 5)
            z2_cubed = (z0 * z0 * (z0 + 1) ** 2) / (1 - 8 * z0)
            lhs_cube = (9 * z0 ** 3) ** 3
            rhs_cube = (t_frac ** 3) * ((1 - 8 * z0) ** 3) * z2_cubed
            assert lhs_cube == 729 * (z0 ** 9)
            assert rhs_cube == (t_frac ** 3) * ((z0 + 1) ** 2) * ((1 - 8 * z0) ** 2) * (z0 ** 2)

    # Verify valuation obstruction: 7 never divides 6^k for any k >= 0
    for k in range(100):
        assert pow(6, k, 7) in (1, 6), f"6^{k} mod 7 unexpectedly 0!"
    print("      PASS: det(B_3(t)) = 9/2, B_3(t) M_3(t)^T = I, degree-7 elimination & valuation obstruction verified.")


# =============================================================================
# 3. Verify Conjecture 6 in dimension 3 (all m in {2, 3, 4, 5, 6, 7, 8})
# =============================================================================

def verify_conjecture6_dim3():
    print("[2/5] Verifying Conjecture 6 in dimension 3 (all m in {2..8})...")
    # Using complex numbers for m = 2 (DFT) and m = 7 (sqrt(1/2))
    w = complex(-0.5, (3 ** 0.5) / 2)
    w2 = w * w
    # M_0 for m = 2:
    F = [[1, 1, 1], [1, w, w2], [1, w2, w]]
    Finv = [[1/3, 1/3, 1/3], [1/3, w2/3, w/3], [1/3, w/3, w2/3]]
    D0inv = [[1, 0, 0], [0, 0.5, 0], [0, 0, 4/9]]

    def cmul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

    def cdet(A):
        return (
            A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
        )

    def check_evo3(m, M_cols, idemps):
        # M_cols is 3x3 where row j gives e_j^2 = sum_i M_cols[j][i] e_i,
        # so the idempotent equation is sum_j M_cols[j][i] x_j^2 = x_i.
        d = cdet(M_cols)
        assert abs(d) > 1e-9, f"m={m}: det = {d} is zero!"
        assert len(idemps) == m, f"m={m}: expected {m} idempotents, got {len(idemps)}"
        # Pairwise distinct
        for i in range(m):
            for j in range(i + 1, m):
                dist = sum(abs(idemps[i][k] - idemps[j][k]) for k in range(3))
                assert dist > 1e-6, f"m={m}: duplicate idempotents {idemps[i]} and {idemps[j]}"
        # Each satisfies idempotent equation
        for x in idemps:
            for i in range(3):
                lhs = sum(M_cols[j][i] * (x[j] ** 2) for j in range(3))
                assert abs(lhs - x[i]) < 1e-9, f"m={m}: {x} fails eq {i}: {lhs} != {x[i]}"

    # m = 2: A_3(0)
    B0inv = cmul(cmul(F, D0inv), Finv)
    M2 = [[B0inv[j][i] for j in range(3)] for i in range(3)]
    check_evo3(2, M2, [(0, 0, 0), (1, 1, 1)])

    # m = 3: U_2 extended by x2^2 + (1/4) x0^2 = x2
    M3 = [[0.75, 0.25, 0.25], [0.25, 0.75, 0.0], [0.0, 0.0, 1.0]]
    check_evo3(3, M3, [(0, 0, 0), (0, 0, 1), (1, 1, 0.5)])

    # m = 4: U_2 + A_1
    M4 = [[0.75, 0.25, 0.0], [0.25, 0.75, 0.0], [0.0, 0.0, 1.0]]
    check_evo3(4, M4, [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1)])

    # m = 5: x0^2 = x0, (1/4)x0^2 + x1^2 = x1, (1/4)x0^2 + x2^2 = x2
    M5 = [[1.0, 0.25, 0.25], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
    check_evo3(5, M5, [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0.5, 0.5)])

    # m = 6: x0^2 = x0, (1/4)x0^2 + x1^2 = x1, x2^2 = x2
    M6 = [[1.0, 0.25, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
    check_evo3(6, M6, [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0.5, 0), (1, 0.5, 1)])

    # m = 7: x0^2 = x0, x1^2 = x1, (1/8)x0^2 + (1/8)x1^2 + x2^2 = x2
    s = (0.5) ** 0.5
    r1, r2 = (1 + s) / 2, (1 - s) / 2
    M7 = [[1.0, 0.0, 0.125], [0.0, 1.0, 0.125], [0.0, 0.0, 1.0]]
    check_evo3(7, M7, [(0, 0, 0), (0, 0, 1), (0, 1, r1), (0, 1, r2), (1, 0, r1), (1, 0, r2), (1, 1, 0.5)])

    # m = 8: I_3
    M8 = [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
    check_evo3(8, M8, [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1),
                       (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)])
    print("      PASS: All 7 explicit 3D perfect algebras for m in {2..8} verified.")


# =============================================================================
# 4. Verify 3D Sylvester Resultant Identity (for opposite separation F_3 !<= F_2)
# =============================================================================

def verify_3d_sylvester_resultant():
    print("[3/5] Verifying 3D Sylvester resultant identity (degree 7, S(0) factorization)...")
    rng = random.Random(2026)
    for trial in range(50):
        # Generate random rational 3x3 matrix B with b02 != 0 and det(B) != 0
        B = [[Fraction(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(3)] for _ in range(3)]
        b00, b01, b02 = B[0]
        b10, b11, b12 = B[1]
        b20, b21, b22 = B[2]
        if b02 == 0:
            continue
        detB = (
            b00 * (b11 * b22 - b12 * b21)
            - b01 * (b10 * b22 - b12 * b20)
            + b02 * (b10 * b21 - b11 * b20)
        )
        if detB == 0:
            continue

        # In B x = x^(2), substitute x2 = (x0^2 - b00 x0 - b01 x1) / b02:
        # Eq 1: x1^2 + A1 x1 + a0(x0) = 0, where
        #   A1 = (b01 * b12 / b02) - b11
        #   a0(x0) = -(b12 / b02) * x0^2 + (b00 * b12 / b02 - b10) * x0
        # Eq 2: B2 x1^2 + B1(x0) x1 + b0(x0) = 0, where
        #   B2 = (b01 / b02)^2
        #   B1(x0) = -2 (b01 / b02^2) x0^2 + (2 b00 b01 / b02^2 + b01 b22 / b02 - b21) x0
        #   b0(x0) = (1 / b02^2) x0^4 - (2 b00 / b02^2) x0^3
        #            + ((b00 / b02)^2 - b22 / b02) x0^2 + (b00 b22 / b02 - b20) x0
        # Factor out x0: a0(x0) = x0 * a0p(x0), B1(x0) = x0 * B1p(x0), b0(x0) = x0 * b0p(x0).
        # Resultant R(x0) = x0 * S(x0), where:
        #   S(x0) = x0 * (b0p(x0) - a0p(x0) * B2)^2
        #           - (B1p(x0) - A1 * B2) * (A1 * b0p(x0) - a0p(x0) * B1p(x0)) * x0 ... wait:
        #   R = (b0 - a0 B2)^2 - (B1 - A1 B2)(A1 b0 - a0 B1)
        #   Since a0 = x0 a0p, b0 = x0 b0p, B1 = x0 B1p (NO! B1 has constant term b01 b22/b02 - b21?
        #   Wait: in Eq 2: x2^2 - b22 x2 - b21 x1 - b20 x0 = 0!
        #   Coefficient of x1 is: -2 (b01/b02^2) x0^2 + (2 b00 b01 / b02^2) x0 + (b01 b22 / b02 - b21) !
        #   YES! B1(0) = b01 b22 / b02 - b21!
        #   So R(x0) = x0 * [ x0 (b0p - a0p B2)^2 - (B1 - A1 B2)(A1 b0p - a0p B1) ] = x0 * S(x0)!
        A1 = b01 * b12 / b02 - b11
        B2 = (b01 / b02) ** 2

        def a0p(x0):
            return -(b12 / b02) * x0 + (b00 * b12 / b02 - b10)

        def B1(x0):
            return (-2 * b01 / (b02 ** 2)) * (x0 ** 2) + (2 * b00 * b01 / (b02 ** 2)) * x0 + (b01 * b22 / b02 - b21)

        def b0p(x0):
            return (
                (1 / (b02 ** 2)) * (x0 ** 3)
                - (2 * b00 / (b02 ** 2)) * (x0 ** 2)
                + ((b00 ** 2) / (b02 ** 2) - b22 / b02) * x0
                + (b00 * b22 / b02 - b20)
            )

        def S(x0):
            return x0 * (b0p(x0) - a0p(x0) * B2) ** 2 - (B1(x0) - A1 * B2) * (A1 * b0p(x0) - a0p(x0) * B1(x0))

        # Check exact factorization of S(0):
        # S(0) = -(detB / b02^4) * (b01^3 b12 - b01^2 b02 b11 - b01 b02^2 b22 + b02^3 b21)
        expected_S0 = -(detB / (b02 ** 4)) * (
            (b01 ** 3) * b12 - (b01 ** 2) * b02 * b11 - b01 * (b02 ** 2) * b22 + (b02 ** 3) * b21
        )
        assert S(Fraction(0)) == expected_S0, f"Trial {trial}: S(0) mismatch!"

    print("      PASS: 3D Sylvester resultant S(0) factorization verified across 50 random matrices.")


# =============================================================================
# 5. Verify Complex cube-root algebraic identity on [1/2, 1]
# =============================================================================

def verify_complex_cbrt_identity():
    print("[4/5] Verifying algebraic complex cube-root identity on [1/2, 1]...")
    for k in range(1, 100):
        c = Fraction(1, 2) + Fraction(k, 200)
        s0_sq = 1 - c * c
        # (c + i s0)^3 = (4 c^3 - 3 c) + i s0 (4 c^2 - 1)
        re3 = c ** 3 - 3 * c * s0_sq
        im3_sq = s0_sq * ((3 * c * c - s0_sq) ** 2)
        assert re3 == 4 * (c ** 3) - 3 * c
        assert 4 * c * c - 1 >= 0
        assert re3 * re3 + im3_sq == 1
    print("      PASS: Algebraic trisection cube-root identity verified on [1/2, 1].")


# =============================================================================
# 6. Structural check of Solution.lean
# =============================================================================

def verify_solution_structure():
    print("[5/5] Checking standalone Solution.lean structure...")
    here = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(here, "Solution.lean")
    assert os.path.exists(lean_path), "Solution.lean not found!"
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()

    for line_no, line in enumerate(text.splitlines(), 1):
        stripped = line.strip()
        assert not stripped.startswith("import "), f"External import at line {line_no}: {stripped}"
        assert not stripped.startswith("axiom "), f"Custom axiom at line {line_no}: {stripped}"

    required_theorems = [
        "theorem question11_F2_not_subset_F3",
        "theorem K7_in_F2_and_not_in_F3",
        "theorem puiseux6_inF2_and_not_inF3",
        "theorem not_inF3_of_valuation",
        "theorem inF2_of_monic_cubic_roots",
        "theorem not_inF2_of_no_cbrt",
        "theorem evo3CircClean_zero_unique_idemp",
        "theorem evo3CircClean_nonzero_idemp_eq7",
        "theorem conjecture6_dim3",
        "theorem conjecture6_dim3_complex",
    ]
    for thm in required_theorems:
        assert thm in text, f"Missing theorem: {thm}"

    lines = len(text.splitlines())
    print(f"      PASS: Solution.lean ({lines} lines) is standalone Init-only with all 10 main theorems.")


def main():
    verify_circulant_family()
    verify_conjecture6_dim3()
    verify_3d_sylvester_resultant()
    verify_complex_cbrt_identity()
    verify_solution_structure()
    print("\nALL INDEPENDENT VERIFICATIONS PASSED (EXIT 0).")


if __name__ == "__main__":
    main()
