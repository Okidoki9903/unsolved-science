#!/usr/bin/env python3
"""
Independent Exact-Arithmetic Verification Suite for FORM-20586 Part 2:
Karlheinz Grochenig, "Infinite totally positive matrices: some open problems"
(Acta Scientiarum Mathematicarum, August 2026, doi:10.1007/s44146-026-00264-3)

Target: Problem 2.4 (Invertibility of infinite totally positive matrices).
Portable Python 3 stdlib-only (`fractions.Fraction`, `itertools`).
"""

from fractions import Fraction
from itertools import combinations


def det_exact(M):
    """Exact determinant over Q via Bareiss / Gaussian elimination."""
    n = len(M)
    if n == 0:
        return Fraction(1)
    A = [[Fraction(x) for x in row] for row in M]
    sign = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        p = A[col][col]
        for r in range(col + 1, n):
            f = A[r][col] / p
            for c in range(col, n):
                A[r][c] -= f * A[col][c]
    prod = Fraction(sign)
    for i in range(n):
        prod *= A[i][i]
    return prod


def inv_exact(M):
    """Exact inverse of an n x n matrix over Q via Gauss-Jordan elimination."""
    n = len(M)
    A = [[Fraction(M[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Matrix is singular"
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        for c in range(2 * n):
            A[col][c] /= p
        for r in range(n):
            if r != col:
                f = A[r][col]
                for c in range(2 * n):
                    A[r][c] -= f * A[col][c]
    return [row[n:] for row in A]


def check_all_minors_nonneg(M):
    """Verify every minor of a finite matrix M is >= 0."""
    m = len(M)
    n = len(M[0])
    for k in range(1, min(m, n) + 1):
        for rows in combinations(range(m), k):
            for cols in combinations(range(n), k):
                sub = [[M[r][c] for c in cols] for r in rows]
                d = det_exact(sub)
                assert d >= 0, f"Negative minor {d} at rows={rows}, cols={cols}"


def suite_1_finite_de_boor():
    """Verify Theorem 1.4 (checkerboard inverse and ||B^-1||_inf <= M / delta)."""
    # Test on symmetric Polya frequency collocation sections K_{i,j} = 2^{-|i - j|}
    # and tridiagonal TP matrices.
    for n in [3, 5, 7]:
        B = [[Fraction(1, 3 ** abs(i - j)) for j in range(n)] for i in range(n)]
        check_all_minors_nonneg(B)
        d = det_exact(B)
        assert d > 0
        Binv = inv_exact(B)
        # Checkerboard sign pattern (-1)^(i+j) * Binv[i][j] >= 0
        for i in range(n):
            for j in range(n):
                assert ((-1) ** (i + j)) * Binv[i][j] >= 0
        # Alternating test vector x_j = (-1)^j (||x||_inf = 1)
        x = [Fraction((-1) ** j) for j in range(n)]
        Bx = [sum(B[i][j] * x[j] for j in range(n)) for i in range(n)]
        deltas = [((-1) ** i) * Bx[i] for i in range(n)]
        delta = min(deltas)
        assert delta > 0
        norm_inv = max(sum(abs(Binv[i][j]) for j in range(n)) for i in range(n))
        assert norm_inv <= Fraction(1) / delta
    print("Suite 1 (Theorem 1.4: checkerboard inverse & norm bound): PASSED")


def suite_2_example23():
    """Verify Grochenig Example 2.3: TP, banded, surjective, e_{-1} in kernel, A^T zero row -1."""
    def A(j, k):
        if j >= 0:
            return Fraction(1 if j == k else 0)
        return Fraction(1 if j == k + 1 else 0)

    # Check total positivity on [-3, 3] x [-3, 3]
    idx = list(range(-3, 4))
    M = [[A(j, k) for k in idx] for j in idx]
    check_all_minors_nonneg(M)

    # Check bandwidth 1
    for j in range(-10, 11):
        for k in range(-10, 11):
            if abs(j - k) > 1:
                assert A(j, k) == 0

    # Check kernel vector e_{-1}
    for j in range(-10, 11):
        val = sum(A(j, k) * Fraction(1 if k == -1 else 0) for k in range(-12, 13))
        assert val == 0

    # Check A^T has row -1 identically 0
    for j in range(-10, 11):
        assert A(j, -1) == 0
    print("Suite 2 (Grochenig Example 2.3 obstruction): PASSED")


def suite_3_bidiagZ():
    """Verify Theorem O3 (bidiagZMat): TP, banded, positive diagonal, l^1-kernel, dual blowup."""
    def B(j, k):
        if j >= 0:
            if k == j:
                return Fraction(1)
            if k == j + 1:
                return Fraction(2)
            return Fraction(0)
        if k == j - 1:
            return Fraction(2)
        if k == j:
            return Fraction(1)
        return Fraction(0)

    # Check total positivity on [-3, 3] x [-3, 3]
    idx = list(range(-3, 4))
    M = [[B(j, k) for k in idx] for j in idx]
    check_all_minors_nonneg(M)

    # Check strictly positive diagonal and bandwidth 1
    for j in range(-10, 11):
        assert B(j, j) == 1
        for k in range(-10, 11):
            if abs(j - k) > 1:
                assert B(j, k) == 0

    # Check l^1 kernel vector z_k = (-1/2)^k for k >= 0, 0 for k < 0
    def z(k):
        return Fraction((-1) ** k, 2 ** k) if k >= 0 else Fraction(0)

    for j in range(-10, 11):
        val = sum(B(j, k) * z(k) for k in range(j - 2, j + 3))
        assert val == 0

    # Check dual blowup: if (B^T y)_k = (-1)^k for k >= 0, then (-1)^k y_k = 2^(k+1) - 1
    y = {}
    for k in range(12):
        rhs = Fraction((-1) ** k)
        if k == 0:
            y[0] = rhs
        else:
            y[k] = rhs - 2 * y[k - 1]
        assert ((-1) ** k) * y[k] == 2 ** (k + 1) - 1
    print("Suite 3 (Bidiagonal Z obstruction with positive diagonal): PASSED")


def suite_4_boundary_flux():
    """Verify Lemmas B1 (banded) and B2 (first-moment decay) boundary-flux bounds."""
    # Polya frequency collocation matrix A_{j,k} = 2^{-|j - k|}
    # Here m_d = 2^{-d}, M1 = sum_{d >= 1} d * 2^{-d} = 2.
    # Exact boundary flux for N >= 0:
    #   Phi(A; N, M) <= 4 * M1 = 8.
    def A(j, k):
        return Fraction(1, 2 ** abs(j - k))

    M1_exact = Fraction(2)
    for N in [0, 1, 2, 4, 6]:
        M = N + 8
        part1 = sum(
            A(j, k)
            for j in range(-N, N + 1)
            for k in list(range(-M, -N)) + list(range(N + 1, M + 1))
        )
        part2 = sum(
            A(j, k)
            for j in list(range(-M, -N)) + list(range(N + 1, M + 1))
            for k in range(-N, N + 1)
        )
        assert part1 + part2 <= 4 * M1_exact

    # Banded symmetric tridiagonal TP matrix: T_{j,j} = 3, T_{j, j+-1} = 1 (w = 1, Cr = Cc = 5)
    def T(j, k):
        if j == k:
            return Fraction(3)
        if abs(j - k) == 1:
            return Fraction(1)
        return Fraction(0)

    Cr = Fraction(5)
    Cc = Fraction(5)
    w = 1
    for N in [0, 1, 3, 5]:
        M = N + 4
        part1 = sum(
            T(j, k)
            for j in range(-N, N + 1)
            for k in list(range(-M, -N)) + list(range(N + 1, M + 1))
        )
        part2 = sum(
            T(j, k)
            for j in list(range(-M, -N)) + list(range(N + 1, M + 1))
            for k in range(-N, N + 1)
        )
        assert part1 + part2 <= 2 * w * (Cr + Cc)
        # Exact flux for this tridiagonal matrix is 4 (two crossings on each side)
        assert part1 + part2 == 4
    print("Suite 4 (Boundary-flux bounds for banded & M_1-decaying matrices): PASSED")


def suite_5_dual_invertibility():
    """Verify quantitative dual alternating invertibility on finite sections of symmetric & non-symmetric TP matrices."""
    # Non-symmetric banded TP matrix: A_{j, j-1} = 1/2, A_{j, j} = 3, A_{j, j+1} = 1
    # Test x_k = (-1)^k: (-1)^j (A x)_j = 3 - 3/2 = 3/2 = delta (even at boundary >= 2 > 3/2)
    # Test y_j = (-1)^j: (-1)^k (A^T y)_k = 3 - 3/2 = 3/2 = delta'
    # So ||A^-1||_{inf->inf} <= 2/3 and ||(A^T)^-1||_{inf->inf} <= 2/3!
    def A(j, k):
        if j == k:
            return Fraction(3)
        if k == j + 1:
            return Fraction(1)
        if k == j - 1:
            return Fraction(1, 2)
        return Fraction(0)

    for N in [1, 2, 3]:
        idx = list(range(-N, N + 1))
        m = len(idx)
        BN = [[A(idx[i], idx[j]) for j in range(m)] for i in range(m)]
        check_all_minors_nonneg(BN)
        assert det_exact(BN) > 0
        BN_inv = inv_exact(BN)
        BNT = [[BN[j][i] for j in range(m)] for i in range(m)]
        BNT_inv = inv_exact(BNT)

        x = [Fraction((-1) ** i) for i in range(m)]
        delta = min(((-1) ** i) * sum(BN[i][j] * x[j] for j in range(m)) for i in range(m))
        delta_T = min(((-1) ** i) * sum(BNT[i][j] * x[j] for j in range(m)) for i in range(m))
        assert delta >= Fraction(3, 2)
        assert delta_T >= Fraction(3, 2)

        norm_inv = max(sum(abs(BN_inv[i][j]) for j in range(m)) for i in range(m))
        norm_inv_T = max(sum(abs(BNT_inv[i][j]) for j in range(m)) for i in range(m))
        assert norm_inv <= Fraction(1) / delta <= Fraction(2, 3)
        assert norm_inv_T <= Fraction(1) / delta_T <= Fraction(2, 3)
    print("Suite 5 (Quantitative dual alternating invertibility & norm bounds): PASSED")


if __name__ == "__main__":
    suite_1_finite_de_boor()
    suite_2_example23()
    suite_3_bidiagZ()
    suite_4_boundary_flux()
    suite_5_dual_invertibility()
    print("ALL 5 VERIFICATION SUITES PASSED!")
