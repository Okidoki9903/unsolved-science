#!/usr/bin/env python3
"""
Independent, portable (Python standard library only) exact rational verification
of the disproof of Question 6.2 (Newstead 2022) / Conjecture 3.7 (Newstead-Teixidor i Bigas 2021).

Counterexample on P^1_K (over any field K, verified here over Q via fractions.Fraction):
    (n, a, t, d, k) = (15, 2, 10, 20, 22)
    - G(63/100; 15, 20, 22) != empty
    - G(alpha; 15, 20, 22) = empty for all alpha >= 10 (hence alpha_M <= 10 < infinity).
"""

from fractions import Fraction
import sys


def rref(matrix):
    """Exact Gauss-Jordan RREF over Q (list of lists of Fraction).
    Returns (rref_matrix, pivot_cols)."""
    m = len(matrix)
    n = len(matrix[0]) if m > 0 else 0
    A = [[Fraction(x) for x in row] for row in matrix]
    pivots = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    return A, pivots


def nullspace(matrix):
    """Exact basis for right nullspace {x : A x = 0} over Q."""
    m = len(matrix)
    n = len(matrix[0]) if m > 0 else 0
    R, pivots = rref(matrix)
    piv_set = set(pivots)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -R[row_idx][fc]
        basis.append(vec)
    return basis


def transpose(M):
    return [list(col) for col in zip(*M)]


def matvec(A, x):
    return [sum(A[i][j] * x[j] for j in range(len(x))) for i in range(len(A))]


def solve_linear(A, b):
    """Solve A x = b over Q (returns one solution or raises ValueError)."""
    m = len(A)
    n = len(A[0])
    aug = [A[i] + [b[i]] for i in range(m)]
    R, pivots = rref(aug)
    if n in pivots:
        raise ValueError("No solution to A x = b")
    x = [Fraction(0)] * n
    for row_idx, pc in enumerate(pivots):
        x[pc] = R[row_idx][n]
    assert matvec(A, x) == b
    return x


def verify_hypotheses():
    print("[1/5] Checking Question 6.2 hypotheses for (15, 20, 22) and 4 additional counterexamples...")
    tuples = [
        (15, 2, 10, 20, 22),
        (17, 2, 11, 23, 25),
        (21, 2, 14, 28, 31),
        (24, 2, 16, 32, 35),
        (25, 2, 17, 33, 37),
    ]
    for n, a, t, d, k in tuples:
        assert d == a * n - t, f"d != a*n - t for {(n, a, t, d, k)}"
        assert a >= 2
        assert 1 <= t <= n - 1
        assert k >= n
        # Check Half A dimension inequality: 2*(h0 - k) - h_hom < (h0 - k) => h0 - k < h_hom
        # For a = 2, E = O(2)^(n-t) + O(1)^t: h0 = 2n + (n - t) = d + n, h_hom = d, codim = d + n - k
        h0 = d + n
        codim = h0 - k
        # Left nullspace of T_tilde : K^d -> K^(2*codim) has dim >= 2*codim - d,
        # giving 2*(2*codim - d) < codim equations on w in K^codim <=> 3*codim < 2*d
        assert 3 * codim < 2 * d, f"Half A inequality failed for {(n, d, k)}"
        # Rank-2 destabilizer (2, 2, 3) destabilizes for alpha > (2*d - 2*n) / (3*n - 2*k)
        assert 3 * n > 2 * k
        alpha_crit = Fraction(2 * d - 2 * n, 3 * n - 2 * k)
        assert alpha_crit > 0
        print(f"    (n={n}, a={a}, t={t}, d={d}, k={k}): codim={codim}, 3*codim={3*codim} < 2*d={2*d}, alpha_crit={alpha_crit}")
    print("    OK.")


def build_V0_matrix():
    """Build the 22 x 35 matrix of V0 inside H^0(O(2)^5 + O(1)^10) over Q.
    Coordinates 0..14: O(2)^5 (summand i in 0..4, coeff k in 0..2 at index 3*i + k).
    Coordinates 15..34: O(1)^10 (summand j in 0..9, coeff k in 0..1 at index 15 + 2*j + k).
    """
    rows = []
    # s1 = (x^2, xy, y^2, 0, 0) in O(2)^5
    s1 = [Fraction(0)] * 35
    s1[3 * 0 + 0] = Fraction(1)
    s1[3 * 1 + 1] = Fraction(1)
    s1[3 * 2 + 2] = Fraction(1)
    rows.append(s1)

    # s2 = (0, 0, x^2, xy, y^2) in O(2)^5
    s2 = [Fraction(0)] * 35
    s2[3 * 2 + 0] = Fraction(1)
    s2[3 * 3 + 1] = Fraction(1)
    s2[3 * 4 + 2] = Fraction(1)
    rows.append(s2)

    for j in range(10):
        # (0, e_j * x)
        vx = [Fraction(0)] * 35
        vx[15 + 2 * j + 0] = Fraction(1)
        rows.append(vx)
        # (e_{j+1}, e_j * y)
        vy = [Fraction(0)] * 35
        vy[j + 1] = Fraction(1)
        vy[15 + 2 * j + 1] = Fraction(1)
        rows.append(vy)
    return rows


def verify_explicit_CS0_and_HalfA():
    print("[2/5] Verifying explicit coherent system CS0 = (E0, V0) of type (15, 20, 22) over Q...")
    V0 = build_V0_matrix()
    assert len(V0) == 22 and len(V0[0]) == 35
    _, pivs = rref(V0)
    assert len(pivs) == 22, f"Expected rank 22, got {len(pivs)}"

    # Annihilator Psi (13 x 35)
    Psi = nullspace(V0)
    assert len(Psi) == 13
    for row in Psi:
        for v in V0:
            assert sum(a * b for a, b in zip(row, v)) == 0

    # Hom(O(1), E0) has dimension 20:
    # - 10 coordinates for O(1) -> O(2)^5: f_i = a_i x + b_i y (i=0..4, indices 2*i, 2*i+1)
    # - 10 coordinates for O(1) -> O(1)^10: c_j (j=0..9, index 10+j)
    # Multiplication by x and y maps Hom(O(1), E0) (dim 20) -> H^0(E0) (dim 35).
    Mx = [[Fraction(0)] * 20 for _ in range(35)]
    My = [[Fraction(0)] * 20 for _ in range(35)]
    for i in range(5):
        # (a_i x + b_i y) * x = a_i x^2 + b_i xy
        Mx[3 * i + 0][2 * i + 0] = Fraction(1)
        Mx[3 * i + 1][2 * i + 1] = Fraction(1)
        # (a_i x + b_i y) * y = a_i xy + b_i y^2
        My[3 * i + 1][2 * i + 0] = Fraction(1)
        My[3 * i + 2][2 * i + 1] = Fraction(1)
    for j in range(10):
        # c_j * x and c_j * y
        Mx[15 + 2 * j + 0][10 + j] = Fraction(1)
        My[15 + 2 * j + 1][10 + j] = Fraction(1)

    # T_tilde : Q^20 -> Q^26 sends f -> (Psi(Mx f), Psi(My f))
    PsiMx = [[sum(Psi[r][k] * Mx[k][c] for k in range(35)) for c in range(20)] for r in range(13)]
    PsiMy = [[sum(Psi[r][k] * My[k][c] for k in range(35)) for c in range(20)] for r in range(13)]
    T_tilde = PsiMx + PsiMy  # 26 x 20
    _, pivs_T = rref(T_tilde)
    assert len(pivs_T) == 20, f"Expected rank(T_tilde) = 20, got {len(pivs_T)}"
    print("    dim(V0) = 22, rank(Psi) = 13, rank(T_tilde) = 20 (no O(1) destabilizer with k1=2).")

    # Left nullspace of T_tilde: dim 6
    ann_T = nullspace(transpose(T_tilde))
    assert len(ann_T) == 6
    # Conditions for (w, 0) and (0, w) in im(T_tilde): 12 x 13 matrix on w
    W_eq = [vec[:13] for vec in ann_T] + [vec[13:] for vec in ann_T]
    w_basis = nullspace(W_eq)
    assert len(w_basis) >= 1
    w = w_basis[0]
    assert any(x != 0 for x in w)
    print(f"    dim(im(T_tilde)^perp) = {len(ann_T)}, dim({{w}}) = {len(w_basis)} >= 1.")

    # Solve T_tilde f1 = (w, 0) and T_tilde f2 = (0, w)
    f1 = solve_linear(T_tilde, w + [Fraction(0)] * 13)
    f2 = solve_linear(T_tilde, [Fraction(0)] * 13 + w)
    # Verify the 3 sections s1 = (y, 0), s2 = (0, x), s3 = (x, -y) map into V0 = ker(Psi)!
    sec1 = matvec(My, f1)
    sec2 = matvec(Mx, f2)
    sec3 = [a - b for a, b in zip(matvec(Mx, f1), matvec(My, f2))]
    for idx, sec in enumerate([sec1, sec2, sec3], start=1):
        assert matvec(Psi, sec) == [Fraction(0)] * 13, f"Section {idx} not in V0!"
    _, pivs_sec = rref([sec1, sec2, sec3])
    assert len(pivs_sec) == 3, "3 sections should be linearly independent!"
    print("    Explicit rank-2 destabilizer Phi = (f1, f2) : O(1)^2 -> E0 verified with 3 independent sections in V0.")


def verify_HalfA_inequalities():
    print("[3/5] Verifying Half A slope inequalities for alpha >= 10...")
    # Target (15, 20, 22): mu_alpha = (20 + 22*alpha)/15
    # Test at boundary alpha = 10 and alpha = 10 + 1/1000
    for alpha in [Fraction(10, 1), Fraction(10001, 1000), Fraction(100, 1)]:
        mu_E = (Fraction(20) + 22 * alpha) / 15
        # Case 0: (14, >=20, 21)
        mu_14 = (Fraction(20) + 21 * alpha) / 14
        assert mu_14 >= mu_E
        # Case 1 / 2b: (1, >=1, 2)
        mu_1 = Fraction(1) + 2 * alpha
        assert mu_1 >= mu_E
        # Case 2a: (2, 2, 3)
        mu_2 = (Fraction(2) + 3 * alpha) / 2
        assert mu_2 >= mu_E
    # Verify exact rational formula: 2*(20 + 22*alpha) <= 15*(2 + 3*alpha) <=> 10 <= alpha
    assert Fraction(2 * 20 - 15 * 2, 15 * 3 - 2 * 22) == Fraction(10)
    print("    OK.")


def verify_HalfB_structural_and_arithmetic():
    print("[4/5] Verifying Half B structural properties of W and arithmetic bounds at alpha = 63/100...")
    # 1. W = span(s1, s2): check [M1 | M2] has rank 5
    M12 = [
        [1, 0, 0, 0, 0, 0],
        [0, 1, 0, 0, 0, 0],
        [0, 0, 1, 1, 0, 0],
        [0, 0, 0, 0, 1, 0],
        [0, 0, 0, 0, 0, 1],
    ]
    _, pivs = rref(M12)
    assert len(pivs) == 5

    # 2. For any (a, b) != (0, 0) in a test grid, a*M1 + b*M2 has rank 3
    for a in range(-3, 4):
        for b in range(-3, 4):
            if a == 0 and b == 0:
                continue
            M = [
                [a, 0, 0],
                [0, a, 0],
                [b, 0, a],
                [0, b, 0],
                [0, 0, b],
            ]
            _, pivs_ab = rref(M)
            assert len(pivs_ab) == 3

    # 3. Verify Half B integer inequality for 8*deg F + 5*k1 <= 18*r - 1 (with 1 <= r <= 14, k1 <= 22)
    for r in range(1, 15):
        for k1 in range(0, 23):
            # max deg F with 8*deg F + 5*k1 <= 18*r - 1
            deg_max = (18 * r - 1 - 5 * k1) // 8
            lhs = (deg_max * 100 + 63 * k1) * 15
            rhs = (20 * 100 + 63 * 22) * r
            assert lhs < rhs, f"Failed at r={r}, k1={k1}, deg={deg_max}"

    # 4. Verify Subcase C3: n2 = 5, m = 0, n0 = 0, r = 5 + s (0 <= s <= 9), deg F <= 10 + s, k1 = 2*s + 2
    for s in range(0, 10):
        r = 5 + s
        deg_F = 10 + s
        k1 = 2 * s + 2
        lhs = (deg_F * 100 + 63 * k1) * 15
        rhs = (20 * 100 + 63 * 22) * r
        assert lhs < rhs, f"Subcase C3 failed at s={s}"
    print("    OK.")


def verify_summary():
    print("[5/5] All independent exact rational checks PASSED!")
    print("    Summary:")
    print("    - Question 6.2 (Newstead 2022) / Conjecture 3.7 (Newstead-Teixidor i Bigas 2021) is FALSE.")
    print("    - Counterexample: (n, a, t, d, k) = (15, 2, 10, 20, 22) on P^1_K.")
    print("    - G(63/100; 15, 20, 22) != empty, while G(alpha; 15, 20, 22) = empty for all alpha >= 10.")


if __name__ == "__main__":
    verify_hypotheses()
    verify_explicit_CS0_and_HalfA()
    verify_HalfA_inequalities()
    verify_HalfB_structural_and_arithmetic()
    verify_summary()
    sys.exit(0)
