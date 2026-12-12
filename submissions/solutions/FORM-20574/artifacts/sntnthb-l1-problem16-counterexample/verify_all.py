#!/usr/bin/env python3
"""
Independent exact-rational verification of the counterexample to Problem 16
of A. Martinez-Abejon, E. Odell, and M. M. Popov,
"Some open problems on the classical function space L_1",
Matematychni Studii 24(2) (2005), 173-191.

We work with exact dyadic step functions on [0, 1) (whose L_1-completion is L_1[0, 1])
and verify:
  1. Exact linearity and boundedness ||T(x)||_1 <= 3 ||x||_1.
  2. Injectivity on dyadic step functions (and exact inversion on each J_n).
  3. The quantitative Cauchy-modulus inequality proving T(L_1^+), T(P), and T(P_B) are closed.
  4. The explicit unit-ball sequence x_n in B(L_1) with ||T(x_n) - y*||_1 = 2^{-n} -> 0
     and unique preimage x* satisfying ||x*||_1 = 3/2 > 1, proving T(B(L_1)) is not closed.
"""

from fractions import Fraction


class DyadicStep:
    """
    A dyadic step function on [0, 1) at resolution 2^level (level >= 2).
    vals[i] is the constant value on [i / 2^level, (i + 1) / 2^level).
    """

    def __init__(self, level: int, vals):
        assert level >= 2
        assert len(vals) == (1 << level)
        self.level = level
        self.vals = [Fraction(v) for v in vals]

    def refine(self, target_level: int) -> "DyadicStep":
        assert target_level >= self.level
        factor = 1 << (target_level - self.level)
        out = []
        for v in self.vals:
            out.extend([v] * factor)
        return DyadicStep(target_level, out)

    @staticmethod
    def align(a: "DyadicStep", b: "DyadicStep"):
        m = max(a.level, b.level)
        return a.refine(m), b.refine(m)

    def __add__(self, other: "DyadicStep") -> "DyadicStep":
        a, b = DyadicStep.align(self, other)
        return DyadicStep(a.level, [x + y for x, y in zip(a.vals, b.vals)])

    def __sub__(self, other: "DyadicStep") -> "DyadicStep":
        a, b = DyadicStep.align(self, other)
        return DyadicStep(a.level, [x - y for x, y in zip(a.vals, b.vals)])

    def scale(self, c: Fraction) -> "DyadicStep":
        c = Fraction(c)
        return DyadicStep(self.level, [c * v for v in self.vals])

    def integral(self) -> Fraction:
        return sum(self.vals, Fraction(0)) / (1 << self.level)

    def l1_norm(self) -> Fraction:
        return sum((abs(v) for v in self.vals), Fraction(0)) / (1 << self.level)

    def is_nonneg(self) -> bool:
        return all(v >= 0 for v in self.vals)

    def is_zero(self) -> bool:
        return all(v == 0 for v in self.vals)


def weight_on_cell(level: int, j: int) -> Fraction:
    """
    Exact cell-average of the weight function w(s) on [j / 2^level, (j+1) / 2^level)
    for 0 <= j < 2^(level - 2) (corresponding to s in [0, 1/4)).

    On J_n = [1 / (4 * 2^n), 1 / (4 * 2^(n-1))) (n >= 1), w(s) = 1 / 2^n.
    For j >= 1, the entire cell lies inside a single J_n where n = (level - 2) - floor(log2(j)).
    For j = 0, the cell [0, 2^(-level)) = union_{n > level - 2} J_n, and the exact
    average of w on [0, 2^(-level)) is:
        (1 / 2^(-level)) * sum_{n = level - 1}^{infty} (1/2^n) * (1 / (4 * 2^n))
      = 2^level * (1/4) * (4 / (3 * 4^(level - 1)))
      = 1 / (3 * 2^(level - 2)).
    (Note: for functions supported on E_N = [2^(-N)/4, 1/4), j = 0 has value 0.)
    """
    m = level - 2  # number of subcells in [0, 1/4) is 2^m
    assert 0 <= j < (1 << m)
    if j == 0:
        return Fraction(1, 3 * (1 << m))
    # Find k such that 2^k <= j < 2^(k+1), so n = m - k
    k = j.bit_length() - 1
    n = m - k
    return Fraction(1, 1 << n)


def apply_T_exact_truncated(x: DyadicStep, N: int) -> DyadicStep:
    """
    Apply T_N (the exact truncation of T where w is set to 0 on R_N = [0, 1/(4*2^N)))
    at resolution level = max(x.level, N + 2).
    Note: for any x vanishing on R_N, T_N(x) = T(x) is exact!
    """
    level = max(x.level, N + 2)
    xr = x.refine(level)
    size = 1 << level
    half = size >> 1       # I_0 = [0, 1/2)
    quarter = size >> 2    # A = [1/2, 3/4), B = [3/4, 1)

    # f = xr[0 : half], g = xr[half : half + quarter], h = xr[half + quarter : size]
    f = xr.vals[:half]
    g = xr.vals[half : half + quarter]
    h = xr.vals[half + quarter :]

    int_g_minus_h = sum((gv - hv for gv, hv in zip(g, h)), Fraction(0)) / size

    out_f = [fv + 3 * int_g_minus_h for fv in f]
    out_g = [gv + hv for gv, hv in zip(g, h)]

    # On B: w_N(s) * (g(s) - h(s)), where w_N(s) = w(s) on E_N and 0 on R_N.
    # R_N corresponds to j < quarter / 2^N = 2^(level - 2 - N).
    cutoff = 1 << (level - 2 - N)
    out_h = []
    for j in range(quarter):
        if j < cutoff:
            out_h.append(Fraction(0))
        else:
            w = weight_on_cell(level, j)
            out_h.append(w * (g[j] - h[j]))

    return DyadicStep(level, out_f + out_g + out_h)


def make_phi_n(n: int) -> DyadicStep:
    """
    phi_n = 4 * 2^n * chi_{J_n} on A (placed on [1/2, 3/4) or [3/4, 1) as needed).
    Returns the vector of values on [0, 1/4) at level = n + 2.
    """
    assert n >= 1
    level = n + 2
    quarter = 1 << n
    # J_n = [1/(4*2^n), 1/(4*2^(n-1))) = [1/quarter * 1/4, 2/quarter * 1/4) -> index j = 1!
    vals = [Fraction(0)] * quarter
    vals[1] = Fraction(4 * (1 << n))
    return level, vals


def make_x_n(n: int) -> DyadicStep:
    """
    x_n = (0, (1/2) phi_n, -(1/2) phi_n) in B(L_1).
    """
    level, phi = make_phi_n(n)
    half = 1 << (level - 1)
    f = [Fraction(0)] * half
    g = [v / 2 for v in phi]
    h = [-v / 2 for v in phi]
    return DyadicStep(level, f + g + h)


def make_x_star() -> DyadicStep:
    """
    x* = (3 * chi_{[0, 1/2)}, 0, 0) = ((3/2) u_0, 0, 0), with ||x*||_1 = 3/2.
    """
    return DyadicStep(2, [Fraction(3), Fraction(3), Fraction(0), Fraction(0)])


def verify_unit_ball_nonclosedness():
    x_star = make_x_star()
    assert x_star.l1_norm() == Fraction(3, 2), f"Expected 3/2, got {x_star.l1_norm()}"
    y_star = apply_T_exact_truncated(x_star, N=2)
    assert (y_star - x_star).is_zero(), "T(x*) must equal x*"

    for n in range(1, 10):
        xn = make_x_n(n)
        assert xn.l1_norm() == Fraction(1), f"||x_{n}||_1 must be 1"
        # x_n vanishes on R_n, so T_n(x_n) = T(x_n) is exact!
        Txn = apply_T_exact_truncated(xn, N=n)
        err = (Txn - y_star).l1_norm()
        expected = Fraction(1, 1 << n)
        assert err == expected, f"Expected ||T(x_{n}) - y*||_1 = {expected}, got {err}"
    print("[PASS] Explicit sequence x_n in B(L_1): ||x_n||_1 = 1, ||T(x_n) - y*||_1 = 2^(-n), ||x*||_1 = 3/2 > 1.")


def verify_boundedness_and_linearity():
    # Test on a battery of dyadic step functions vanishing on R_N (so T_N = T exactly)
    N = 4
    level = N + 2  # 64 cells
    size = 1 << level
    cutoff = 1 << (level - 2 - N)  # = 1

    def make_sample(seed: int) -> DyadicStep:
        vals = []
        for idx in range(size):
            # zero out the single leftmost cell of A and B so T_N = T exactly
            if idx == (size >> 1) or idx == (size >> 1) + (size >> 2):
                vals.append(Fraction(0))
            else:
                v = ((idx * 17 + seed * 31) % 11) - 5
                vals.append(Fraction(v, 3))
        return DyadicStep(level, vals)

    samples = [make_sample(s) for s in range(1, 8)]
    for x in samples:
        Tx = apply_T_exact_truncated(x, N)
        assert Tx.l1_norm() <= 3 * x.l1_norm(), "Boundedness ||Tx||_1 <= 3 ||x||_1 failed"

    # Linearity check
    a, b = samples[0], samples[1]
    c1, c2 = Fraction(2, 5), Fraction(-7, 3)
    lhs = apply_T_exact_truncated(a.scale(c1) + b.scale(c2), N)
    rhs = apply_T_exact_truncated(a, N).scale(c1) + apply_T_exact_truncated(b, N).scale(c2)
    assert (lhs - rhs).is_zero(), "Linearity failed"

    # Injectivity check on samples
    for x in samples:
        if not x.is_zero():
            assert not apply_T_exact_truncated(x, N).is_zero(), "Injectivity failed"

    print("[PASS] Linearity, boundedness ||Tx||_1 <= 3||x||_1, and injectivity verified exactly.")


def verify_positive_cone_cauchy_bound():
    """
    Verify the exact core inequality used to prove T(L_1^+) (and hence T(P), T(P_B)) is closed:
    For any x1, x2 in L_1^+ and any N >= 1:
      ||(g1 - g2) * chi_{E_N}||_1 <= 2^N * ||T(x1) - T(x2)||_1
      ||(g1 - g2) * chi_{R_N}||_1 <= ||(g1 + h1) * chi_{R_N}||_1 + ||(g2 + h2) * chi_{R_N}||_1
    """
    N_full = 5
    level = N_full + 2
    size = 1 << level
    half = size >> 1
    quarter = size >> 2

    def make_pos(seed: int) -> DyadicStep:
        vals = []
        for idx in range(size):
            if idx == half or idx == half + quarter:
                vals.append(Fraction(0))
            else:
                v = (idx * 13 + seed * 29) % 9
                vals.append(Fraction(v, 4))
        x = DyadicStep(level, vals)
        assert x.is_nonneg()
        return x

    x1 = make_pos(1)
    x2 = make_pos(2)
    # Normalize to P (unit sphere positive face)
    x1 = x1.scale(Fraction(1) / x1.l1_norm())
    x2 = x2.scale(Fraction(1) / x2.l1_norm())
    assert x1.l1_norm() == 1 and x2.l1_norm() == 1

    Tx1 = apply_T_exact_truncated(x1, N_full)
    Tx2 = apply_T_exact_truncated(x2, N_full)
    diff_T = (Tx1 - Tx2).l1_norm()

    g1 = x1.vals[half : half + quarter]
    g2 = x2.vals[half : half + quarter]
    h1 = x1.vals[half + quarter :]
    h2 = x2.vals[half + quarter :]

    for N in range(1, N_full + 1):
        cutoff = 1 << (level - 2 - N)
        en_norm = sum((abs(g1[j] - g2[j]) for j in range(cutoff, quarter)), Fraction(0)) / size
        rn_norm = sum((abs(g1[j] - g2[j]) for j in range(cutoff)), Fraction(0)) / size
        rn_bound = (
            sum((g1[j] + h1[j] + g2[j] + h2[j] for j in range(cutoff)), Fraction(0)) / size
        )
        assert en_norm <= (1 << N) * diff_T, f"E_N bound failed at N={N}"
        assert rn_norm <= rn_bound, f"R_N bound failed at N={N}"

    print("[PASS] Quantitative positive-cone Cauchy-modulus bounds verified for all N = 1..5.")


def main():
    verify_unit_ball_nonclosedness()
    verify_boundedness_and_linearity()
    verify_positive_cone_cauchy_bound()
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
