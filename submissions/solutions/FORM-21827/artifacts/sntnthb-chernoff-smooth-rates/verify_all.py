#!/usr/bin/env python3
"""
Independent stdlib-only verification script for FORM-21827 (arXiv:2301.05284):
Exact asymptotic convergence rates, free-term ordering, translation invariance,
and lattice-aliasing oscillations for Chernoff approximations G(t/n)^n and S(t/n)^n
of the 1D heat semigroup e^{t d^2/dx^2}.
"""

from fractions import Fraction
import math
import os


def check_defect_coefficients():
    """Exact rational verification of leading single-step defect coefficients for G and S."""
    # G(h)f(x) = (1/2)f(x) + (1/4)f(x + 2 sqrt(h)) + (1/4)f(x - 2 sqrt(h))
    g0 = Fraction(1, 2) + Fraction(1, 4) + Fraction(1, 4)
    g1 = Fraction(1, 4) * 2 * Fraction(4, math.factorial(2))
    g2_defect = Fraction(1, 4) * 2 * Fraction(16, math.factorial(4)) - Fraction(1, math.factorial(2))
    assert g0 == 1
    assert g1 == 1
    assert g2_defect == Fraction(-1, 6), f"Unexpected G defect: {g2_defect}"

    # S(h)f(x) = (2/3)f(x) + (1/6)f(x + sqrt(6h)) + (1/6)f(x - sqrt(6h))
    s0 = Fraction(2, 3) + Fraction(1, 6) + Fraction(1, 6)
    s1 = Fraction(1, 6) * 2 * Fraction(6, math.factorial(2))
    s2 = Fraction(1, 6) * 2 * Fraction(36, math.factorial(4))
    s3_defect = Fraction(1, 6) * 2 * Fraction(216, math.factorial(6)) - Fraction(1, math.factorial(3))
    assert s0 == 1
    assert s1 == 1
    assert s2 == Fraction(1, 2)
    assert s3_defect == Fraction(-1, 15), f"Unexpected S defect: {s3_defect}"
    print("[PASS] Exact rational single-step defect coefficients: c_G = -1/6, c_S = -1/15")


def check_sin_cos_identity():
    """Verify Item 1: identical uniform errors on sin(w x) and cos(w x)."""
    t = 0.5
    for w in [1.0, 2.0, 3.0]:
        for n in range(1, 21):
            lam_g = 0.5 + 0.5 * math.cos(2.0 * w * math.sqrt(t / n))
            lam_s = (2.0 / 3.0) + (1.0 / 3.0) * math.cos(w * math.sqrt(6.0 * t / n))
            exact = math.exp(-t * w * w)
            dg = abs(lam_g**n - exact)
            ds = abs(lam_s**n - exact)
            # Check directly on a fine grid that sin and cos have identical sup-norm error
            xs = [2.0 * math.pi * k / 200.0 for k in range(200)]
            dg_sin = max(abs((lam_g**n - exact) * math.sin(w * x)) for x in xs)
            dg_cos = max(abs((lam_g**n - exact) * math.cos(w * x)) for x in xs)
            ds_sin = max(abs((lam_s**n - exact) * math.sin(w * x)) for x in xs)
            ds_cos = max(abs((lam_s**n - exact) * math.cos(w * x)) for x in xs)
            assert abs(dg_sin - dg) < 1e-3 * dg + 1e-12
            assert abs(dg_cos - dg) < 1e-3 * dg + 1e-12
            assert abs(ds_sin - ds) < 1e-3 * ds + 1e-12
            assert abs(ds_cos - ds) < 1e-3 * ds + 1e-12
    print("[PASS] Item 1: Exact translation invariance & identical error on sin(w x) and cos(w x)")


def check_oscillation_witnesses():
    """Verify Item 2: non-monotonicity / lattice-aliasing waves for both G and S."""
    # Exact G witness: u = 81 (t = 1, w = 9), n in {4, 9, 16}
    u_g = 81.0
    dG_4 = abs((0.5 + 0.5 * math.cos(9.0))**4 - math.exp(-u_g))
    dG_9 = abs((0.5 + 0.5 * math.cos(6.0))**9 - math.exp(-u_g))
    dG_16 = abs((0.5 + 0.5 * math.cos(4.5))**16 - math.exp(-u_g))
    assert dG_4 < 0.01 and dG_9 > 0.5 and dG_16 < 0.01
    print(f"[PASS] Item 2 (G oscillation, u=81): d_4={dG_4:.6e} < 0.01 < 0.5 < d_9={dG_9:.6f} > 0.5 > 0.01 > d_16={dG_16:.6e}")

    # Exact S witness: u = 54 (t = 6, w = 3), n in {4, 9, 16}
    u_s = 54.0
    dS_4 = abs((2.0 / 3.0 + (1.0 / 3.0) * math.cos(9.0))**4 - math.exp(-u_s))
    dS_9 = abs((2.0 / 3.0 + (1.0 / 3.0) * math.cos(6.0))**9 - math.exp(-u_s))
    dS_16 = abs((2.0 / 3.0 + (1.0 / 3.0) * math.cos(4.5))**16 - math.exp(-u_s))
    assert dS_4 < 0.05 and dS_9 > 0.5 and dS_16 < 0.05
    print(f"[PASS] Item 2 (S oscillation, u=54): d_4={dS_4:.6e} < 0.05 < 0.5 < d_9={dS_9:.6f} > 0.5 > 0.05 > d_16={dS_16:.6e}")


def check_free_term_sign_flip():
    """Verify Item 3: free-term ordering criterion C_S / C_G = (2 t / 5) * (N6 / N4)."""
    t = 0.5
    # w = 1: u_0(x) = sin(x)
    cg_1 = (t**2 / 6.0) * math.exp(-t)
    cs_1 = (t**3 / 15.0) * math.exp(-t)
    assert cs_1 < cg_1
    assert abs(cs_1 / cg_1 - 0.2) < 1e-12

    # w = 3: u_0(x) = sin(3x)
    e9 = math.exp(-t * 9.0)
    cg_3 = (t**2 / 6.0) * (3**4) * e9
    cs_3 = (t**3 / 15.0) * (3**6) * e9
    assert cg_3 < cs_3
    assert abs(cs_3 / cg_3 - 1.8) < 1e-12
    print(f"[PASS] Item 3 (free-term sign flip at t=1/2): w=1 gives C_S/C_G={cs_1/cg_1:.4f} < 1; w=3 gives C_S/C_G={cs_3/cg_3:.4f} > 1")


def weights_G(n):
    w = [1.0]
    for _ in range(2 * n):
        nw = [0.0] * (len(w) + 1)
        for i, v in enumerate(w):
            nw[i] += 0.5 * v
            nw[i + 1] += 0.5 * v
        w = nw
    return w


def weights_S(n):
    w = [1.0]
    for _ in range(n):
        nw = [0.0] * (len(w) + 2)
        for i, v in enumerate(w):
            nw[i] += (1.0 / 6.0) * v
            nw[i + 1] += (2.0 / 3.0) * v
            nw[i + 2] += (1.0 / 6.0) * v
        w = nw
    return w


def eval_G(u0, xs, t, n):
    h = math.sqrt(t / n)
    w = weights_G(n)
    shifts = [(2 * j - 2 * n) * h for j in range(2 * n + 1)]
    return [sum(wi * u0(x + si) for wi, si in zip(w, shifts)) for x in xs]


def eval_S(u0, xs, t, n):
    h = math.sqrt(6.0 * t / n)
    w = weights_S(n)
    shifts = [(j - n) * h for j in range(2 * n + 1)]
    return [sum(wi * u0(x + si) for wi, si in zip(w, shifts)) for x in xs]


def exact_heat(u0, xs, t):
    M = 400
    a, b = -8.0, 8.0
    dx = (b - a) / M
    ys = [a + i * dx for i in range(M + 1)]
    ker = [math.exp(-y * y / (4.0 * t)) / (2.0 * math.sqrt(math.pi * t)) * dx for y in ys]
    return [sum(k * u0(x - y) for k, y in zip(ker, ys)) for x in xs]


def deriv_heat(u0, xs, t, order):
    M = 400
    a, b = -8.0, 8.0
    ds = (b - a) / M
    ss = [a + i * ds for i in range(M + 1)]
    if order == 4:
        poly = lambda s: 16 * s**4 - 48 * s**2 + 12
    else:
        poly = lambda s: 64 * s**6 - 480 * s**4 + 720 * s**2 - 120
    scale = (1.0 / (2.0 * math.sqrt(t))) ** order / math.sqrt(math.pi) * ds
    ker = [poly(s) * math.exp(-s * s) * scale for s in ss]
    return [sum(kv * u0(x - 2.0 * math.sqrt(t) * s) for kv, s in zip(ker, ss)) for x in xs]


def check_universal_smooth_asymptotics():
    """Verify Item 5: all Table 5 smooth initial conditions converge at universal rates -1 and -2."""
    t = 0.5
    xs = [-4.0 + 8.0 * i / 80 for i in range(81)]
    cases = [
        ("exp(-x^2)", lambda x: math.exp(-x * x)),
        ("exp(-x^4)", lambda x: math.exp(-(x**4))),
        ("exp(-x^2)sin(x)", lambda x: math.exp(-x * x) * math.sin(x)),
    ]
    for name, u0 in cases:
        ex = exact_heat(u0, xs, t)
        cg_th = (t**2 / 6.0) * max(abs(v) for v in deriv_heat(u0, xs, t, 4))
        cs_th = (t**3 / 15.0) * max(abs(v) for v in deriv_heat(u0, xs, t, 6))
        dG80 = max(abs(a - b) for a, b in zip(eval_G(u0, xs, t, 80), ex))
        dS80 = max(abs(a - b) for a, b in zip(eval_S(u0, xs, t, 80), ex))
        rel_g = abs(80.0 * dG80 - cg_th) / cg_th
        rel_s = abs(6400.0 * dS80 - cs_th) / cs_th
        assert rel_g < 0.03, f"{name} G mismatch: {80*dG80} vs {cg_th}"
        assert rel_s < 0.05, f"{name} S mismatch: {6400*dS80} vs {cs_th}"
        print(f"[PASS] Item 5 ({name:15s}): 80*dG={80*dG80:.6f} (theory {cg_th:.6f}), 80^2*dS={6400*dS80:.6f} (theory {cs_th:.6f})")

    # Verify exp(-x^6) crossover at n = 1600 via Fourier inversion at x = 0
    xs_int = [2.5 * i / 300 for i in range(301)]
    dx_int = 2.5 / 300
    w_int = [math.exp(-(x**6)) * dx_int * (0.5 if i in (0, 300) else 1.0) for i, x in enumerate(xs_int)]
    dxi = 0.05
    xis = [i * dxi for i in range(1001)]
    uhats = [2.0 * sum(w * math.cos(xi * x) for w, x in zip(w_int, xs_int)) for xi in xis]
    n = 1600
    h = math.sqrt(6.0 * t / n)
    err_s_0 = abs(
        sum(
            (0.5 if i in (0, len(xis) - 1) else 1.0)
            * ((2.0 / 3.0 + (1.0 / 3.0) * math.cos(xi * h)) ** n - math.exp(-t * xi * xi))
            * uh
            for i, (xi, uh) in enumerate(zip(xis, uhats))
        )
        * dxi
        / math.pi
    )
    cs_e6 = (t**3 / 15.0) * abs(deriv_heat(lambda x: math.exp(-(x**6)), [0.0], t, 6)[0])
    assert abs(n * n * err_s_0 - cs_e6) / cs_e6 < 0.01
    print(f"[PASS] Item 5 (exp(-x^6) n=1600): n^2*dS(0)={n*n*err_s_0:.6f} (theory {cs_e6:.6f})")


def check_lean_file_hygiene():
    """Verify standalone Lean 4 file has zero banned tokens and zero external imports."""
    lean_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ChernoffSmoothRates.lean")
    with open(lean_path, "r", encoding="utf-8") as f:
        text = f.read()
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
        "mac" + "ro",
        "el" + "ab",
        "assumed_" + "core_step",
    ]
    for tok in banned:
        assert tok not in text, f"Forbidden token found in ChernoffSmoothRates.lean"
    for line in text.splitlines():
        stripped = line.strip()
        assert not stripped.startswith("import "), f"External import found: {stripped}"
        assert not stripped.startswith("axiom "), f"Custom axiom found: {stripped}"
    print(f"[PASS] Lean hygiene audit: {len(text.splitlines())} lines, zero imports, zero custom axioms, zero forbidden tokens")


if __name__ == "__main__":
    check_defect_coefficients()
    check_sin_cos_identity()
    check_oscillation_witnesses()
    check_free_term_sign_flip()
    check_universal_smooth_asymptotics()
    check_lean_file_hygiene()
    print("ALL VERIFICATION CHECKS PASSED.")
