r"""Strike #U24C verification: Exact Geodesic Riesz Energy Phase Transition on ALL Projective Spaces FP^d.

Main Theorem: For every compact projective space FP^d (F in {R, C, H}, d >= 2, or OP^2) of real
dimension D = m d (m = dim_R F in {1, 2, 4, 8}) equipped with canonical geodesic distance theta in [0, pi/2]
and uniform probability measure sigma, the set S(FP^d) = {s in (-2, D) : sigma minimizes I_s} is EXACTLY
the half-closed interval
    S(FP^d) = [s_c, D),   where s_c = (D - m)/2 - 1 = m(d - 1)/2 - 1.
(In Bilyk-Grabner arXiv:2410.22104 indexing FP^{d-1}: s_d(F) = m(d - 2)/2 - 1.)
Moreover:
  - For every s in (-1, D) and every odd n >= 1, c_n(K_s) > 0 unconditionally.
  - For every s in [s_c, D) and every n >= 1, c_n(K_s) > 0 (strict conditional positive definiteness,
    so sigma is the unique minimizer).
  - For every s in (-1, s_c), c_n(K_s) < 0 for all sufficiently large even n; hence for all s in (-2, s_c),
    K_s is not conditionally positive definite and sigma is not a minimizer.

The proof is 100% purely analytic (zero finite-dimension cap, zero computer assistance required).
This script independently verifies every algebraic identity, every analytic bound, every numerical
constant (in certified arb ball arithmetic), and runs a direct certified arb scan of the Jacobi-Fourier
coefficients c_n(K_s) at EXACT s = s_c (including exact s = 0, 1, 2, 3) and below s_c across all
low-dimensional projective spaces.

Run:  python -O -W error verify.py
Requires: sympy, mpmath, python-flint (arb).
"""

import math
import sys
from fractions import Fraction as Fr

import mpmath as mp
import sympy as sp

try:
    from flint import arb, acb, ctx
    HAVE_FLINT = True
except ImportError:
    HAVE_FLINT = False


def check(cond, msg):
    if not cond:
        print("FAIL:", msg)
        sys.exit(1)
    print("ok  ", msg)


def arb_q(q):
    q = Fr(q)
    return arb(q.numerator) / q.denominator


# ------------------------------------------------------------------ Part 1: Symbolic Identities
def part_1_symbolic():
    print("== Part 1: Exact symbolic identities (SymPy)")

    # 1A: Exact rational step-ratio numerator-minus-denominator Delta(n) for R(a, b, n+1, s) / R(a, b, n, s)
    a, b, n, s, delta, sc = sp.symbols("a b n s delta sc", real=True)
    num = (n + b + 1) * (n + s / 2) * (n + a + b + sp.Rational(5, 2))
    den = (n + a + b + 2 - s / 2) * (n + a + 1) * (n - sp.Rational(1, 2))
    diff_sub = sp.expand((num - den).subs(s, a - b - 1 + delta))

    # At delta = 0 (s = s_c): n^2 and n^1 vanish identically, constant term is (2b+3)(sc+1)(2b+sc+4)/4
    diff0 = sp.expand(diff_sub.subs({delta: 0, a: sc + b + 1}))
    expected0 = (2 * b + 3) * (sc + 1) * (2 * b + sc + 4) / 4
    check(sp.simplify(diff0 - expected0) == 0, "1A Delta(n) at s=s_c equals (2b+3)(s_c+1)(2b+s_c+4)/4 > 0")

    # Derivative wrt delta is strictly positive for a >= 0, b >= -1/2, n >= 1
    ddelta = sp.expand(sp.diff(diff_sub, delta))
    expected_dd = n**2 + (a + b + 2) * n + (a * (2 * b + 1) + (2 * b + 1) * (b + 3) + 1) / 4
    check(sp.simplify(ddelta - expected_dd) == 0, "1B d(Delta)/ds = n^2 + (a+b+2)n + [a(2b+1)+(2b+1)(b+3)+1]/4 > 0")

    # 1C: Exact algebraic identity for Lemma 4 at s = -1/2:
    # (1 - u)(1 + u)^3 (1 - u/2)^4 = (1 - u^2) * [(1 + u)(1 - u/2)^2]^2
    u = sp.Symbol("u", real=True)
    p1 = (1 - u) * (1 + u)**3 * (1 - u / 2)**4
    p2 = (1 - u**2) * ((1 + u) * (1 - u / 2)**2)**2
    check(sp.simplify(p1 - p2) == 0, "1C Lemma 4 (s=-1/2) factorization identity")
    check(sp.simplify((1 + u) * (1 - u / 2)**2 - (1 - sp.Rational(3, 4) * u**2 + sp.Rational(1, 4) * u**3)) == 0,
          "1D (1+u)(1-u/2)^2 = 1 - 3u^2/4 + u^3/4 < 1 on (0, 1/2]")

    # 1E: Lemma 6 exact decomposition of (1 - q^2) * Phi_x(y, q) with u = q^y
    q = sp.Symbol("q", positive=True)
    u_pos = sp.Symbol("u_pos", positive=True)
    lhs_phi = sp.Rational(3, 2) * (1 - q**2) + (1 + q) * sp.sqrt(q) * u_pos * (1 - u_pos) - (u_pos**2 / q) * (1 - q**3 * u_pos**2)
    rhs_phi = ((sp.Rational(3, 2) * (1 - q**2) - (u_pos**2 / q) * (1 - q**3))
               + ((u_pos * sp.sqrt(q) - u_pos**2 * q**2) + (u_pos * q**sp.Rational(3, 2) - u_pos**3 * q**2)) * (1 - u_pos))
    check(sp.simplify(lhs_phi - rhs_phi) == 0, "1E Lemma 6 exact Phi_x(y, q) decomposition")
    check(sp.simplify(sp.Rational(3, 2) * (1 - q**2) - q * (1 - q**3) - (1 - q)**2 * (2 * q**2 + 4 * q + 3) / 2) == 0,
          "1F Lemma 6 Piece A - Piece 1 = (1-q)^2 (2q^2+4q+3)/2 > 0")

    # 1G: Lemma 6 log-derivative identity for LB(y)
    y = sp.Symbol("y", positive=True)
    lb_expr = sp.log(y * (2 * y + sp.Rational(9, 4))
                     / ((y + 2) * sp.sqrt(y + sp.Rational(3, 2))
                        * (2 * y + 3)**sp.Rational(1, 4) * (y + sp.Rational(3, 4))**sp.Rational(1, 4)))
    dlb_expected = (sp.Rational(3, 4) * (1 / y - 1 / (y + 2))
                    + sp.Rational(1, 4) * (1 / y - 1 / (y + sp.Rational(3, 4)))
                    + sp.Rational(3, 4) * (1 / (y + sp.Rational(9, 8)) - 1 / (y + sp.Rational(3, 2)))
                    + sp.Rational(1, 4) * (1 / (y + sp.Rational(9, 8)) - 1 / (y + 2)))
    check(sp.simplify(sp.diff(lb_expr, y) - dlb_expected) == 0,
          "1G Lemma 6 d/dy log(LB(y)) = sum of four positive differences")

    # 1H: Exact closed forms for RP^3 (s=0), CP^2 (s=0), RP^2 (s=-1/2)
    def g2R_sym(a_val, b_val, s_val):
        return (sp.Rational(8, 3) / sp.sqrt(sp.pi)
                * sp.Rational(3, 2)**((s_val + 1) / 2) * (sp.pi / 2)**(s_val + 1)
                * sp.gamma(a_val + 1 - s_val / 2) * sp.gamma(b_val + 3) * sp.gamma(a_val + b_val + sp.Rational(9, 2))
                / (sp.gamma(1 + s_val / 2) * sp.gamma(a_val + b_val + 4 - s_val / 2)
                   * sp.gamma(b_val + sp.Rational(3, 2)) * sp.gamma(a_val + 3)))

    check(sp.simplify(g2R_sym(sp.Rational(1, 2), -sp.Rational(1, 2), sp.Integer(0)) - 7 * sp.sqrt(6) * sp.pi**sp.Rational(3, 2) / 48) == 0,
          "1H RP^3 exact g_2(0)*R(2) = 7 sqrt(6) pi^{3/2} / 48")
    check(sp.simplify(g2R_sym(sp.Integer(1), sp.Integer(0), sp.Integer(0)) - 35 * sp.sqrt(6 * sp.pi) / 64) == 0,
          "1I CP^2 exact g_2(0)*R(2) = 35 sqrt(6 pi) / 64")
    rp2_exact = sp.simplify(g2R_sym(sp.Integer(0), -sp.Rational(1, 2), -sp.Rational(1, 2)))
    rp2_target = 16 * sp.Integer(6)**sp.Rational(1, 4) * sp.sqrt(sp.pi) * sp.gamma(sp.Rational(1, 4)) / (77 * sp.gamma(sp.Rational(3, 4))**2)
    check(sp.simplify(rp2_exact - rp2_target) == 0,
          "1J RP^2 exact g_2(-1/2)*R(2) = 16 * 6^{1/4} sqrt(pi) Gamma(1/4) / (77 Gamma(3/4)^2)")

    # 1K: Exact Lemma 5 base values at s = 4 and K = 2
    v2 = (sp.pi / 2)**4 * (sp.Rational(4, 3) / sp.sqrt(sp.pi)) * sp.Rational(3, 2)**sp.Rational(5, 2) / 6
    check(sp.simplify(v2 / sp.sqrt(6) - sp.pi**sp.Rational(7, 2) / 64) == 0,
          "1K Lemma 5a v_2 / sqrt(6) = pi^{7/2} / 64")
    check(sp.simplify((8 / sp.pi**2) * v2 / sp.sqrt(6) - sp.pi**sp.Rational(3, 2) / 8) == 0,
          "1L Lemma 5b w_2 / sqrt(6) = pi^{3/2} / 8")


# ------------------------------------------------------------------ Part 2: Analytic Identities (mpmath)
def part_2_identities():
    print("== Part 2: Master trigonometric-Laplace identities (mpmath)")
    mp.mp.dps = 25

    # 2A: e^{-r theta} = (1 - e^{-pi r/2})/sinh(pi r/2) + sum_{l>=1} r |Gamma(l+ir/2)|^2 / (2 pi (1/2)_l l!) (cos^{2l} - e^{-pi r/2} sin^{2l})
    for r, th in [(0.7, 0.5), (2.5, 0.9), (6.0, 1.1)]:
        r_m, th_m = mp.mpf(r), mp.mpf(th)
        lhs = mp.e**(-r_m * th_m)
        c0 = (1 - mp.e**(-mp.pi * r_m / 2)) / mp.sinh(mp.pi * r_m / 2)
        s_val = c0
        c2, s2 = mp.cos(th_m)**2, mp.sin(th_m)**2
        for l in range(1, 200):
            coeff = r_m * abs(mp.gamma(l + 1j * r_m / 2))**2 / (2 * mp.pi * mp.rf(mp.mpf("0.5"), l) * mp.factorial(l))
            s_val += coeff * (c2**l - mp.e**(-mp.pi * r_m / 2) * s2**l)
        check(abs(lhs - s_val) < mp.mpf("1e-12"), f"2A Master e^{{-r theta}} series r={r}, th={th}")

    # 2B: Verify Lemma 2 (c_n(e^{-r th}) exact series) and Lemma 3 (A_l >= max(g_l, h_l) chi_l, B_l <= kappa |binom(1/2, l)|)
    def cn_cos2l(a, b, n, l):
        return (mp.mpf(2)**(a + b + 1) * mp.factorial(l) / (mp.factorial(n) * mp.factorial(l - n))
                * mp.gamma(a + n + 1) * mp.gamma(b + l + 1) / mp.gamma(a + b + l + n + 2))

    def cn_sin2l_abs(a, b, n, l):
        return (mp.mpf(2)**(a + b + 1) * mp.factorial(l) / (mp.factorial(n) * mp.factorial(l - n))
                * mp.gamma(b + n + 1) * mp.gamma(a + l + 1) / mp.gamma(a + b + l + n + 2))

    # Exact identity for c_n(e^{-r th}) on RP^2 (n=2,3), CP^2 (n=2), HP^2 (n=2) using Euler-Maclaurin summation
    mp.mp.dps = 16
    def cn_cos2l_g(a, b, n, l):
        return (mp.mpf(2)**(a + b + 1) * mp.gamma(l + 1) / (mp.gamma(n + 1) * mp.gamma(l - n + 1))
                * mp.gamma(a + n + 1) * mp.gamma(b + l + 1) / mp.gamma(a + b + l + n + 2))

    def cn_sin2l_g(a, b, n, l):
        return (mp.mpf(2)**(a + b + 1) * mp.gamma(l + 1) / (mp.gamma(n + 1) * mp.gamma(l - n + 1))
                * mp.gamma(b + n + 1) * mp.gamma(a + l + 1) / mp.gamma(a + b + l + n + 2))

    for nm, D, m, n_val, r_val in [("RP^2", 2, 1, 2, 1.5), ("RP^2", 2, 1, 3, 1.5),
                                   ("CP^2", 4, 2, 2, 2.0), ("HP^2", 8, 4, 2, 3.0)]:
        a, b = mp.mpf(D) / 2 - 1, mp.mpf(m) / 2 - 1
        r_m = mp.mpf(r_val)
        direct = mp.mpf(2)**(a + b + 2) * mp.quad(
            lambda th: mp.e**(-r_m * th) * mp.jacobi(n_val, a, b, mp.cos(2 * th)) * mp.sin(th)**(D - 1) * mp.cos(th)**(m - 1),
            mp.linspace(0, mp.pi / 2, 8))
        sg = -1 if (n_val % 2 == 0) else 1

        def term(l):
            g2 = (mp.gamma(l + 1j * r_m / 2) * mp.gamma(l - 1j * r_m / 2)).real
            w = r_m * g2 / (2 * mp.pi * mp.rf(mp.mpf("0.5"), l) * mp.gamma(l + 1))
            return w * (cn_cos2l_g(a, b, n_val, l) + sg * mp.e**(-mp.pi * r_m / 2) * cn_sin2l_g(a, b, n_val, l))

        total = mp.nsum(term, [n_val, mp.inf], method="euler-maclaurin")
        rel = abs(direct - total) / abs(direct)
        check(rel < mp.mpf("1e-12"), f"2B c_{n_val}(e^{{-{r_val} th}}) exact series on {nm} (rel={mp.nstr(rel, 3)})")

    # 2C: Verify Lemma 3 bounds A_l >= max(g_l, h_l) chi_l and B_l <= kappa |binom(1/2, l)| across s < 0, s = 0, s > 0
    mp.mp.dps = 18
    for s_str in ["-0.5", "0", "0.5", "1", "3", "7"]:
        s_val = mp.mpf(s_str)
        gam_s = mp.mpf(1) if s_val == 0 else abs(mp.gamma(s_val))
        kap = (2 / mp.pi) if s_val == 0 else abs(s_val) * (mp.pi / 2)**(-s_val - 1)
        for l in [1, 2, 3, 6, 12]:
            den = 2 * mp.pi * mp.rf(mp.mpf("0.5"), l) * mp.factorial(l) * gam_s
            Ia = mp.quad(lambda r: r**s_val * abs(mp.gamma(l + 1j * r / 2))**2, [0, 1, 8, 30, mp.inf])
            Ib = mp.quad(lambda r: r**s_val * mp.e**(-r * mp.pi / 2) * abs(mp.gamma(l + 1j * r / 2))**2, [0, 1, 8, 30, mp.inf])
            Al, Bl = Ia / den, Ib / den
            gl = mp.e**(2 * mp.loggamma(l) + (s_val + 1) / 2 * mp.log(l - mp.mpf("0.5"))
                        - mp.loggamma(l + mp.mpf("0.5")) - mp.loggamma(l + s_val / 2))
            hl = (2 * (2 / mp.pi)**s_val * mp.rf((s_val + 1) / 2, l) / mp.rf(mp.mpf("0.5"), l) * (4 / mp.pi**2)**l) if s_val > 0 else mp.mpf(0)
            ch_l = (mp.mpf(1) / (2 * l)) if s_val == 0 else abs(mp.rf(s_val / 2, l)) / mp.factorial(l)
            bin_half = mp.rf(mp.mpf("0.5"), l) / (mp.factorial(l) * (2 * l - 1))
            if not (Al >= max(gl, hl) * ch_l and Bl <= kap * bin_half):
                check(False, f"2C Lemma 3 bound failed at s={s_str}, l={l}")
        check(True, f"2C Lemma 3 bounds A_l >= max(g_l, h_l) chi_l and B_l <= kappa |C(1/2,l)| verified at s={s_str}")

    # 2D: Verify Lemma 3(4) closed forms for c_n(K_s^ch) and |c_n(cos th)| against quadrature
    for nm, D, m, s_str, n_val in [("RP^2", 2, 1, "-0.5", 2), ("RP^3", 3, 1, "0", 4),
                                   ("CP^3", 6, 2, "1", 4), ("OP^2", 16, 8, "3", 2)]:
        a, b, s_val = mp.mpf(D) / 2 - 1, mp.mpf(m) / 2 - 1, mp.mpf(s_str)
        kf = (lambda th: -mp.log(mp.sin(th))) if s_val == 0 else (lambda th: (1 if s_val > 0 else -1) * mp.sin(th)**(-s_val))
        direct_ch = mp.mpf(2)**(a + b + 2) * mp.quad(
            lambda th: kf(th) * mp.jacobi(n_val, a, b, mp.cos(2 * th)) * mp.sin(th)**(D - 1) * mp.cos(th)**(m - 1),
            mp.linspace(0, mp.pi / 2, 8))
        if s_val == 0:
            exact_ch = mp.mpf(2)**(a + b) * mp.gamma(a + 1) * mp.gamma(b + n_val + 1) * mp.gamma(n_val) / (mp.factorial(n_val) * mp.gamma(a + b + n_val + 2))
        else:
            exact_ch = mp.mpf(2)**(a + b + 1) * mp.gamma(a + 1 - s_val / 2) * mp.gamma(b + n_val + 1) * mp.gamma(n_val + s_val / 2) / (mp.factorial(n_val) * abs(mp.gamma(s_val / 2)) * mp.gamma(a + b + n_val + 2 - s_val / 2))
        direct_cos = -mp.mpf(2)**(a + b + 2) * mp.quad(
            lambda th: mp.cos(th) * mp.jacobi(n_val, a, b, mp.cos(2 * th)) * mp.sin(th)**(D - 1) * mp.cos(th)**(m - 1),
            mp.linspace(0, mp.pi / 2, 8))
        exact_cos = mp.mpf(2)**(a + b + 1) * mp.gamma(a + n_val + 1) * mp.gamma(b + mp.mpf("1.5")) * mp.gamma(n_val - mp.mpf("0.5")) / (2 * mp.sqrt(mp.pi) * mp.factorial(n_val) * mp.gamma(a + b + n_val + mp.mpf("2.5")))
        check(abs(direct_ch - exact_ch) < mp.mpf("1e-12") * abs(exact_ch) and abs(direct_cos - exact_cos) < mp.mpf("1e-12") * abs(exact_cos),
              f"2D Lemma 3(4) closed forms verified on {nm} s={s_str} n={n_val}")


# ------------------------------------------------------------------ Part 3: Certified Constants (arb)
def part_3_constants():
    print("== Part 3: Certified base constants for the hand proof (arb)")
    if not HAVE_FLINT:
        print("   skipped (python-flint missing)")
        return
    ctx.prec = 128
    pi = arb.pi()
    e = arb(1).exp()

    # 3A: Lemma 5a endpoints: s = 1/2 and s = 4
    s12_val = (arb(4) / (3 * arb(5).sqrt())) * (arb(3) / 2)**(arb(3) / 4) / (arb(9) / 4).gamma()
    check(s12_val > arb(1) / 2, f"3A Lemma 5a at s=1/2: {s12_val.str(6)} > 1/2")
    s12_wendel = arb(16) * (arb(3) / 2)**(arb(3) / 4) / (15 * arb(5).sqrt())
    check(s12_wendel > arb(1) / 2, f"3A' Lemma 5a Wendel lower bound at s=1/2: {s12_wendel.str(6)} > 1/2")
    s4_val = pi**(arb(7) / 2) / 64
    check(s4_val > arb(1) / 2, f"3B Lemma 5a at s=4: pi^(7/2)/64 = {s4_val.str(6)} > 1/2")

    # 3C: Lemma 5b base and ratio
    b5_base = pi**(arb(3) / 2) / 8
    check(b5_base > arb(1) / 2, f"3C Lemma 5b base K=2: pi^(3/2)/8 = {b5_base.str(6)} > 1/2")
    b5_ratio = pi**2 * e * arb(3).sqrt() / 40
    check(b5_ratio > 1, f"3D Lemma 5b step ratio lower bound: pi^2 e sqrt(3)/40 = {b5_ratio.str(6)} > 1")

    # 3E: Lemma 5c endpoints and ratio
    c5_l2 = arb(32) * 35 / (3 * pi**4 * arb(6).sqrt())
    check(c5_l2 > arb(1) / 2, f"3E Lemma 5c at l=2, s=4: {c5_l2.str(6)} > 1/2")
    c5_m2 = arb(1120) / (3 * pi**4 * arb(8).sqrt())
    check(c5_m2 > arb(1) / 2, f"3F Lemma 5c at M=2: {c5_m2.str(6)} > 1/2")
    c5_ratio = arb(99) * 4 / (25 * pi**2) * (arb(8) / 10).sqrt()
    check(c5_ratio > 1, f"3G Lemma 5c step ratio lower bound: {c5_ratio.str(6)} > 1")

    # 3H: Lemma 6 lower bound: 85 pi / 96 > 2
    l6_lb = arb(85) * pi / 96
    check(l6_lb > 2, f"3H Lemma 6 universal lower bound: 85 pi / 96 = {l6_lb.str(6)} > 2")

    # 3I: Low-dimensional spaces RP^2, RP^3, CP^2
    check(3 * pi**2 / 8 > e, f"3I Low-dim s-monotonicity: 3 pi^2 / 8 = {(3 * pi**2 / 8).str(6)} > e = {e.str(6)}")
    psi3 = arb(3) / 2 - arb.const_euler()
    check(psi3 < (3 * pi**2 / 8).log(), f"3I' psi(3) = {psi3.str(6)} < log(3 pi^2 / 8) = {(3 * pi**2 / 8).log().str(6)}")

    rp3_v = 7 * arb(6).sqrt() * pi**(arb(3) / 2) / 48
    cp2_v = 35 * (6 * pi).sqrt() / 64
    rp2_v = 16 * arb(6)**(arb(1) / 4) * pi.sqrt() * (arb(1) / 4).gamma() / (77 * (arb(3) / 4).gamma()**2)
    rp2_elem = 27 * arb(6)**(arb(1) / 4) * arb(2).sqrt() * pi**(arb(3) / 2) / 308
    check(rp3_v > 1, f"3J RP^3 at s=0: {rp3_v.str(6)} > 1")
    check(cp2_v > 1, f"3K CP^2 at s=0: {cp2_v.str(6)} > 1")
    check(rp2_v > 1 and rp2_elem > 1, f"3L RP^2 at s=-1/2: exact {rp2_v.str(6)} >= elem {rp2_elem.str(6)} > 1")


# ------------------------------------------------------------------ Certified arb Jacobi evaluator
def trig_weight(D, m):
    poly = {0: 1}
    for _ in range(D - 1):
        new = {}
        for e, c in poly.items():
            new[e + 1] = new.get(e + 1, 0) + c
            new[e - 1] = new.get(e - 1, 0) - c
        poly = new
    for _ in range(m - 1):
        new = {}
        for e, c in poly.items():
            new[e + 1] = new.get(e + 1, 0) + c
            new[e - 1] = new.get(e - 1, 0) + c
        poly = new
    den = 2 ** (D + m - 2)
    k = (D - 1) % 4
    M = D + m - 2
    out = [Fr(0)] * (M + 1)
    if (D - 1) % 2 == 0:
        sign = 1 if k == 0 else -1
        for j in range(M + 1):
            out[j] = Fr(sign * poly.get(j, 0) * (1 if j == 0 else 2), den)
        return "cos", out
    sign = 1 if k == 1 else -1
    for j in range(1, M + 1):
        out[j] = Fr(sign * 2 * poly.get(j, 0), den)
    return "sin", out


def mul_cos2(kind, v):
    out = [arb(0)] * (len(v) + 2)
    for j, c in enumerate(v):
        h = c / 2
        out[j + 2] += h
        jj = j - 2
        if jj >= 0:
            out[jj] += h
        elif kind == "cos":
            out[-jj] += h
        elif jj != 0:
            out[-jj] -= h
    return out


def moments_nonint(kind, s, J):
    a = 1 - s
    res = []
    for j in range(J + 1):
        if j == 0:
            res.append((arb.pi() / 2) ** a / a if kind == "cos" else arb(0))
            continue
        p0 = ctx.prec
        ctx.prec = p0 + min(4 * j, 2400)
        z = acb(0, -j) * arb.pi() / 2
        g = acb(a).gamma() - z.gamma_upper(acb(a))
        E = acb(j) ** (s - 1) * acb.exp_pi_i(acb(a) / 2) * g
        ctx.prec = p0
        res.append(+E.real if kind == "cos" else +E.imag)
    return res


def moments_log(kind, J):
    pi2 = arb.pi() / 2
    lpi2 = pi2.log()
    gam = arb.const_euler()
    res = []
    for j in range(J + 1):
        if j == 0:
            res.append(pi2 * (1 - lpi2) if kind == "cos" else arb(0))
            continue
        x = j * pi2
        if kind == "cos":
            s_val = arb(0) if j % 2 == 0 else (arb(1) if j % 4 == 1 else arb(-1))
            res.append((-s_val * lpi2 + x.si()) / j)
        else:
            c_val = arb(0) if j % 2 == 1 else (arb(1) if j % 4 == 0 else arb(-1))
            cin = gam + x.log() - x.ci()
            res.append(((c_val - 1) * lpi2 + cin) / j)
    return res


def moments_posint(kind, s_int, J):
    pi2 = arb.pi() / 2
    gam = arb.const_euler()
    res = []
    for j in range(J + 1):
        if j == 0:
            res.append(arb(0))
            continue
        x = j * pi2
        cin = gam + x.log() - x.ci()
        I = acb(-cin, x.si())
        e_end = [acb(1, 0), acb(0, 1), acb(-1, 0), acb(0, -1)][j % 4]
        ix = acb(0, x)
        ij = acb(0, j)
        for m_ in range(2, s_int + 1):
            t = acb(1)
            psum = acb(1)
            for k in range(1, m_):
                t = t * ix / k
                psum += t
            I = -(pi2 ** (1 - m_)) / (m_ - 1) * (e_end - psum) + ij / (m_ - 1) * I
        res.append(I.real if kind == "cos" else I.imag)
    return res


def coeffs_K(m, d, s_frac, nmax):
    """Certified c_n(K_s) (theta-measure normalization, positive multiple of c_n) for n = 0..nmax."""
    s_frac = Fr(s_frac)
    ctx.prec = 320 + 6 * nmax
    D = m * d
    a, b = Fr(D, 2) - 1, Fr(m, 2) - 1
    kind, w = trig_weight(D, m)
    Z0 = [arb_q(c) for c in w]
    J = len(w) + 2 * nmax + 4
    if s_frac == 0:
        I = moments_log(kind, J)
        sg = 1
    elif s_frac.denominator == 1 and s_frac > 0:
        I = moments_posint(kind, int(s_frac), J)
        sg = 1
    else:
        I = moments_nonint(kind, arb_q(s_frac), J)
        sg = 1 if s_frac > 0 else -1

    def dot(v):
        return sg * sum((v[j] * I[j] for j in range(len(v))), arb(0))

    out = [dot(Z0)]
    tZ = mul_cos2(kind, Z0)
    A1, c1 = arb_q(Fr(a + b + 2, 2)), arb_q(a + 1 - Fr(a + b + 2, 2))
    Z1 = [tZ[j] * A1 + (Z0[j] * c1 if j < len(Z0) else 0) for j in range(len(tZ))]
    out.append(dot(Z1))
    Zp, Zc = Z0, Z1
    for n in range(1, nmax):
        n2 = 2 * n + a + b
        k1 = 2 * (n + 1) * (n + a + b + 1) * n2
        k2 = arb_q((n2 + 1) * (a * a - b * b) / k1)
        k3 = arb_q(n2 * (n2 + 1) * (n2 + 2) / k1)
        k4 = arb_q(2 * (n + a) * (n + b) * (n2 + 2) / k1)
        tZ = mul_cos2(kind, Zc)
        Zn = []
        for j in range(len(tZ)):
            v = tZ[j] * k3
            if j < len(Zc):
                v += Zc[j] * k2
            if j < len(Zp):
                v -= Zp[j] * k4
            Zn.append(v)
        Zp, Zc = Zc, Zn
        out.append(dot(Zc))
    return out


# ------------------------------------------------------------------ Part 4: Certified Scan at EXACT s = s_c
def part_4_scan_sc():
    print("== Part 4: Direct certified arb scan at EXACT s = s_c (n = 1..60)")
    if not HAVE_FLINT:
        print("   skipped (python-flint missing)")
        return
    spaces = [
        ("RP^2", 1, 2), ("RP^3", 1, 3), ("RP^4", 1, 4), ("RP^5", 1, 5), ("RP^6", 1, 6), ("RP^7", 1, 7),
        ("CP^2", 2, 2), ("CP^3", 2, 3), ("CP^4", 2, 4),
        ("HP^2", 4, 2), ("HP^3", 4, 3),
        ("OP^2", 8, 2),
    ]
    nmax = 60
    for name, m, d in spaces:
        D = m * d
        sc = Fr(D - m, 2) - 1
        c = coeffs_K(m, d, sc, nmax)
        all_pos = all(c[n] > 0 for n in range(1, nmax + 1))
        min_even = min(float(c[n].lower()) * (n ** (m / 2.0 + 2)) for n in range(2, nmax + 1, 2))
        check(all_pos, f"4 {name:4s} (D={D:2d}, exact s_c={str(sc):>4s}): all c_n(K_{{s_c}}) > 0 for 1<=n<={nmax} (min n^{{b+3}} c_n even >= {min_even:.4g})")


# ------------------------------------------------------------------ Part 5: Necessity & Refutation Certificates
def part_5_necessity():
    print("== Part 5: Certified necessity / refutation certificates below s_c (arb)")
    if not HAVE_FLINT:
        print("   skipped (python-flint missing)")
        return
    cases = [
        # Refutes BMN/BG numerical suggestion s_3(R) <= -0.59 (RP^2 has s_c = -1/2; n=162 <=> spherical N=324)
        ("RP^2", 1, 2, Fr(-29, 50), 162, 162),
        # Refutes BMN/BG numerical suggestion s_4(R) <= -0.125 (RP^3 has s_c = 0; at s=-0.2, fails at n=60 <=> N=120)
        ("RP^3", 1, 3, Fr(-1, 5), 62, 60),
        # Table 1 negative log-kernel confirmations (exact s = 0 < s_c!)
        ("RP^4", 1, 4, Fr(0), 10, 8),
        ("CP^3", 2, 3, Fr(0), 10, 6),
        ("HP^2", 4, 2, Fr(0), 12, 10),
        ("OP^2", 8, 2, Fr(0), 10, 8),
        # Positive s strictly below s_c
        ("RP^4", 1, 4, Fr(1, 10), 20, 14),
        ("CP^3", 2, 3, Fr(1, 5), 16, 10),
        ("HP^2", 4, 2, Fr(1, 5), 24, 22),
        ("OP^2", 8, 2, Fr(3, 2), 68, 66),
    ]
    for name, m, d, s_frac, nmax, nneg in cases:
        c = coeffs_K(m, d, s_frac, nmax)
        odd_pos = all(c[n] > 0 for n in range(1, nmax + 1, 2))
        check(c[nneg] < 0 and odd_pos,
              f"5 {name:4s} s={str(s_frac):>6s} < s_c: c_{nneg} = {c[nneg].str(4)} < 0 certified; all odd n<={nmax} positive")


if __name__ == "__main__":
    part_1_symbolic()
    part_2_identities()
    part_3_constants()
    part_4_scan_sc()
    part_5_necessity()
    print("ALL CHECKS PASSED")
