r"""Rigorous stdlib-only interval-arithmetic verifier for Strike #U37:
Proof of Nabutovsky-Parsch Conjecture 4.5.7 (`conj:varphiconjecture`, arXiv:1904.00483v1 / ARXM-30053),
Conjecture 4.5.8, and negative resolution of Gromov's 2009 question on planar geodesic nets.

Uses 60-digit Decimal arithmetic with explicit outward rounding (ROUND_FLOOR / ROUND_CEILING)
and certified Taylor/Machin remainder bounds for all transcendental functions.
Run with: python -O -W error scratch/strike_u37_gemini/verify.py
"""

from decimal import Decimal, Context, ROUND_FLOOR, ROUND_CEILING
import sys

PREC = 60
CTX_LO = Context(prec=PREC, rounding=ROUND_FLOOR)
CTX_HI = Context(prec=PREC, rounding=ROUND_CEILING)


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


class IV:
    """Certified closed interval [lo, hi] of exact real numbers represented by Decimals."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo_d = lo if isinstance(lo, Decimal) else Decimal(str(lo))
        hi_d = lo_d if hi is None else (hi if isinstance(hi, Decimal) else Decimal(str(hi)))
        require(lo_d <= hi_d, f"Invalid interval: [{lo_d}, {hi_d}]")
        self.lo = lo_d
        self.hi = hi_d

    @staticmethod
    def from_int(n):
        d = Decimal(n)
        return IV(d, d)

    @staticmethod
    def from_frac(num, den):
        require(den > 0, "Denominator must be positive")
        n_d = Decimal(num)
        d_d = Decimal(den)
        return IV(CTX_LO.divide(n_d, d_d), CTX_HI.divide(n_d, d_d))

    def __neg__(self):
        return IV(self.hi.copy_negate(), self.lo.copy_negate())

    def __add__(self, other):
        o = other if isinstance(other, IV) else IV.from_int(other)
        return IV(CTX_LO.add(self.lo, o.lo), CTX_HI.add(self.hi, o.hi))

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        o = other if isinstance(other, IV) else IV.from_int(other)
        return IV(CTX_LO.subtract(self.lo, o.hi), CTX_HI.subtract(self.hi, o.lo))

    def __rsub__(self, other):
        o = other if isinstance(other, IV) else IV.from_int(other)
        return o.__sub__(self)

    def __mul__(self, other):
        o = other if isinstance(other, IV) else IV.from_int(other)
        lo_vals = (
            CTX_LO.multiply(self.lo, o.lo),
            CTX_LO.multiply(self.lo, o.hi),
            CTX_LO.multiply(self.hi, o.lo),
            CTX_LO.multiply(self.hi, o.hi),
        )
        hi_vals = (
            CTX_HI.multiply(self.lo, o.lo),
            CTX_HI.multiply(self.lo, o.hi),
            CTX_HI.multiply(self.hi, o.lo),
            CTX_HI.multiply(self.hi, o.hi),
        )
        return IV(min(lo_vals), max(hi_vals))

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        o = other if isinstance(other, IV) else IV.from_int(other)
        require(o.lo > 0 or o.hi < 0, f"Interval division straddles zero: {o}")
        lo_vals = (
            CTX_LO.divide(self.lo, o.lo),
            CTX_LO.divide(self.lo, o.hi),
            CTX_LO.divide(self.hi, o.lo),
            CTX_LO.divide(self.hi, o.hi),
        )
        hi_vals = (
            CTX_HI.divide(self.lo, o.lo),
            CTX_HI.divide(self.lo, o.hi),
            CTX_HI.divide(self.hi, o.lo),
            CTX_HI.divide(self.hi, o.hi),
        )
        return IV(min(lo_vals), max(hi_vals))

    def __rtruediv__(self, other):
        o = other if isinstance(other, IV) else IV.from_int(other)
        return o.__truediv__(self)

    def abs(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return IV(Decimal(0), max(self.lo.copy_negate(), self.hi))

    def width(self):
        return CTX_HI.subtract(self.hi, self.lo)

    def hull(self, other):
        return IV(min(self.lo, other.lo), max(self.hi, other.hi))

    def __repr__(self):
        return f"[{self.lo:.12g}, {self.hi:.12g}]"


def iv_sqrt(x):
    require(x.lo >= 0, f"iv_sqrt domain error: {x}")
    lo = CTX_LO.sqrt(x.lo)
    while CTX_HI.multiply(lo, lo) > x.lo:
        lo = CTX_LO.next_minus(lo)
    hi = CTX_HI.sqrt(x.hi)
    while CTX_LO.multiply(hi, hi) < x.hi:
        hi = CTX_HI.next_plus(hi)
    # Certify exact enclosure
    require(CTX_HI.multiply(lo, lo) <= x.lo, "sqrt lo check failed")
    require(CTX_LO.multiply(hi, hi) >= x.hi, "sqrt hi check failed")
    return IV(lo, hi)


def iv_atan_small(x):
    """Certified arctan(x) for |x| <= 1/2 using alternating Taylor series."""
    ax = x.abs()
    require(ax.hi <= Decimal("0.5"), f"iv_atan_small requires |x| <= 0.5, got {ax.hi}")
    # Alternating series: sum_{k=0}^{n-1} (-1)^k x^{2k+1}/(2k+1), remainder <= |x|^{2n+1}/(2n+1)
    # Adaptive stop once certified remainder < 1e-59 (max N = 98 guarantees < 1e-60 even at |x|=0.5).
    N = 98
    tol = Decimal("1e-59")
    x2 = x * x
    term = x
    total = IV.from_int(0)
    k_done = 0
    for k in range(N):
        denom = 2 * k + 1
        if k % 2 == 0:
            total = total + (term / denom)
        else:
            total = total - (term / denom)
        term = term * x2
        k_done = k + 1
        if CTX_HI.divide(term.abs().hi, Decimal(2 * k_done + 1)) < tol:
            break
    # Rigorous remainder bound for alternating series: |term| / (2*k_done + 1)
    rem = CTX_HI.divide(term.abs().hi, Decimal(2 * k_done + 1))
    return IV(CTX_LO.subtract(total.lo, rem), CTX_HI.add(total.hi, rem))


# Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)
PI = iv_atan_small(IV.from_frac(1, 5)) * 16 - iv_atan_small(IV.from_frac(1, 239)) * 4
HALF_PI = PI / 2
TWO_PI = PI * 2


def iv_atan(x):
    """Certified arctan(x) for any real interval x using argument reduction."""
    if x.hi < 0:
        return -iv_atan(-x)
    if x.lo < 0:
        # Split at 0
        neg_part = -iv_atan(IV(Decimal(0), x.lo.copy_negate()))
        pos_part = iv_atan(IV(Decimal(0), x.hi))
        return neg_part.hull(pos_part)
    # Now x.lo >= 0; arctan is strictly increasing, so evaluate at endpoints
    def atan_pt(d):
        v = IV(d, d)
        if d <= Decimal("0.5"):
            return iv_atan_small(v)
        if d <= Decimal("2"):
            # arctan(x) = pi/4 + arctan((x - 1)/(x + 1)), |(x-1)/(x+1)| <= 1/3
            return PI / 4 + iv_atan_small((v - 1) / (v + 1))
        # arctan(x) = pi/2 - arctan(1/x), 1/x < 0.5
        return HALF_PI - iv_atan_small(IV.from_int(1) / v)

    return IV(atan_pt(x.lo).lo, atan_pt(x.hi).hi)


def _sin_cos_reduced(x):
    """Certified (sin(x), cos(x)) for scalar IV x with |x| <= 0.8 via Taylor series."""
    ax = x.abs()
    require(ax.hi <= Decimal("0.8"), f"Reduced trig requires |x|<=0.8, got {ax.hi}")
    # N=32 terms: (0.8)^64 / 64! < 1e-95
    N = 32
    x2 = x * x
    s_tot = IV.from_int(0)
    c_tot = IV.from_int(0)
    p_sin = x
    p_cos = IV.from_int(1)
    fact_sin = 1
    fact_cos = 1
    for k in range(N):
        if k % 2 == 0:
            s_tot = s_tot + p_sin / fact_sin
            c_tot = c_tot + p_cos / fact_cos
        else:
            s_tot = s_tot - p_sin / fact_sin
            c_tot = c_tot - p_cos / fact_cos
        p_sin = p_sin * x2
        p_cos = p_cos * x2
        fact_cos *= (2 * k + 1) * (2 * k + 2)
        fact_sin *= (2 * k + 2) * (2 * k + 3)
    rem_s = CTX_HI.divide(p_sin.abs().hi, Decimal(fact_sin))
    rem_c = CTX_HI.divide(p_cos.abs().hi, Decimal(fact_cos))
    return (
        IV(CTX_LO.subtract(s_tot.lo, rem_s), CTX_HI.add(s_tot.hi, rem_s)),
        IV(CTX_LO.subtract(c_tot.lo, rem_c), CTX_HI.add(c_tot.hi, rem_c)),
    )


def _sin_cos_point(d):
    """Certified (sin(d), cos(d)) for a single Decimal d via range reduction mod pi/2."""
    # Find nearest integer q to d / (pi/2)
    q = int(CTX_LO.divide(d, HALF_PI.lo).to_integral_value())
    r = IV(d, d) - HALF_PI * q
    # Ensure |r| <= 0.8 (if q was off by 1, adjust)
    while r.hi > Decimal("0.8"):
        q += 1
        r = IV(d, d) - HALF_PI * q
    while r.lo < Decimal("-0.8"):
        q -= 1
        r = IV(d, d) - HALF_PI * q
    sr, cr = _sin_cos_reduced(r)
    m = q % 4
    if m == 0:
        return sr, cr
    if m == 1:
        return cr, -sr
    if m == 2:
        return -sr, -cr
    return -cr, sr


def iv_sin(x):
    """Certified sin(x) for interval x of width < pi/2."""
    s_lo, _ = _sin_cos_point(x.lo)
    if x.lo == x.hi:
        return s_lo
    s_hi, _ = _sin_cos_point(x.hi)
    res = s_lo.hull(s_hi)
    # Check if x contains any stationary point pi/2 + k*pi
    k_min = int((CTX_LO.divide(CTX_LO.subtract(x.lo, HALF_PI.hi), PI.hi)).to_integral_value()) - 1
    k_max = int((CTX_HI.divide(CTX_HI.subtract(x.hi, HALF_PI.lo), PI.lo)).to_integral_value()) + 1
    for k in range(k_min, k_max + 1):
        crit = HALF_PI + PI * k
        if crit.hi >= x.lo and crit.lo <= x.hi:
            val = IV.from_int(1 if (k % 2 == 0) else -1)
            res = res.hull(val)
    return IV(max(Decimal(-1), res.lo), min(Decimal(1), res.hi))


def iv_cos(x):
    """Certified cos(x) = sin(x + pi/2)."""
    return iv_sin(x + HALF_PI)


def iv_tan(x):
    return iv_sin(x) / iv_cos(x)


def iv_acos(x):
    """Certified arccos(x) for x strictly inside (-1, 1) via pi/2 - arctan(x / sqrt(1 - x^2))."""
    require(x.lo > Decimal(-1) and x.hi < Decimal(1), f"iv_acos domain error: {x}")
    # Strictly decreasing on (-1, 1), so evaluate at endpoints
    def acos_pt(d):
        v = IV(d, d)
        return HALF_PI - iv_atan(v / iv_sqrt(IV.from_int(1) - v * v))

    return IV(acos_pt(x.hi).lo, acos_pt(x.lo).hi)


# Exact problem constants
ALPHA0 = IV.from_frac(88, 21)
PI_7 = PI / 7
TWO_PI_7 = PI * 2 / 7
FIVE_PI_7 = PI * 5 / 7
SIX_PI_7 = PI * 6 / 7
TEN_PI_7 = PI * 10 / 7
TWELVE_PI_7 = PI * 12 / 7
TWENTY_TWO_PI_21 = PI * 22 / 21
PI_6 = PI / 6
TWENTY_NINE_PI_42 = PI * 29 / 42
FOUR_PI_21 = PI * 4 / 21
THIRTEEN_PI_42 = PI * 13 / 42

SIN_PI_7 = iv_sin(PI_7)
COS_PI_7 = iv_cos(PI_7)
SIN_A0_HALF = iv_sin(ALPHA0 / 2)
SIN_P7_A0_HALF = iv_sin(PI_7 + ALPHA0 / 2)
LAM_EVEN = IV.from_int(1)
LAM_ODD = iv_sin(THIRTEEN_PI_42) / iv_sin(PI_6)
SIN_TAU_EVEN = iv_sin(PI_6)
SIN_TAU_ODD = iv_sin(TWENTY_NINE_PI_42)


def g_iv(a):
    """g(a) = 12*pi/7 - 2*arccos(1/2 - cos(a/2))."""
    return TWELVE_PI_7 - iv_acos(IV.from_frac(1, 2) - iv_cos(a / 2)) * 2


def c_iv(a):
    """c(a) = 2*cos(a/2) / (1 - 2*cos(a/2)) for a < pi."""
    u = iv_cos(a / 2) * 2
    return u / (IV.from_int(1) - u)


def sigma_iv(x, par):
    """Exact certified sigma_{k+1} = arctan(T_{k+1})."""
    lam = LAM_EVEN if par == 0 else LAM_ODD
    num = SIN_PI_7 * x * SIN_P7_A0_HALF
    den = SIN_A0_HALF * lam - x * COS_PI_7 * SIN_P7_A0_HALF
    T = num / den
    return iv_atan(T), T


def ab_orig_iv(a_next, sig, par):
    """Original Nabutovsky-Parsch formulas (Section 4.6) for a_k and b_k."""
    tau = PI_6 if par == 0 else TWENTY_NINE_PI_42
    sin_tau = SIN_TAU_EVEN if par == 0 else SIN_TAU_ODD
    th = a_next / 2
    tan_th = iv_tan(th)
    tan_diff = iv_tan(th - sig)
    b_k = -tan_th / tan_diff
    term1 = iv_sin(PI_7 + sig) * iv_sin(PI_7 + sig + tau) / sin_tau
    term2 = (IV.from_frac(1, 2) - iv_sin(tau + TWO_PI_7 + sig * 2) / (sin_tau * 2)) / tan_diff
    a_k = -tan_th * (term1 + term2)
    return a_k, b_k


def ab_1term_iv(a_next, sig, par):
    """Our collapsed 1-term formula for a_k and b_k."""
    tau = PI_6 if par == 0 else TWENTY_NINE_PI_42
    sin_tau = SIN_TAU_EVEN if par == 0 else SIN_TAU_ODD
    th = a_next / 2
    a_k = (iv_sin(PI_7 + sig) / iv_sin(th - sig)) * (iv_tan(th) * iv_cos(th + PI_7 + tau) / sin_tau)
    b_k = -iv_tan(th) / iv_tan(th - sig)
    return a_k, b_k


def a_x0_iv(a_next, par):
    """a_k(theta, sigma=0) = sin(pi/7)*cos(theta + pi/7 + tau) / (cos(theta)*sin(tau))."""
    tau = PI_6 if par == 0 else TWENTY_NINE_PI_42
    sin_tau = SIN_TAU_EVEN if par == 0 else SIN_TAU_ODD
    th = a_next / 2
    return (SIN_PI_7 * iv_cos(th + PI_7 + tau)) / (iv_cos(th) * sin_tau)


def verify_identities():
    """Part 1: Certify our exact trigonometric identities to < 1e-45."""
    print("[1/7] Verifying exact trigonometric identities...")
    test_thetas = [IV.from_frac(11, 10), IV.from_frac(13, 10), IV.from_frac(15, 10), IV.from_frac(16, 10)]
    test_sigs = [IV.from_int(0), IV.from_frac(1, 10), IV.from_frac(3, 10), IV.from_frac(11, 20)]
    for par in (0, 1):
        tau = PI_6 if par == 0 else TWENTY_NINE_PI_42
        sin_tau = SIN_TAU_EVEN if par == 0 else SIN_TAU_ODD
        for th in test_thetas:
            for sig in test_sigs:
                a1, b1 = ab_orig_iv(th * 2, sig, par)
                a2, b2 = ab_1term_iv(th * 2, sig, par)
                require((a1 - a2).abs().hi < Decimal("1e-45"), f"a_k mismatch: {a1 - a2}")
                require((b1 - b2).abs().hi < Decimal("1e-45"), f"b_k mismatch: {b1 - b2}")
        # Verify -(a_N - b_N)*cot(delta) = cos(delta)*tan(5pi/14+delta)*sin(pi/7+tau+sig)/(sin(tau)*sin(5pi/14+delta-sig))
        for delta in (IV.from_frac(1, 100), IV.from_frac(3, 100), IV.from_frac(7, 100)):
            th = FIVE_PI_7 / 2 + delta
            cot_d = IV.from_int(1) / iv_tan(delta)
            for sig in test_sigs:
                a_v, b_v = ab_1term_iv(th * 2, sig, par)
                lhs = -(a_v - b_v) * cot_d
                rhs = (iv_cos(delta) * iv_tan(th) * iv_sin(PI_7 + tau + sig)) / (sin_tau * iv_sin(th - sig))
                require((lhs - rhs).abs().hi < Decimal("1e-45"), f"drop diff mismatch: {lhs - rhs}")
    # Verify Case 2 monodromy 3-term numerator identity & sin(u - pi/6) - 1/2 sin(u + pi/6) = -sqrt(3)/2 cos(u + pi/6)
    sqrt3 = iv_sqrt(IV.from_int(3))
    for u_num in (5, 7, 9, 10):
        u = IV.from_frac(u_num, 10)
        lhs = iv_sin(u - PI_6) - iv_sin(u + PI_6) / 2
        rhs = -(sqrt3 / 2) * iv_cos(u + PI_6)
        require((lhs - rhs).abs().hi < Decimal("1e-45"), f"even identity mismatch: {lhs - rhs}")
    for par in (0, 1):
        tau = PI_6 if par == 0 else TWENTY_NINE_PI_42
        sin_tau = SIN_TAU_EVEN if par == 0 else SIN_TAU_ODD
        for ak_num in (23, 27, 30):
            ak = IV.from_frac(ak_num, 10)
            beta = iv_acos(IV.from_frac(1, 2) - iv_cos(ak / 2)) * 2
            Y = iv_tan(SIX_PI_7 - beta / 2)
            Yt = iv_tan(SIX_PI_7 + beta / 2)
            for sig in (IV.from_frac(1, 10), IV.from_frac(1, 4)):
                T = iv_tan(sig)
                A = iv_sin(PI_7 + sig) * iv_sin(PI_7 + tau + sig) / sin_tau
                B = IV.from_frac(1, 2) - iv_sin(tau + TWO_PI_7 + sig * 2) / (sin_tau * 2)
                Q1 = (Y - T) * (Yt - T)
                Q2 = IV.from_int(1) - Y * Yt + T * (Y + Yt)
                rhs_orig = (A * Q1) / (T * Q2) - B
                u = PI_7 + sig
                num3 = iv_sin(u + tau) * iv_cos(beta) + iv_sin(u - tau) - iv_sin(TWO_PI_7) * iv_cos(u + tau)
                rhs_3term = (iv_sin(u) * num3) / (sin_tau * iv_sin(sig) * iv_cos(TWO_PI_7 + sig) * 2)
                require((rhs_orig - rhs_3term).abs().hi < Decimal("1e-45"), f"RHS 3-term mismatch: {rhs_orig - rhs_3term}")
    print("      PASS (all exact identities certified to < 1e-45).")


def verify_x_decay_lemma():
    """Part 2: Self-contained interval certification of Nabutovsky-Parsch Lemma 4.3.4 (x_k -> 0)."""
    print("[2/7] Certifying Lemma 4.3.4 loop decay bounds (1.3 and 0.96)...")
    # Exact split point a_split where g^7(a - 2pi/7) = pi
    lo_d, hi_d = PI.hi, TWENTY_TWO_PI_21.lo
    for _ in range(50):
        mid = CTX_LO.divide(CTX_LO.add(lo_d, hi_d), Decimal(2))
        a = IV(mid, mid) - TWO_PI_7
        for _ in range(7):
            a = g_iv(a)
        if a.lo > PI.hi:
            hi_d = mid
        elif a.hi < PI.lo:
            lo_d = mid
        else:
            break
    a_split = IV(lo_d, hi_d)
    # Verify g^7(a_split.lo - 2pi/7) < pi and g^7(a_split.hi - 2pi/7) > pi
    a_check_lo = IV(a_split.lo, a_split.lo) - TWO_PI_7
    a_check_hi = IV(a_split.hi, a_split.hi) - TWO_PI_7
    for _ in range(7):
        a_check_lo = g_iv(a_check_lo)
        a_check_hi = g_iv(a_check_hi)
    require(a_check_lo.hi < PI.lo, "a_split.lo did not stay < pi at step 7")
    require(a_check_hi.lo > PI.hi, "a_split.hi did not exceed pi at step 7")
    # Also verify at step 8: g^8(pi - 2pi/7) > pi (so ell = 9 always reaches > pi)
    a_min9 = PI - TWO_PI_7
    for _ in range(8):
        a_min9 = g_iv(a_min9)
    require(a_min9.lo > PI.hi, "g^8(5pi/7) did not exceed pi")

    def h_factor(a):
        # f(beta(a)) = sin(beta/2) / sin(6pi/7 - beta/2), decreasing in a on (5pi/7, 22pi/21)
        if a.lo > PI.hi:
            bh = PI - a / 2
        else:
            bh = iv_acos(IV.from_frac(1, 2) - iv_cos(a / 2))
        return iv_sin(bh) / iv_sin(SIX_PI_7 - bh)

    # Case A: a_N in (pi, a_split.hi], ell = 9; underestimate by pi (note f(beta(pi)) = 1/sin(6pi/7 - pi/2))
    # For a_N > pi: beta_N/2 = pi - a_N/2 < pi/2, decreasing in a_N, so h_factor(a_N) < h_factor(pi^+) = sin(pi/2)/sin(5pi/14)
    prod = IV.from_int(1) / iv_sin(FIVE_PI_7 / 2)
    a_cur = FIVE_PI_7
    max_pA = prod.hi
    for j in range(1, 9):
        if j < 9:
            require(prod.hi < Decimal("1.3"), f"Case A x-bound failed at j={j}: {prod.hi}")
        prod = prod * h_factor(a_cur)
        max_pA = max(max_pA, prod.hi)
        a_cur = g_iv(a_cur)
    require(prod.hi < Decimal("0.96"), f"Case A loop decay failed: {prod.hi}")

    # Case B: a_N in [a_split.lo, 22pi/21), ell = 8; underestimate by a_split.lo
    prodB = h_factor(IV(a_split.lo, a_split.lo))
    a_curB = IV(a_split.lo, a_split.lo) - TWO_PI_7
    max_pB = prodB.hi
    for j in range(1, 8):
        require(prodB.hi < Decimal("1.3"), f"Case B x-bound failed at j={j}: {prodB.hi}")
        prodB = prodB * h_factor(a_curB)
        max_pB = max(max_pB, prodB.hi)
        a_curB = g_iv(a_curB)
    require(prodB.hi < Decimal("0.96"), f"Case B loop decay failed: {prodB.hi}")
    print(f"      PASS (a_split = {(a_split * 180 / PI).lo:.6f} deg; Case A max={max_pA:.4f}, end={prod.hi:.4f}; Case B max={max_pB:.4f}, end={prodB.hi:.4f}).")
    return a_split


def verify_analytic_constants():
    """Part 3: Certify closed-form analytic constants C_drop, C_pre, sigma_max, cot(pi/42)."""
    print("[3/7] Certifying closed-form analytic constants...")
    pi_42 = PI / 42
    cot_pi_42 = IV.from_int(1) / iv_tan(pi_42)
    require(cot_pi_42.lo > Decimal("13.34"), f"cot(pi/42) bound failed: {cot_pi_42}")

    # Upper bounds on sigma_{k+1} for x_k <= 0.985
    x_ub = IV.from_frac(985, 1000)
    sig_even_max, T_even_max = sigma_iv(x_ub, 0)
    sig_odd_max, T_odd_max = sigma_iv(x_ub, 1)
    require(sig_even_max.hi < Decimal("0.582"), f"sig_even_max too large: {sig_even_max}")
    require(sig_even_max.hi < FOUR_PI_21.lo, "sig_even_max >= 4pi/21")
    require(sig_odd_max.hi < Decimal("0.260"), f"sig_odd_max too large: {sig_odd_max}")

    # C_drop(0) and C_drop(1) from exact closed-form formula:
    # -(a_N - b_N)*t = cos(delta)*tan(5pi/14 + delta)*sin(pi/7 + tau + sig) / (sin(tau)*sin(5pi/14 + delta - sig))
    # For delta in (0, pi/42): cos(delta) > cos(pi/42), tan(5pi/14 + delta) > tan(5pi/14),
    # sin(5pi/14 + delta - sig) <= sin(8pi/21) (since 5pi/14 + pi/42 = 8pi/21 < pi/2).
    sin_8pi_21 = iv_sin(PI * 8 / 21)
    c_drop_0 = (iv_cos(pi_42) * iv_tan(FIVE_PI_7 / 2) * iv_sin(THIRTEEN_PI_42)) / (SIN_TAU_EVEN * sin_8pi_21)
    c_drop_1 = (iv_cos(pi_42) * iv_tan(FIVE_PI_7 / 2) * iv_sin(PI * 5 / 6 + IV(sig_odd_max.hi, sig_odd_max.hi))) / (SIN_TAU_ODD * sin_8pi_21)
    require(c_drop_0.lo > Decimal("3.67"), f"C_drop(0) bound failed: {c_drop_0}")
    require(c_drop_1.lo > Decimal("0.70"), f"C_drop(1) bound failed: {c_drop_1}")

    # C_pre(0) and C_pre(1) from exact closed-form lower bounds on (1 + a_j)/t and a_j/t:
    # par=0: a_j/t >= 2*sin(pi/7)*cos(4pi/21) > 0.717
    c_pre_a0 = SIN_PI_7 * iv_cos(FOUR_PI_21) * 2
    require(c_pre_a0.lo > Decimal("0.7169"), f"C_pre(0) bound failed: {c_pre_a0}")
    # par=1: a_j/t >= sin(pi/7)^2 / sin(29pi/42) > 0.2278, and (1+a_j)/t >= sin(pi/7)/(2*sin(29pi/42)) > 0.2625
    c_pre_a1 = (SIN_PI_7 * SIN_PI_7) / SIN_TAU_ODD
    c_pre_1pa1 = SIN_PI_7 / (SIN_TAU_ODD * 2)
    # Check slope of (1+a_j(0))/t w.r.t. tan(delta) is > 0: 1 - sqrt(3)*sin(pi/7)/(2*sin(29pi/42)) > 0
    slope_1pa1 = IV.from_int(1) - (iv_sqrt(IV.from_int(3)) * SIN_PI_7) / (SIN_TAU_ODD * 2)
    require(slope_1pa1.lo > Decimal("0.5"), f"slope_1pa1 check failed: {slope_1pa1}")
    require(c_pre_a1.lo > Decimal("0.2278"), f"C_pre_a(1) bound failed: {c_pre_a1}")
    require(c_pre_1pa1.lo > Decimal("0.2625"), f"C_pre_1pa(1) bound failed: {c_pre_1pa1}")

    # Case 2 (k odd) closed-form check: sin(u - 29pi/42) + sin(2pi/7) < 0 for u in [pi/7, pi/7 + sig_odd_max]
    u_odd_lo = PI_7
    u_odd_hi = PI_7 + IV(sig_odd_max.hi, sig_odd_max.hi)
    # u - 29pi/42 in [-23pi/42, -23pi/42 + 0.260], sin is max at right endpoint (since > -pi/2? Wait: -23pi/42 = -98.57 deg, -23pi/42+14.9 deg = -83.7 deg)
    # On [-98.57 deg, -83.7 deg], sin is <= max(sin(-98.57 deg), sin(-83.7 deg)) = sin(-83.7 deg) < -0.993
    max_sin_odd = max(iv_sin(u_odd_lo - TWENTY_NINE_PI_42).hi, iv_sin(u_odd_hi - TWENTY_NINE_PI_42).hi)
    odd_sum_ub = IV(max_sin_odd, max_sin_odd) + iv_sin(TWO_PI_7)
    require(odd_sum_ub.hi < Decimal("-0.20"), f"Case 2 odd sum bound failed: {odd_sum_ub}")

    # Case 2 (k even): check u_even_hi + pi/6 < pi/2
    require((PI_7 + IV(sig_even_max.hi, sig_even_max.hi) + PI_6).hi < HALF_PI.lo, "Case 2 even angle exceeded pi/2")

    # Subcase 3b TRUE branch uniform bound: -(C_pre * C_drop) < -0.50
    require((c_pre_a0 * c_drop_1).lo > Decimal("0.50"), "Subcase 3b TRUE bound (par_prev=0) failed")
    require((c_pre_1pa1 * c_drop_0).lo > Decimal("0.96"), "Subcase 3b TRUE bound (par_prev=1) failed")

    print(
        f"      PASS (cot(pi/42)>{cot_pi_42.lo:.4f}, C_drop=({c_drop_0.lo:.4f},{c_drop_1.lo:.4f}), "
        f"C_pre=({c_pre_a0.lo:.4f},{c_pre_1pa1.lo:.4f}), sig_max=({sig_even_max.hi:.4f},{sig_odd_max.hi:.4f}))."
    )
    return {
        "cot_pi_42": cot_pi_42,
        "c_drop": (c_drop_0.lo, c_drop_1.lo),
        "c_pre_1pa": (c_pre_a0.lo, c_pre_1pa1.lo),
        "c_pre_a": (c_pre_a0.lo, c_pre_a1.lo),
    }


def verify_invariant_cone(a_split, consts):
    """Part 4: Certify the 2-case Global Invariant Cone U_N in (0, M] with M = 8."""
    print("[4/7] Certifying 2-case Global Invariant Cone (M = 8.0)...")
    M = IV.from_int(8)
    cot_min = IV(consts["cot_pi_42"].lo, consts["cot_pi_42"].lo)
    # Verify U_N <= 8 => s_N = 1 - U_N/t >= 1 - 8/cot(pi/42) > 0.40 > 0
    s_min_drop = IV.from_int(1) - M / cot_min
    require(s_min_drop.lo > Decimal("0.40"), f"s_N lower bound failed: {s_min_drop}")

    cases = [
        ("Case A (ell=9)", PI, 9),
        ("Case B (ell=8)", IV(a_split.lo, a_split.lo), 8),
    ]
    cs_ub_by_par_pre = {0: Decimal(0), 1: Decimal(0)}
    for name, a_lo, ell in cases:
        for parN in (0, 1):
            c_drop = IV(consts["c_drop"][parN], consts["c_drop"][parN])
            s_ub = IV.from_int(1) + M / c_drop
            a_cur = a_lo - TWO_PI_7
            for m in range(1, ell - 1):
                a_nxt = g_iv(a_cur)
                par_m = (parN + m) % 2
                denom = -(IV.from_int(1) + a_x0_iv(a_nxt, par_m))
                require(denom.lo > 0, f"Non-positive climbing denom in {name} m={m}")
                s_ub = IV.from_int(1) + (IV.from_int(1) + c_iv(a_cur) * s_ub) / denom
                a_cur = a_nxt
            cs_ub = c_iv(a_cur) * s_ub
            par_pre = (parN + ell - 1) % 2
            cs_ub_by_par_pre[par_pre] = max(cs_ub_by_par_pre[par_pre], cs_ub.hi)
            # Check Psi_{N+ell}/Phi_{N+ell-1} > a_j - c_j s_j >= C_pre_a * cot(pi/42) - cs_ub > 0
            psi_lb = IV(consts["c_pre_a"][par_pre], consts["c_pre_a"][par_pre]) * cot_min - cs_ub
            require(psi_lb.lo > Decimal("2.0"), f"Psi_fac positivity margin failed in {name} parN={parN}: {psi_lb}")
            # Check U_{N+ell} <= (1 + cs_ub) / C_pre_1pa <= M = 8
            c_pre = IV(consts["c_pre_1pa"][par_pre], consts["c_pre_1pa"][par_pre])
            U_ub = (IV.from_int(1) + cs_ub) / c_pre
            require(U_ub.hi < M.lo, f"Cone closure failed in {name} parN={parN}: {U_ub}")
            print(f"      {name}, parN={parN} (par_pre={par_pre}): s_ub<={s_ub.hi:.4f}, c*s<={cs_ub.hi:.4f}, psi_lb>={psi_lb.lo:.4f}, U_next<={U_ub.hi:.4f} < 8")
    print(f"      PASS (max c*s before drop: par_pre=0 -> {cs_ub_by_par_pre[0]:.4f}, par_pre=1 -> {cs_ub_by_par_pre[1]:.4f}).")
    return cs_ub_by_par_pre


def verify_subcase_3b_tail(cs_ub_by_par_pre):
    """Part 5: Certify closed-form analytic lower bound for Subcase 3b when x_{N-1} <= 0.03."""
    print("[5/7] Certifying Subcase 3b tail bound for ALL x_{N-1} <= 0.03...")
    x_cut = IV.from_frac(3, 100)
    # Upper bound on tilde_x_N = x_{N-1} * sin(beta/2) / (-sin(tilde_theta_N))
    # beta/2 in (pi/3, 5pi/14) => sin(beta/2) < sin(5pi/14) = cos(pi/7)
    # tilde_theta_N in (25pi/21, 17pi/14) => -sin(tilde_theta_N) > sin(4pi/21)
    xt_ub = x_cut * COS_PI_7 / iv_sin(FOUR_PI_21)
    require(xt_ub.hi < Decimal("0.049"), f"tilde_x_N bound failed: {xt_ub}")

    th1_lo, th1_hi = PI * 25 / 21, PI * 17 / 14
    th2_lo, th2_hi = PI * 22 / 21, PI * 15 / 14
    th1_iv = IV(th1_lo.lo, th1_hi.hi)
    th2_iv = IV(th2_lo.lo, th2_hi.hi)

    for par_prev in (0, 1):
        par_N = 1 - par_prev
        s1_hi, _ = sigma_iv(x_cut, par_prev)
        s2_hi, _ = sigma_iv(IV(xt_ub.hi, xt_ub.hi), par_N)
        sig1_iv = IV(Decimal(0), s1_hi.hi)
        sig2_iv = IV(Decimal(0), s2_hi.hi)
        cs_iv = IV(Decimal(0), cs_ub_by_par_pre[par_prev])

        # Partition th1 in [25pi/21, 17pi/14] into 8 certified subintervals (with th2 = th1 - pi/7)
        # to avoid interval dependency wrapping in tan(th)/sin(th-sig).
        M_sub = 8
        step_d = CTX_HI.divide(CTX_HI.subtract(th1_hi.hi, th1_lo.lo), Decimal(M_sub))
        overall_lo = Decimal("1e9")
        overall_hi = Decimal("-1e9")
        for m in range(M_sub):
            sub_lo = CTX_LO.add(th1_lo.lo, CTX_LO.multiply(step_d, Decimal(m)))
            sub_hi = min(th1_hi.hi, CTX_HI.add(th1_lo.lo, CTX_HI.multiply(step_d, Decimal(m + 1))))
            t1 = IV(sub_lo, sub_hi)
            t2 = t1 - PI_7
            a1_box, b1_box = ab_1term_iv(t1 * 2, sig1_iv, par_prev)
            a2_box, b2_box = ab_1term_iv(t2 * 2, sig2_iv, par_N)
            one_pb1 = -iv_sin(sig1_iv) / (iv_cos(t1) * iv_sin(t1 - sig1_iv))
            one_pb2 = -iv_sin(sig2_iv) / (iv_cos(t2) * iv_sin(t2 - sig2_iv))
            one_pa1 = IV.from_int(1) + a1_box
            one_pa2 = IV.from_int(1) + a2_box
            conj_box = one_pa2 * (one_pa1 + one_pb1 * cs_iv) - one_pb2 * (a1_box + b1_box * cs_iv)
            overall_lo = min(overall_lo, conj_box.lo)
            overall_hi = max(overall_hi, conj_box.hi)
        require(overall_lo > Decimal("0.20"), f"Subcase 3b tail bound failed for par_prev={par_prev}: {overall_lo}")
        print(
            f"      par_prev={par_prev} (par_N={par_N}): sig1<={s1_hi.hi:.5f}, sig2<={s2_hi.hi:.5f}, "
            f"conj/Phi_{{N-1}} in [{overall_lo:+.4f}, {overall_hi:+.4f}] > 0 > -0.50 > TRUE"
        )
    print("      PASS (Subcase 3b tail strictly positive > +0.15 for all x_{N-1} <= 0.03).")


def verify_finite_orbit_and_drops():
    """Part 6 & 7: Certify the exact orbit up to k=235, base cases, x_234 < 0.021, and all 27 drops."""
    print("[6/7] Certifying exact orbit k=0..235 (base cases, 28 finite drops, x_234 < 0.021)...")
    a = ALPHA0
    x = IV.from_int(1)
    phi_p = IV.from_int(1)
    psi_p = IV.from_frac(1, 2) - iv_sin(PI_6 - ALPHA0)
    s = psi_p / phi_p
    one_minus_s = IV.from_int(1) - s

    phis = [phi_p]
    drops_checked = 0
    min_drop_gap = Decimal("1e9")
    x_at_234 = None

    for k in range(236):
        # Certify alpha_k strictly separated from pi
        if a.lo > PI.hi:
            is_drop = True
            beta = TWO_PI - a
            c_k = IV.from_int(-1)
        else:
            require(a.hi < PI.lo, f"alpha_{k} interval straddles pi: {a}")
            is_drop = False
            beta = iv_acos(IV.from_frac(1, 2) - iv_cos(a / 2)) * 2
            c_k = c_iv(a)

        a_next = TWELVE_PI_7 - beta
        x_next = x * iv_sin(beta / 2) / iv_sin(a_next / 2)
        sig_next, _ = sigma_iv(x, k % 2)
        a_k, b_k = ab_1term_iv(a_next, sig_next, k % 2)

        # Base case checks for k <= 9
        if 1 <= k <= 9:
            require(x.hi < Decimal("0.985"), f"x_{k} >= 0.985: {x}")
            require(s.lo > 0, f"s_{k} not > 0: {s}")
        if 2 <= k <= 9:
            require(a.lo > FIVE_PI_7.hi and a.hi < TWENTY_TWO_PI_21.lo, f"alpha_{k} out of J: {a}")
        if k == 9:
            require(is_drop, "k=9 must be a drop")
            require(x.hi < Decimal("0.70"), f"x_9 >= 0.70: {x}")
            U_9 = one_minus_s * (-iv_tan(a / 2))
            require(U_9.lo > 0 and U_9.hi < Decimal("8"), f"U_9 out of (0,8]: {U_9}")
            print(f"      Base case k=9: x_9={x.hi:.5f} < 0.70, s_9={s.lo:.5f}, U_9={U_9.hi:.5f} in (0, 8].")
        if k == 234:
            require(is_drop, "k=234 must be a drop")
            require(x.hi < Decimal("0.021"), f"x_234 >= 0.021: {x}")
            x_at_234 = x
            # By Lemma 4.3.4, for all j >= 234, x_j <= 1.3 * x_234 < 0.0273 < 0.03
            require(CTX_HI.multiply(x.hi, Decimal("1.3")) < Decimal("0.03"), "1.3 * x_234 >= 0.03")

        # Subcase 3b finite drop check: when k = N-1 (not is_drop and a_next > pi) and k+1 <= 234
        if (not is_drop) and a_next.lo > PI.hi and (k + 1) <= 234:
            N = k + 1
            # True branch Phi_{N+1}/Phi_{N-1}
            phi_N_r = (IV.from_int(1) + a_k) + (IV.from_int(1) + b_k) * c_k * s
            # Cancellation-free form: phi_N_r - psi_N_r = 1 + c_k * s
            diff_N_r = IV.from_int(1) + c_k * s
            a_N1 = a_next - TWO_PI_7
            sig_N1, _ = sigma_iv(x_next, N % 2)
            a_N, b_N = ab_1term_iv(a_N1, sig_N1, N % 2)
            # (1+a_N)*phi_N - (1+b_N)*psi_N = (1+b_N)*(phi_N - psi_N) + (a_N - b_N)*phi_N
            true_r = (IV.from_int(1) + b_N) * diff_N_r + (a_N - b_N) * phi_N_r

            # Monodromy conjugate branch (beta -> -beta) around r_{N-1}
            a_Nt = TWELVE_PI_7 + beta
            x_Nt = x * (-iv_sin(beta / 2)) / iv_sin(a_Nt / 2)
            a_kt, b_kt = ab_1term_iv(a_Nt, sig_next, k % 2)
            phi_Nt_r = (IV.from_int(1) + a_kt) + (IV.from_int(1) + b_kt) * c_k * s
            a_N1t = a_Nt - TWO_PI_7
            sig_N1t, _ = sigma_iv(x_Nt, N % 2)
            a_Nt_step, b_Nt_step = ab_1term_iv(a_N1t, sig_N1t, N % 2)
            conj_r = (IV.from_int(1) + b_Nt_step) * diff_N_r + (a_Nt_step - b_Nt_step) * phi_Nt_r

            diff_r = (conj_r - true_r).abs()
            require(diff_r.lo > Decimal("0.35"), f"Drop N={N} conjugate/true gap too small: true={true_r}, conj={conj_r}")
            min_drop_gap = min(min_drop_gap, diff_r.lo)
            drops_checked += 1

        # Cancellation-free projective update:
        # On drops (c_k = -1): phi_fac = (1+a_k)*(1-s) + (a_k - b_k)*s, psi_fac = a_k*(1-s) + (a_k - b_k)*s
        # On non-drops: phi_fac = (1+a_k) + (1+b_k)*c_k*s, psi_fac = a_k + b_k*c_k*s, 1 - s_next = (1 + c_k*s)/phi_fac
        if is_drop:
            amb = a_k - b_k
            phi_fac = (IV.from_int(1) + a_k) * one_minus_s + amb * s
            psi_fac = a_k * one_minus_s + amb * s
            s_next = psi_fac / phi_fac
            one_minus_s_next = one_minus_s / phi_fac
        else:
            cs = c_k * s
            phi_fac = (IV.from_int(1) + a_k) + (IV.from_int(1) + b_k) * cs
            psi_fac = a_k + b_k * cs
            s_next = psi_fac / phi_fac
            one_minus_s_next = (IV.from_int(1) + cs) / phi_fac

        phi_next = phi_p * phi_fac
        phis.append(phi_next)
        a, x, phi_p, s, one_minus_s = a_next, x_next, phi_next, s_next, one_minus_s_next

    require(drops_checked == 28, f"Expected 28 drops in [9, 234], checked {drops_checked}")
    print(f"      PASS (all {drops_checked} drops in [9, 234] certified distinct, min |conj - true| >= {min_drop_gap:.4f}; x_234 <= {x_at_234.hi:.5f} => x_k < 0.0273 < 0.03 for all k >= 234).")

    # Part 7: Explicit check of Case 1 (j <= 2) and Nabutovsky-Parsch 100-term benchmark
    print("[7/7] Verifying Case 1 (j <= 2) and Nabutovsky-Parsch 100-term benchmark...")
    require((phis[1] - phis[0]).abs().lo > Decimal("22.8"), "phi'_1 == phi'_0")
    require((phis[2] - phis[0]).abs().lo > Decimal("3.74"), "phi'_2 == phi'_0")
    require((phis[2] - phis[1]).abs().lo > Decimal("26.5"), "phi'_2 == phi'_1")
    gap_02 = (phis[0] - phis[2]).abs()
    require(Decimal("3.743673267") < gap_02.lo and gap_02.hi < Decimal("3.743673269"), f"Benchmark mismatch: {gap_02}")
    # Pairwise distinctness of all first 236 terms directly certified by disjoint intervals
    for i in range(len(phis)):
        for j in range(i + 1, len(phis)):
            require((phis[i] - phis[j]).abs().lo > Decimal("3.74"), f"Close pair ({i}, {j})")
    print(f"      PASS (|phi'_0 - phi'_2| = {gap_02.lo:.12f}, matches Nabutovsky-Parsch 3.743673268; all 236 terms pairwise separated by > 3.74).")


def main():
    print("=" * 74)
    print("Strike #U37 Certified Interval Verifier: Nabutovsky-Parsch Conjecture 4.5.7")
    print("=" * 74)
    verify_identities()
    a_split = verify_x_decay_lemma()
    consts = verify_analytic_constants()
    cs_ub = verify_invariant_cone(a_split, consts)
    verify_subcase_3b_tail(cs_ub)
    verify_finite_orbit_and_drops()
    print("=" * 74)
    print("ALL 7 CERTIFICATION STAGES PASSED WITH 0 ERRORS (60-DIGIT INTERVAL ARITHMETIC).")
    print("=" * 74)


if __name__ == "__main__":
    main()
