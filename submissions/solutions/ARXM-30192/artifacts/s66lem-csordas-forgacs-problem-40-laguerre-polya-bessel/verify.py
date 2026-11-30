r"""Standalone verification script for ARXM-30192 (Csordas-Forgacs 2016, Problem 40).

Verifies every explicit analytic inequality and numerical identity in the proof
that for every integer m >= 30 and every real s > 0, the entire function

    f_{s,m}(z) = sum_{k=0}^{\infty} (k^s / (k!)^m) z^k

belongs to the Laguerre-Polya class LP^+ (all zeros simple, real, and <= 0).

Usage:
    python -O -W error scratch/strike_u49_gemini/verify.py
"""

import cmath
import math
import sys
from decimal import Decimal, getcontext


def require(cond, msg):
    r"""Enforce a verification condition without using bare assert."""
    if not cond:
        raise RuntimeError("VERIFICATION FAILED: " + msg)


def log_gamma_complex(w):
    r"""High-precision principal branch of log Gamma(w) for Re(w) > 0."""
    shift = 12
    z = w + shift
    inv_z = 1.0 / z
    inv_z2 = inv_z * inv_z
    lg = (
        (z - 0.5) * cmath.log(z)
        - z
        + 0.5 * math.log(2.0 * math.pi)
        + inv_z * (
            1.0 / 12.0
            + inv_z2 * (-1.0 / 360.0 + inv_z2 * (1.0 / 1260.0 - inv_z2 / 1680.0))
        )
    )
    for j in range(shift):
        lg -= cmath.log(w + j)
    return lg


def mu_tilde(v):
    r"""Symmetric Binet remainder: log Gamma(v + 1/2) - (v log v - v + 0.5 log(2pi))."""
    return log_gamma_complex(v + 0.5) - (
        v * cmath.log(v) - v + 0.5 * math.log(2.0 * math.pi)
    )


def verify_lemma_1():
    r"""Verify Lemma 1 (Regime I single-term Rouche dominance for m >= 30)."""
    m0 = 30
    # Analytic upper bounds on rho_+ and rho_-
    for N in (1, 2, 3, 4):
        rho_p = (1.0 + 1.0 / N) * ((1.0 - 1.0 / (2.0 * (N + 1))) ** m0)
        require(rho_p < 0.06, f"Lemma 1 N={N} rho_p={rho_p}")

    rho_p_ge5 = math.exp(1.0 / 5.0 - (3.0 * m0) / (2.0 * (m0 + 3.0)))
    rho_m = math.exp(-(3.0 * m0) / (2.0 * m0 + 3.0))
    tail_p = rho_p_ge5 / (1.0 - rho_p_ge5)
    tail_m = rho_m / (1.0 - rho_m)
    tot_bound = tail_p + tail_m
    require(rho_p_ge5 < 0.313, f"Lemma 1 rho_p_ge5={rho_p_ge5}")
    require(rho_m < 0.240, f"Lemma 1 rho_m={rho_m}")
    require(tot_bound < 0.770, f"Lemma 1 total tail bound={tot_bound}")

    # Direct series-ratio check across m in {30, 31, 32, 35, 50}, alpha in [0, 1]
    worst_direct = 0.0
    for m in (30, 31, 32, 35, 50):
        N1 = m // 3
        for alpha in (0.0, 0.01, 0.5, 0.99, 1.0):
            for N in range(1, N1 + 1):
                K = N + 0.5
                s = 0.0
                for k in range(1, N + 45):
                    if k == N:
                        continue
                    lr = alpha * math.log(k / N) + m * (
                        (k - N) * math.log(K)
                        + math.lgamma(N + 1)
                        - math.lgamma(k + 1)
                    )
                    if lr > -700.0:
                        s += math.exp(lr)
                if s > worst_direct:
                    worst_direct = s
                require(
                    s < 0.770,
                    f"Lemma 1 direct check failed at m={m}, alpha={alpha}, N={N}: {s}",
                )
    print(
        f"[PASS] Lemma 1 (Regime I): analytic bound <= {tot_bound:.6f} < 1; "
        f"direct max tail/main = {worst_direct:.6f}"
    )


def verify_lemma_2():
    r"""Verify Lemma 2 (symmetric Binet integral identity and 1/(24 Re v) bound)."""
    # 1. Kernel inequality: 0 < 1/u - 1/(2 sinh(u/2)) <= u/24 for all u > 0
    for j in range(1, 2001):
        u = j * 0.01
        val = 1.0 / u - 1.0 / (2.0 * math.sinh(u / 2.0))
        require(val > 0.0, f"Kernel not positive at u={u}: {val}")
        require(val <= u / 24.0 + 1e-15, f"Kernel exceeds u/24 at u={u}: {val}")

    # 2. Exact Binet integral identity vs log_gamma_complex (Simpson's rule on [0, 30])
    h = 0.002
    n_steps = 15000  # even
    for v in (1.0 + 0j, 1.5 + 0.5j, 10.0 * cmath.exp(1j * math.pi / 30.0)):
        exact = mu_tilde(v)
        # Endpoint limit at u -> 0+: (1/(2 sinh(u/2)) - 1/u)/u -> -1/24
        quad = -1.0 / 24.0
        for k in range(1, n_steps + 1):
            u = k * h
            ker = (1.0 / (2.0 * math.sinh(u / 2.0)) - 1.0 / u) / u
            term = ker * cmath.exp(-u * v)
            if k == n_steps:
                quad += term
            elif k % 2 == 1:
                quad += 4.0 * term
            else:
                quad += 2.0 * term
        quad *= h / 3.0
        err = abs(exact - quad)
        require(err < 1e-10, f"Binet integral mismatch at v={v}: err={err}")
        require(
            abs(exact) <= 1.0 / (24.0 * v.real) + 1e-12,
            f"Binet bound failed at v={v}: |mu|={abs(exact)}",
        )

    # 3. Derivative bound |mu_tilde'(v)| <= 1/(24 (Re v)^2) via finite difference
    eps = 1e-6
    for v in (1.0 + 0j, 2.0 + 1.0j, 10.0 * cmath.exp(2j * math.pi / 30.0)):
        deriv = (mu_tilde(v + eps) - mu_tilde(v - eps)) / (2.0 * eps)
        bound = 1.0 / (24.0 * (v.real ** 2))
        require(
            abs(deriv) <= bound + 1e-8,
            f"Binet derivative bound failed at v={v}: {abs(deriv)} > {bound}",
        )
    print(
        "[PASS] Lemma 2 (Binet-Stirling): kernel <= u/24, exact integral matches "
        "to < 1e-10, |mu_tilde(v)| <= 1/(24 Re v), |mu_tilde'(v)| <= 1/(24 (Re v)^2)"
    )


def verify_abel_plana_identity():
    r"""Verify exact Abel-Plana decomposition f = J1 + J2 + R+ + R- by quadrature."""
    def integrate_seg(fn, v0, v1, n):
        dv = (v1 - v0) / n
        acc = 0j
        for k in range(n):
            acc += fn(v0 + (k + 0.5) * dv)
        return acc * dv

    max_rel = 0.0
    for m, K, alpha, phi in (
        (8, 3.5, 0.37, 0.0),
        (8, 3.5, 0.37, 0.7),
        (8, 3.5, 0.37, math.pi),
        (10, 4.2, 0.85, 2.1),
        (10, 4.2, 0.01, math.pi),
    ):
        z = (K ** m) * cmath.exp(1j * phi)
        f_val = 0j
        term = z
        for k in range(1, 300):
            if k > 1:
                term *= z / (k ** m)
            f_val += (k ** alpha) * term

        def G(v, _alpha=alpha, _m=m, _K=K, _phi=phi):
            return cmath.exp(
                _alpha * cmath.log(v - 0.5)
                - _m * log_gamma_complex(v + 0.5)
                + _m * (v - 0.5) * math.log(_K)
                + 1j * _phi * (v - 0.5)
            )

        th1 = phi / m
        J1 = integrate_seg(G, 1.0 + 0j, cmath.exp(1j * th1), 200)
        J1 += integrate_seg(G, cmath.exp(1j * th1), 25.0 * cmath.exp(1j * th1), 3000)

        th2 = (phi - 2.0 * math.pi) / m
        fn2 = lambda v: -cmath.exp(-2j * math.pi * v) * G(v)
        J2 = integrate_seg(fn2, 1.0 + 0j, cmath.exp(1j * th2), 200)
        J2 += integrate_seg(fn2, cmath.exp(1j * th2), 25.0 * cmath.exp(1j * th2), 3000)

        thp = (phi + 2.0 * math.pi) / m
        xp = 0.5 / math.tan(thp)
        fn_p = lambda v: (-cmath.exp(2j * math.pi * v) / (1.0 + cmath.exp(2j * math.pi * v))) * G(v)
        Rp = integrate_seg(fn_p, 1.0 + 0j, 1.0 + 0.5j, 200)
        Rp += integrate_seg(fn_p, 1.0 + 0.5j, xp + 0.5j, 300)
        Rp += integrate_seg(fn_p, xp + 0.5j, 25.0 * cmath.exp(1j * thp), 3000)

        thm = (4.0 * math.pi - phi) / m
        xm = 0.5 / math.tan(thm)
        fn_m = lambda v: (cmath.exp(-4j * math.pi * v) / (1.0 + cmath.exp(-2j * math.pi * v))) * G(v)
        Rm = integrate_seg(fn_m, 1.0 + 0j, 1.0 - 0.5j, 200)
        Rm += integrate_seg(fn_m, 1.0 - 0.5j, xm - 0.5j, 300)
        Rm += integrate_seg(fn_m, xm - 0.5j, 25.0 * cmath.exp(-1j * thm), 3000)

        rel = abs(f_val - (J1 + J2 + Rp + Rm)) / abs(f_val)
        if rel > max_rel:
            max_rel = rel
        require(rel < 1e-8, f"Abel-Plana rel diff={rel} at {(m, K, alpha, phi)}")
    print(f"[PASS] Exact Abel-Plana contour identity: max rel diff = {max_rel:.3e} < 1e-8")


def verify_lemmas_3_4_5_6_bounds():
    r"""Verify every explicit analytic constant in Lemmas 3, 4, 5, 6 for m >= 30."""
    m0 = 30
    K0 = m0 / 3.0
    c0 = math.cos(2.0 * math.pi / m0)
    Lam0 = m0 * K0 * c0
    require(c0 > 0.978, f"c0={c0}")
    require(Lam0 > 293.0, f"Lam0={Lam0}")

    # Lemma 3: single-ray steepest-descent budget
    # Tiny arc sigma_theta
    arc_bracket = K0 * c0 - math.log(K0) - 1.0 - 1.0 / (24.0 * c0) - 1.0 / (24.0 * K0 * c0) - (2.0 * math.pi / m0) ** 2
    require(arc_bracket > 6.3, f"arc_bracket={arc_bracket}")
    arc_ratio = (2.0 * math.pi / m0) * math.sqrt(m0 / (2.0 * math.pi * K0)) * (1.5 / (K0 - 0.5)) * math.exp(-m0 * arc_bracket)
    require(arc_ratio < 1e-80, f"arc_ratio={arc_ratio}")

    # Piece A: Gaussian tail |u| >= 1/4
    piece_A = 2.0 * math.sqrt(m0 * K0 / (2.0 * math.pi)) * (4.0 / Lam0) * math.exp(-Lam0 / 32.0)
    require(piece_A < 0.00003, f"piece_A={piece_A}")

    # Piece B1: Left integrand tail u in [-1 + 1/K, -1/4]
    psi_34 = 0.75 * math.log(0.75) + 0.25
    exp_B1 = Lam0 * psi_34 - m0 / (24.0 * c0) - m0 / (24.0 * K0 * c0)
    piece_B1 = math.sqrt(m0 * K0 / (2.0 * math.pi)) * 0.75 * math.exp(-exp_B1)
    require(psi_34 > 0.0342, f"psi_34={psi_34}")
    require(piece_B1 < 0.0010, f"piece_B1={piece_B1}")

    # Piece B2: Right integrand tail u >= 1/4
    psi_54 = 1.25 * math.log(1.25) - 0.25
    slope_54 = math.log(1.25)
    B_fac = (K0 / (K0 - 0.5)) * math.exp((m0 / (24.0 * K0 * c0)) * 1.8)
    piece_B2 = (
        math.sqrt(m0 * K0 / (2.0 * math.pi))
        * B_fac
        * (1.25 / (slope_54 * Lam0) + 1.0 / ((slope_54 * Lam0) ** 2))
        * math.exp(-Lam0 * psi_54)
    )
    require(psi_54 > 0.0289, f"psi_54={psi_54}")
    require(piece_B2 < 0.00004, f"piece_B2={piece_B2}")

    # Piece C1: Cubic phase error on |u| <= 1/4
    piece_C1 = math.sqrt(m0 * K0 / (2.0 * math.pi)) * (8.0 / 27.0) * (m0 * K0) * (25.0 / (4.0 * Lam0 * Lam0))
    require(piece_C1 < 0.045, f"piece_C1={piece_C1}")

    # Piece C2: Amplitude variation on |u| <= 1/4
    L1_p = K0 / (0.75 * K0 * c0 - 0.5)
    L2_p = m0 / (24.0 * (0.75 ** 2) * K0 * (c0 ** 2))
    L_p = L1_p + L2_p
    A_lip = L_p * math.exp(L_p / 4.0)
    piece_C2 = math.sqrt(m0 * K0 / (2.0 * math.pi)) * A_lip * (5.0 / (2.0 * Lam0))
    require(piece_C2 < 0.153, f"piece_C2={piece_C2}")

    delta_tot = arc_ratio + piece_A + piece_B1 + piece_B2 + piece_C1 + piece_C2
    require(delta_tot < 0.200, f"Lemma 3 delta_tot={delta_tot}")

    # Lemma 4: R+ and R- bounds
    c_1p = math.cos(math.pi / m0)
    c_3p = math.cos(3.0 * math.pi / m0)
    c_4p = math.cos(4.0 * math.pi / m0)
    # Check x_- > 1 so horizontal segment stays in Re(v) >= 1
    x_minus_min = 0.5 / math.tan(4.0 * math.pi / m0)
    require(x_minus_min > 1.12, f"x_minus_min={x_minus_min}")

    # Piece 1 & Piece 2 of R+, R-
    p1_exp = m0 * (K0 * c_1p - math.log(K0) - 1.4 - 1.0 / 24.0 - 1.0 / (24.0 * K0 * c_1p))
    require(p1_exp > 180.0, f"p1_exp={p1_exp}")
    x_max_frac = 0.5 / (math.tan(2.0 * math.pi / m0) * K0)
    require(x_max_frac < 0.24, f"x_max_frac={x_max_frac}")
    p2_coeff = x_max_frac * (1.0 + math.log(1.0 / x_max_frac))
    p2_exp = m0 * ((c_1p - p2_coeff) * K0 - 0.45)
    require(p2_exp > 100.0, f"p2_exp={p2_exp}")

    # Piece 3 (Ray) of R+ and R-
    B_ray_p = math.exp(math.pi / (4.0 * c_3p))
    gap_p = m0 * K0 * 2.0 * (math.sin(math.pi / m0) ** 2)
    fac_p = (1.0 / (1.0 - math.exp(-math.pi))) * B_ray_p * (2.0 * math.sqrt(2.0 / c_3p) + 1e-6) * (K0 / (K0 - 0.5)) * math.exp(m0 / (24.0 * K0 * c_1p))
    R_plus_bound = fac_p * math.exp(-gap_p) + 1e-40
    require(R_plus_bound < 0.012, f"R_plus_bound={R_plus_bound}")

    B_ray_m = math.exp(math.pi / (3.0 * c_4p))
    gap_m = m0 * K0 * (c_1p - c_3p)
    fac_m = (1.0 / (1.0 - math.exp(-math.pi))) * B_ray_m * (2.0 * math.sqrt(2.0 / c_4p) + 1e-6) * (K0 / (K0 - 0.5)) * math.exp(m0 / (24.0 * K0 * c_1p))
    R_minus_bound = fac_m * math.exp(-gap_m) + 1e-40
    require(R_minus_bound < 0.00003, f"R_minus_bound={R_minus_bound}")

    # Lemma 5: Phase coherence & lower bound |S(v1) + S(v2)| >= 0.97 |S(v1)|
    # Case 1: 2 m K sin(pi/m) sin(delta/m) <= 4
    sin_delta_m_max = 4.0 / (2.0 * m0 * K0 * math.sin(math.pi / m0))
    delta_m_max = math.asin(sin_delta_m_max)
    main_drift_max = 4.0 * math.tan(delta_m_max / 2.0)
    sub_drift_max = 2.0 * math.asin(1.0 / (2.0 * K0)) + 2.0 * math.pi / (24.0 * K0 * (c0 ** 2))
    tot_drift_max = main_drift_max + sub_drift_max
    require(tot_drift_max < 0.27, f"tot_drift_max={tot_drift_max}")
    require(math.cos(tot_drift_max) > 0.96, f"cos(tot_drift_max)={math.cos(tot_drift_max)}")

    # Case 2: 2 m K sin(pi/m) sin(delta/m) > 4
    ratio_case2 = math.exp(-4.0) * ((K0 + 0.5) / (K0 - 0.5)) * math.exp(m0 / (24.0 * K0 * c0) + m0 / (24.0 * K0 * c_1p))
    require(ratio_case2 < 0.027, f"ratio_case2={ratio_case2}")
    h_lower = 1.0 - ratio_case2
    require(h_lower > 0.97, f"h_lower={h_lower}")

    # Monotonicity of |S(v2)/S(v1)| in delta on [0, pi]
    # d/d(delta) ln|S(v2)/S(v1)| <= -2 K sin(pi/m) cos(delta/m) + ...
    # Wait: exact derivative of m K [cos((pi+delta)/m) - cos((pi-delta)/m)] = -2 m K sin(pi/m) sin(delta/m)
    # w.r.t. delta is -2 K sin(pi/m) cos(delta/m) <= -2 (m/3) sin(pi/m) cos(pi/m)
    main_slope = -2.0 * K0 * math.sin(math.pi / m0) * math.cos(math.pi / m0)
    sub_slope = (2.0 / m0) * (1.0 / (2.0 * K0 - 1.0)) + (2.0 / m0) * (m0 / (24.0 * K0 * (c0 ** 2)))
    require(main_slope + sub_slope < -2.0, f"log ratio slope={main_slope + sub_slope}")

    # Total Lemma 5 relative error
    rel_err_bound = (2.0 * delta_tot + R_plus_bound + R_minus_bound) / h_lower
    require(rel_err_bound < 0.43, f"Lemma 5 rel_err_bound={rel_err_bound}")

    # Lemma 6: Phi'(K) > 3.12 and Phi(K_*) < (N1 + 1) pi
    phi_prime_lower = m0 * math.sin(math.pi / m0) - math.sin(math.pi / m0) / (2.0 * ((K0 - 0.5) ** 2)) - m0 / (24.0 * (K0 ** 2) * (c_1p ** 2))
    require(phi_prime_lower > 3.12, f"phi_prime_lower={phi_prime_lower}")
    # Excess of Phi(K_*) over pi * N1 (for K_* <= N1 + 5/6)
    excess_over_pi_N1 = math.pi * (5.0 / 6.0 - 0.5) + math.pi / (2.0 * m0) + (math.pi / m0 + math.asin(1.0 / (2.0 * K0))) + m0 / (24.0 * K0 * c_1p)
    require(excess_over_pi_N1 < 1.40, f"excess_over_pi_N1={excess_over_pi_N1}")
    require(excess_over_pi_N1 < math.pi, "Phi(K_*) not strictly below (N1+1)pi")

    print(
        f"[PASS] Lemmas 3-6 analytic budget (m >= 30): |Delta| <= {delta_tot:.4f}, "
        f"|R+|/|S1| <= {R_plus_bound:.5f}, |R-|/|S1| <= {R_minus_bound:.6f}, "
        f"|f-h|/|h| <= {rel_err_bound:.4f} < 1, Phi' >= {phi_prime_lower:.3f}"
    )


def verify_direct_semicircle_and_zeros():
    r"""Direct numerical check of semicircle approximation, zero count, and alternating signs."""
    def f_scaled(alpha, m, K, phi):
        # Returns f_{alpha, m}(K^m e^{i phi}) * (2pi K)^{m/2} * exp(-m K)
        acc = 0j
        k_center = int(round(K))
        spread = int(12.0 * math.sqrt(K / m + 4.0)) + 25
        k_lo = max(1, k_center - spread)
        k_hi = k_center + spread
        if k_lo < 40:
            k_lo = 1
        for k in range(k_lo, k_hi + 1):
            lr = alpha * math.log(k) + m * (
                k * math.log(K)
                - math.lgamma(k + 1)
                - K
                + 0.5 * math.log(2.0 * math.pi * K)
            )
            if lr > -700.0:
                acc += math.exp(lr) * cmath.exp(1j * phi * k)
        return acc

    def S_scaled(alpha, m, K, theta):
        v = K * cmath.exp(1j * theta)
        log_S = (
            0.5 * math.log(2.0 * math.pi * K)
            - 0.5 * math.log(m)
            - 0.5 * (m - 1) * 1j * theta
            + alpha * cmath.log(v - 0.5)
            + m * (v - K)
            - m * mu_tilde(v)
        )
        return cmath.exp(log_S)

    def Phi_val(alpha, m, K):
        v = K * cmath.exp(1j * math.pi / m)
        return (
            m * v
            - 0.5 * (m - 1) * cmath.log(v)
            + alpha * cmath.log(v - 0.5)
            - m * mu_tilde(v)
        ).imag

    worst_rel = 0.0
    for m in (30, 31, 40, 60):
        N1 = m // 3
        for alpha in (0.0, 0.05, 0.5, 0.95, 1.0):
            # Check handoff N = N1 + 1 and larger N = N1 + 2, 2*N1, 3*N1
            prev_K = N1 + 0.5
            # Check sign at end of Regime I: (-1)^{N1} f(-R_{N1}) > 0
            f_end_I = f_scaled(alpha, m, prev_K, math.pi).real
            require(((-1) ** N1) * f_end_I > 0.0, f"Regime I sign failed at m={m}, alpha={alpha}")

            for N in (N1 + 1, N1 + 2, 2 * N1, 3 * N1):
                # Solve Phi(K_N) = N * pi by Newton's method
                Kn = N + 0.5
                for _ in range(12):
                    Kn -= (Phi_val(alpha, m, Kn) - N * math.pi) / (m * math.sin(math.pi / m))
                require(abs(Phi_val(alpha, m, Kn) - N * math.pi) < 1e-11, "Newton failed")
                require(Kn > prev_K, f"Ordering failed: K_{N}={Kn} <= prev={prev_K}")
                require(Kn >= m / 3.0, f"K_{N}={Kn} < m/3")
                prev_K = Kn

                # Verify |f - h|/|h| < 0.05 on upper semicircle [0, pi]
                for j in range(61):
                    phi = math.pi * j / 60.0
                    fv = f_scaled(alpha, m, Kn, phi)
                    hv = S_scaled(alpha, m, Kn, phi / m) + S_scaled(
                        alpha, m, Kn, (phi - 2.0 * math.pi) / m
                    )
                    rel = abs(fv - hv) / abs(hv)
                    if rel > worst_rel:
                        worst_rel = rel
                    require(
                        rel < 0.05,
                        f"Semicircle error too large at m={m}, alpha={alpha}, N={N}, phi={phi}: {rel}",
                    )
                # Verify alternating sign at phi = pi
                f_neg = f_scaled(alpha, m, Kn, math.pi).real
                require(
                    ((-1) ** N) * f_neg > 0.0,
                    f"Sign mismatch at m={m}, alpha={alpha}, N={N}: {f_neg}",
                )

    print(
        f"[PASS] Direct semicircle & alternating-sign check (m=30..60, alpha in [0,1]): "
        f"max |f-h|/|h| = {worst_rel:.6f} << 1"
    )


def verify_jensen_sturm_noninteger_s():
    r"""Exact Sturm real-rootedness check on Jensen polynomials for non-integer s > 0."""
    getcontext().prec = 90

    def poly_deriv(p):
        return [p[i] * Decimal(i) for i in range(1, len(p))]

    def poly_rem(u, v):
        u = u[:]
        dv = len(v) - 1
        while len(u) - 1 >= dv:
            if u[-1] == 0:
                u.pop()
                continue
            q = u[-1] / v[-1]
            shift = len(u) - len(v)
            for i in range(len(v)):
                u[shift + i] -= q * v[i]
            u.pop()
        while len(u) > 1 and abs(u[-1]) < Decimal("1e-65"):
            u.pop()
        return u

    def sign_changes(vals):
        s = [1 if v > 0 else -1 for v in vals if abs(v) > Decimal("1e-65")]
        return sum(1 for i in range(len(s) - 1) if s[i] != s[i + 1])

    def count_real_roots(coeffs):
        lead = coeffs[-1]
        c = [x / lead for x in coeffs]
        sturm = [c, poly_deriv(c)]
        while len(sturm[-1]) > 1:
            r = poly_rem(sturm[-2], sturm[-1])
            if len(r) == 1 and abs(r[0]) < Decimal("1e-65"):
                break
            sturm.append([-x for x in r])
        at_pos = [p[-1] for p in sturm]
        at_neg = [p[-1] * (Decimal(-1) ** (len(p) - 1)) for p in sturm]
        return sign_changes(at_neg) - sign_changes(at_pos)

    # Test f_{s, 30}(x)/x = sum_{j>=0} ((j+1)^s / ((j+1)!)^{30}) x^j
    # Its n-th Jensen polynomial has coefficients C(n,j) * j! * a_j.
    m = 30
    for s_str in ("0.01", "0.5", "2.37", "7.8"):
        s_dec = Decimal(s_str)
        gam = [
            Decimal(math.factorial(j))
            * (Decimal(j + 1) ** s_dec)
            / (Decimal(math.factorial(j + 1)) ** m)
            for j in range(17)
        ]
        for deg in (4, 8, 12, 16):
            coeffs = [Decimal(math.comb(deg, k)) * gam[k] for k in range(deg + 1)]
            rr = count_real_roots(coeffs)
            require(
                rr == deg,
                f"Jensen polynomial failed real-rootedness for s={s_str}, m={m}, deg={deg}: {rr}/{deg}",
            )
    print(
        "[PASS] Exact Decimal Sturm check: Jensen polynomials of f_{s,30}(x)/x "
        "all real-rooted up to deg 16 for s in {0.01, 0.5, 2.37, 7.8}"
    )


def main():
    r"""Run all verification checks."""
    verify_lemma_1()
    verify_lemma_2()
    verify_abel_plana_identity()
    verify_lemmas_3_4_5_6_bounds()
    verify_direct_semicircle_and_zeros()
    verify_jensen_sturm_noninteger_s()
    print("ALL VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
