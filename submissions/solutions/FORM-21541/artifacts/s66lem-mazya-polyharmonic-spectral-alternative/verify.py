#!/usr/bin/env python3
"""
Stdlib-only computational verification for the unconditional resolution of
Maz'ya's Problem 5.16 (FORM-21541): Spectral Alternative for Perturbed
Polyharmonic Operators L = (-Delta)^m + q(x) in L^2(R^n).

Run with:
    python -O -W error scratch/strike_u96_gemini/verify.py
"""

from fractions import Fraction
import cmath
import math
import random


def check(condition: bool, message: str) -> None:
    """Assertion helper that stays active under `python -O`."""
    if not condition:
        raise RuntimeError(f"CHECK FAILED: {message}")


def verify_lemma1_fourier_symbol_bound() -> None:
    """
    Verify Lemma 1:
        | |xi + zeta|^(2m) - |xi|^(2m) | / sqrt(1 + |xi + zeta|^(2m))
            <= C1(m, |xi|) * |zeta| + C2(m, |xi|) * |zeta|^m
    with C1(m, b) = 2*m*(b+1)^(2m-1), C2(m, b) = 2^(m-1)*(b^m + 1) + b^(2m).
    Checks both exact rational arithmetic (squared form) and multi-dimensional
    floating-point vectors covering 2m <= n, plus asymptotic sharpness.
    """
    # 1a. Exact rational verification (no floating-point rounding)
    exact_count = 0
    for m in (1, 2, 3, 4):
        for b_num, b_den in ((0, 1), (1, 5), (1, 1), (5, 2), (7, 1)):
            b = Fraction(b_num, b_den)
            c1 = 2 * m * (b + 1) ** (2 * m - 1)
            c2 = (2 ** (m - 1)) * (b ** m + 1) + b ** (2 * m)
            for z_num, z_den in (
                (1, 1000), (1, 10), (1, 2), (1, 1), (3, 2), (5, 1), (20, 1)
            ):
                z = Fraction(z_num, z_den)
                # Test extremal a = |xi + zeta| in [|b - z|, b + z]
                a_candidates = [b + z, abs(b - z), (b + z + abs(b - z)) / 2]
                rhs = c1 * z + c2 * (z ** m)
                for a in a_candidates:
                    lhs_sq_num = (a ** (2 * m) - b ** (2 * m)) ** 2
                    lhs_sq_den = 1 + a ** (2 * m)
                    check(
                        lhs_sq_num <= rhs * rhs * lhs_sq_den,
                        f"Exact Lemma 1 failed for m={m}, b={b}, z={z}, a={a}",
                    )
                    exact_count += 1

    # 1b. Multi-dimensional vector stress test (including 2m <= n)
    rng = random.Random(20261201)
    vec_count = 0
    for m in (1, 2, 3, 4, 5):
        for n in (1, 2, 4, 5, 6, 8):
            for b in (0.0, 0.01, 0.5, 1.0, 2.0, 5.0):
                xi = [b] + [0.0] * (n - 1)
                c1 = 2 * m * ((b + 1.0) ** (2 * m - 1))
                c2 = (2 ** (m - 1)) * (b ** m + 1.0) + (b ** (2 * m))
                for z_mag in (1e-6, 1e-3, 0.1, 0.99, 1.0, 1.01, 5.0, 100.0):
                    # Adversarial directions: collinear, anti-collinear, orthogonal, random
                    dirs = [
                        [1.0] + [0.0] * (n - 1),
                        [-1.0] + [0.0] * (n - 1),
                    ]
                    if n >= 2:
                        dirs.append([0.0, 1.0] + [0.0] * (n - 2))
                    for _ in range(3):
                        raw = [rng.gauss(0.0, 1.0) for _ in range(n)]
                        norm = math.sqrt(sum(x * x for x in raw))
                        if norm > 0:
                            dirs.append([x / norm for x in raw])
                    for d in dirs:
                        eta = [xi[i] + z_mag * d[i] for i in range(n)]
                        a = math.sqrt(sum(x * x for x in eta))
                        lhs = abs(a ** (2 * m) - b ** (2 * m)) / math.sqrt(1.0 + a ** (2 * m))
                        rhs = c1 * z_mag + c2 * (z_mag ** m)
                        check(
                            lhs <= rhs * (1.0 + 1e-12) + 1e-15,
                            f"Vec Lemma 1 failed: m={m}, n={n}, b={b}, z={z_mag}, lhs={lhs}, rhs={rhs}",
                        )
                        vec_count += 1

    # 1c. Asymptotic sharpness of exponents |zeta|^1 (small |zeta|) and |zeta|^m (large |zeta|)
    for m in (2, 3, 4):
        b = 1.7
        z_small = 1e-7
        a_small = b + z_small
        ratio_small = (
            abs(a_small ** (2 * m) - b ** (2 * m))
            / math.sqrt(1.0 + a_small ** (2 * m))
            / z_small
        )
        expected_small = 2 * m * (b ** (2 * m - 1)) / math.sqrt(1.0 + b ** (2 * m))
        check(
            abs(ratio_small - expected_small) / expected_small < 1e-5,
            f"Small-|zeta| linear exponent check failed for m={m}",
        )

        z_large = 1e4
        a_large = b + z_large
        ratio_large = (
            abs(a_large ** (2 * m) - b ** (2 * m))
            / math.sqrt(1.0 + a_large ** (2 * m))
            / (z_large ** m)
        )
        check(
            abs(ratio_large - 1.0) < 1e-3,
            f"Large-|zeta| power-m exponent check failed for m={m}: got {ratio_large}",
        )

    print(f"[OK] Check 1 (Lemma 1 Fourier symbol bound): {exact_count} exact + {vec_count} vector tests + sharpness passed.")


def verify_lemma2_spectral_weight() -> None:
    """
    Verify Lemma 2 lower bound:
        g_lam(t) = (t - lam)^2 / (t + 1) >= delta^2 / (lam + delta + 1)
    for all t in [0, inf) \\ [lam - delta, lam + delta], and strict monotonicity for t > lam.
    """
    count = 0
    for lam_num, lam_den in ((1, 10), (1, 1), (5, 2), (10, 1), (100, 1)):
        lam = Fraction(lam_num, lam_den)
        for frac_d in (Fraction(1, 100), Fraction(1, 5), Fraction(1, 2), Fraction(9, 10)):
            delta = lam * frac_d
            c_bound = (delta * delta) / (lam + delta + 1)
            # Sample below lam - delta and above lam + delta
            t_vals = [
                Fraction(0, 1),
                (lam - delta) / 2,
                lam - delta - Fraction(1, 10000),
                lam + delta + Fraction(1, 10000),
                lam + 2 * delta,
                2 * lam + 5,
                100 * lam + 1000,
            ]
            for t in t_vals:
                if t < 0:
                    continue
                if lam - delta <= t <= lam + delta:
                    continue
                g_val = (t - lam) ** 2 / (t + 1)
                check(
                    g_val > c_bound,
                    f"Lemma 2 bound failed: lam={lam}, delta={delta}, t={t}, g={g_val}, c={c_bound}",
                )
                count += 1
            # Verify strict monotonicity for t2 > t1 > lam
            t_inc = [lam + Fraction(k, 10) for k in (1, 2, 5, 10, 50, 200)]
            for i in range(len(t_inc) - 1):
                g1 = (t_inc[i] - lam) ** 2 / (t_inc[i] + 1)
                g2 = (t_inc[i + 1] - lam) ** 2 / (t_inc[i + 1] + 1)
                check(g2 > g1, f"Monotonicity failed for lam={lam}, t1={t_inc[i]}, t2={t_inc[i+1]}")

    print(f"[OK] Check 2 (Lemma 2 spectral weight lower bound): {count} exact rational tests passed.")


def jacobi_eigh(mat: list[list[float]], tol: float = 1e-13, max_sweeps: int = 80) -> tuple[list[float], list[list[float]]]:
    """
    Stdlib-only cyclic Jacobi eigensolver for a real symmetric n x n matrix.
    Returns (eigenvalues_sorted, eigenvectors_as_columns_V) where mat * V[:, j] = evals[j] * V[:, j].
    """
    n = len(mat)
    a = [row[:] for row in mat]
    v = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]

    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            ap = a[p]
            for q in range(p + 1, n):
                val = abs(ap[q])
                if val > max_off:
                    max_off = val
        if max_off < tol:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < tol * 0.1:
                    continue
                app = a[p][p]
                aqq = a[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q] = a[q][r] = s * arp + c * arq
                for r in range(n):
                    vrp = v[r][p]
                    vrq = v[r][q]
                    v[r][p] = c * vrp - s * vrq
                    v[r][q] = s * vrp + c * vrq

    evals = [a[i][i] for i in range(n)]
    order = sorted(range(n), key=lambda idx: evals[idx])
    evals_sorted = [evals[i] for i in order]
    v_sorted = [[v[r][i] for i in order] for r in range(n)]
    return evals_sorted, v_sorted


def build_periodic_polyharmonic_matrix(n: int, m: int, h: float, q_vec: list[float]) -> list[list[float]]:
    """
    Build the exact real symmetric matrix for L = (-Delta_h)^m + diag(q)
    on an n-point periodic 1D ring with spacing h, where (-Delta_h) has
    Fourier eigenvalues (2 * sin(pi * k / n) / h)^2.
    """
    # Construct via discrete Fourier transform so (-Delta_h)^m is exact.
    mat = [[0.0] * n for _ in range(n)]
    # First row of circulant matrix (-Delta_h)^m
    first_row = [0.0] * n
    for d in range(n):
        acc = 0.0
        for k in range(n):
            lam_k = (2.0 * math.sin(math.pi * k / n) / h) ** (2 * m)
            acc += lam_k * math.cos(2.0 * math.pi * k * d / n)
        first_row[d] = acc / n
    for i in range(n):
        for j in range(n):
            mat[i][j] = first_row[(j - i) % n]
        mat[i][i] += q_vec[i]
    return mat


def verify_discrete_form_weyl_and_spikes() -> None:
    """
    Verify Check 3:
    On finite-dimensional discrete models of L = (-Delta)^m + q (m = 2, 3) with
    tall localized spikes (M = 1e5), verify:
      (a) Exact spectral identity:
            sup_{||w||_{H1} <= 1} |Q(v, w) - lam <v, w>|
            = ||B_lam (L + I)^(1/2) v||_2
            = sqrt(sum_j ((t_j - lam)^2 / (t_j + 1)) |<v, e_j>|^2)
          to machine precision (< 1e-11).
      (b) Quantitative spectral distortion bound (Proposition 2):
            min_j |t_j - lam| / sqrt(t_j + 1) <= eps(v).
      (c) As the spike-free window grows (mu_0 -> 0), eps(v) -> 0 monotonically
          even when tall spikes make the strong operator residual ||(L - lam) v||_2
          strictly larger (>2x in the tested model) than eps(v).
    """
    n = 48
    h = 0.5
    spike_height = 1.0e5

    for m in (2, 3):
        prev_eps = None
        for window in (14, 24, 36):
            # Put tall spikes on all sites outside [0, window)
            q_vec = [0.0 if i < window else spike_height for i in range(n)]
            mat = build_periodic_polyharmonic_matrix(n, m, h, q_vec)
            evals, evecs = jacobi_eigh(mat)

            # Verify eigendecomposition residual
            for col in (0, 1, n // 2):
                lam_c = evals[col]
                vec_c = [evecs[r][col] for r in range(n)]
                res_sq = 0.0
                for r in range(n):
                    mv = sum(mat[r][c] * vec_c[c] for c in range(n))
                    res_sq += (mv - lam_c * vec_c[r]) ** 2
                check(math.sqrt(res_sq) < 1e-9 * max(1.0, abs(lam_c)), f"Jacobi residual too large for m={m}")

            # Ground state phi (smallest eigenvalue mu_0)
            mu0 = evals[0]
            check(mu0 >= -1e-11, f"Nonnegative operator had negative eigenvalue {mu0}")
            phi = [evecs[r][0] for r in range(n)]
            norm_phi = math.sqrt(sum(x * x for x in phi))
            check(abs(norm_phi - 1.0) < 1e-12, "Eigenvector not normalized")

            # Modulate phi by discrete plane wave e^{i * 2*pi*k0*j / n}
            k0 = 5
            lam_target = (2.0 * math.sin(math.pi * k0 / n) / h) ** (2 * m)
            v = [phi[j] * cmath.exp(2j * math.pi * k0 * j / n) for j in range(n)]

            # Compute spectral coefficients c_j = <v, e_j>
            coeffs = [
                sum(v[r] * evecs[r][j] for r in range(n))
                for j in range(n)
            ]

            # 1) Spectral integral formula for eps(v)
            eps_spectral = math.sqrt(
                sum(
                    ((evals[j] - lam_target) ** 2 / (evals[j] + 1.0)) * (abs(coeffs[j]) ** 2)
                    for j in range(n)
                )
            )

            # 2) Direct matrix formula: r = (L - lam) v, then eps = sqrt(<(L+I)^(-1) r, r>)
            # Since w_opt = (L + I)^(-1) (L - lam) v maximizes |Q(v,w) - lam<v,w>| / ||w||_{H1}
            lv_minus_lam = [
                sum(mat[r][c] * v[c] for c in range(n)) - lam_target * v[r]
                for r in range(n)
            ]
            op_residual = math.sqrt(sum(abs(x) ** 2 for x in lv_minus_lam))

            # Compute w_opt = (L + I)^(-1) lv_minus_lam via eigendecomposition
            r_coeffs = [
                sum(lv_minus_lam[r] * evecs[r][j] for r in range(n))
                for j in range(n)
            ]
            w_opt = [
                sum((r_coeffs[j] / (evals[j] + 1.0)) * evecs[r][j] for j in range(n))
                for r in range(n)
            ]
            # Direct form evaluation Q(v, w_opt) - lam <v, w_opt> and ||w_opt||_{H1}
            # Note Q(v, w_opt) = <L v, w_opt> since finite-dimensional
            num_direct = abs(
                sum(lv_minus_lam[r] * w_opt[r].conjugate() for r in range(n))
            )
            lw_opt = [sum(mat[r][c] * w_opt[c] for c in range(n)) for r in range(n)]
            h1_norm_w = math.sqrt(
                sum(
                    (abs(w_opt[r]) ** 2 + (lw_opt[r] * w_opt[r].conjugate()).real)
                    for r in range(n)
                )
            )
            eps_direct = num_direct / h1_norm_w

            # Verify exact identity between direct supremum and spectral integral
            check(
                abs(eps_direct - eps_spectral) <= 1e-10 * max(1.0, eps_spectral),
                f"Form-Weyl identity mismatch: direct={eps_direct}, spectral={eps_spectral}",
            )

            # Verify quantitative spectral gap bound: min_j |t_j - lam|/sqrt(t_j + 1) <= eps_spectral
            min_dist = min(abs(t - lam_target) / math.sqrt(t + 1.0) for t in evals)
            check(
                min_dist <= eps_spectral + 1e-12,
                f"Spectral gap bound violated: min_dist={min_dist}, eps={eps_spectral}",
            )

            # Verify that tall spikes make strong operator residual MUCH larger than form-domain defect
            check(
                op_residual > 2.0 * eps_spectral,
                f"Expected strong operator residual ({op_residual}) >> form defect ({eps_spectral}) with spikes",
            )

            if prev_eps is not None:
                check(
                    eps_spectral < prev_eps,
                    f"Expected eps_spectral to shrink as window grows: {eps_spectral} vs {prev_eps}",
                )
            prev_eps = eps_spectral

    print("[OK] Check 3 (Discrete (-Delta)^m + tall-spike matrix model, m=2,3): form-Weyl identity, gap bound & shrinkage passed.")


def simpson_integrate(func, a: float, b: float, steps: int = 2000) -> float:
    """Composite Simpson's rule on [a, b] with an even number of subintervals."""
    if steps % 2 != 0:
        steps += 1
    h = (b - a) / steps
    total = func(a) + func(b)
    for i in range(1, steps):
        x = a + i * h
        total += (4.0 if i % 2 == 1 else 2.0) * func(x)
    return total * (h / 3.0)


def c2_spline_cutoff(t: float) -> tuple[float, float, float]:
    """
    C^2 cutoff g(t) with g = 1 for t <= 1/4, g = 0 for t >= 3/4,
    using the quintic Hermite polynomial p(u) = 1 - 10 u^3 + 15 u^4 - 6 u^5
    on u = (t - 0.25) / 0.5. Returns (g(t), g'(t), g''(t)).
    """
    if t <= 0.25:
        return (1.0, 0.0, 0.0)
    if t >= 0.75:
        return (0.0, 0.0, 0.0)
    u = 2.0 * (t - 0.25)
    g = 1.0 - 10.0 * (u ** 3) + 15.0 * (u ** 4) - 6.0 * (u ** 5)
    dg_du = -30.0 * (u ** 2) + 60.0 * (u ** 3) - 30.0 * (u ** 4)
    d2g_du2 = -60.0 * u + 180.0 * (u ** 2) - 120.0 * (u ** 3)
    return (g, 2.0 * dg_du, 4.0 * d2g_du2)


def verify_crushed_ice_capacitary_cutoffs() -> None:
    """
    Verify Check 4:
    Explicit radial biharmonic cutoff energies ||Delta theta_r||_{L^2(R^n)}^2
    in the subcritical (m=2, n=5) and critical (m=2, n=4) dimensions,
    confirming Section 6's crushed-ice tall-spike construction.
    """
    # 4a. Subcritical case: m = 2, n = 5 (2m < n).
    # Surface area of S^4 is 8 * pi^2 / 3.
    omega4 = 8.0 * (math.pi ** 2) / 3.0
    ratios_n5 = []
    for r in (1e-1, 1e-2, 1e-3, 1e-4):
        R = 2.0 * r

        def integrand_n5(s: float) -> float:
            t = s / R
            _, gp, gpp = c2_spline_cutoff(t)
            # Radial Laplacian in R^5: u''(s) + (4/s) u'(s)
            lap = (gpp / (R * R)) + (4.0 / s) * (gp / R)
            return omega4 * (lap * lap) * (s ** 4)

        energy = simpson_integrate(integrand_n5, 0.25 * R, 0.75 * R, steps=1000)
        ratios_n5.append(energy / r)

    for ratio in ratios_n5[1:]:
        check(
            abs(ratio - ratios_n5[0]) / ratios_n5[0] < 1e-9,
            f"n=5 scaling energy/r not constant: {ratios_n5}",
        )

    # 4b. Critical case: m = 2, n = 4 (2m = n).
    # Logarithmic cutoff theta(s) = g(log(s/r) / Lambda), Lambda = log(R/r).
    # Exact asymptotic: ||Delta theta||_{L^2(R^4)}^2 = (8*pi^2 / Lambda) * int_0^1 (g'(t))^2 dt + O(Lambda^-2).
    omega3 = 2.0 * (math.pi ** 2)
    int_gp_sq = simpson_integrate(lambda t: c2_spline_cutoff(t)[1] ** 2, 0.25, 0.75, steps=1000)
    # Exact value of int_{1/4}^{3/4} (g'(t))^2 dt = 2 * int_0^1 (-30 u^2(1-u)^2)^2 du = 2 * 900 * (4!*4!/9!) = 20/7
    check(abs(int_gp_sq - 20.0 / 7.0) < 1e-11, f"Exact integral of (g')^2 mismatch: {int_gp_sq}")
    expected_leading = 8.0 * (math.pi ** 2) * (20.0 / 7.0)

    prev_err = None
    for lam_log in (10.0, 50.0, 200.0, 1000.0):
        # Change variables to t = log(s/r) / lam_log, ds/s = lam_log dt.
        # Delta theta = (g''(t)/lam_log^2 + 2*g'(t)/lam_log) / s^2
        # Integral = omega3 * lam_log * int_0^1 (g''(t)/lam_log^2 + 2*g'(t)/lam_log)^2 dt
        def integrand_n4(t: float) -> float:
            _, gp, gpp = c2_spline_cutoff(t)
            val = (gpp / (lam_log * lam_log)) + (2.0 * gp / lam_log)
            return omega3 * lam_log * (val * val)

        energy = simpson_integrate(integrand_n4, 0.25, 0.75, steps=1000)
        scaled = lam_log * energy
        rel_err = abs(scaled - expected_leading) / expected_leading
        if prev_err is not None:
            check(rel_err < prev_err, f"Critical n=4 asymptotic not converging: {rel_err} vs {prev_err}")
        prev_err = rel_err
    check(prev_err is not None and prev_err < 1e-4, f"Critical n=4 leading constant error too large: {prev_err}")

    print("[OK] Check 4 (Crushed-ice radial cutoffs, m=2, n=4 & n=5): exact O(r) and O(1/log(R/r)) decay passed.")


def verify_sharpness_sign_changing_potential() -> None:
    """
    Verify Check 5 (Section 7):
    When q is allowed to change sign, q_alpha(x) = c0 - alpha * 1_{[-1, 1]}(x)
    admits a unique alpha_* > 0 where 0 is an isolated ground-state eigenvalue
    strictly below the bulk threshold c0 > 0, breaking the spectral alternative.
    """
    n = 48
    h = 0.5
    c0 = 2.0
    well_width = 6  # localized negative well

    def min_eig(alpha: float) -> tuple[float, float]:
        q_vec = [c0 - alpha if i < well_width else c0 for i in range(n)]
        mat = build_periodic_polyharmonic_matrix(n, 2, h, q_vec)
        evals, _ = jacobi_eigh(mat)
        return evals[0], evals[1]

    e0_lo, _ = min_eig(0.0)
    e0_hi, _ = min_eig(10.0)
    check(e0_lo > 1.99 and e0_hi < -1.0, f"Unexpected bracket for sign-changing well: {e0_lo}, {e0_hi}")

    lo, hi = 0.0, 10.0
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        val, _ = min_eig(mid)
        if val > 0.0:
            lo = mid
        else:
            hi = mid
    alpha_star = 0.5 * (lo + hi)
    e0, e1 = min_eig(alpha_star)
    check(abs(e0) < 1e-10, f"Failed to tune eigenvalue to 0: e0={e0}")
    check(e1 > 1.5, f"Expected isolated eigenvalue 0 strictly below bulk spectrum: e1={e1}")

    print(f"[OK] Check 5 (Sharpness counterexample, sign-changing q): alpha_*={alpha_star:.6f}, e0={e0:.2e}, e1={e1:.4f} passed.")


def main() -> None:
    verify_lemma1_fourier_symbol_bound()
    verify_lemma2_spectral_weight()
    verify_discrete_form_weyl_and_spikes()
    verify_crushed_ice_capacitary_cutoffs()
    verify_sharpness_sign_changing_potential()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
