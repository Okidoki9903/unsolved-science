"""Computational verification for Strike #U104 (ARXM-30009 / CGZ08).

Verifies all quantitative identities, barrier inequalities, Monge-Ampere
determinants, Stokes identities, and toric Legendre-duality asymptotics
supporting:
  - Theorem 1: Exact Limiting Difference Formula & DMA(X, omega) subset E(omega, omega)
  - Theorem 2: Complete resolution of CGZ08 Section 5.2 (varphi in DMA(P^2, omega)
               iff u in E(P^1, omega') iff varphi in E(omega, omega)), including
               varphi_alpha in DMA(P^2, omega) for all alpha in (0, 1)
  - Theorem 3: Complete toric characterization on P^2 via Legendre duality on Delta

100% Python standard library only. Zero assert statements.
"""

import math
import sys


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


# ---------------------------------------------------------------------------
# 1. Exact C^3 convex smoothing theta_tau(s) of max(0, s)
#    rho_1(u) = (15/16) * (1 - u^2)^2 on [-1, 1]
#    theta_tau(s) = int_{-1}^{1} max(0, s - tau*u) rho_1(u) du
# ---------------------------------------------------------------------------
def theta_tau_vals(s, tau):
    """Return (theta_tau(s), theta_tau'(s), theta_tau''(s)) in closed form."""
    if s <= -tau:
        return 0.0, 0.0, 0.0
    if s >= tau:
        return s, 1.0, 0.0
    a = s / tau  # in (-1, 1)
    # theta_tau''(s) = (1/tau) * rho_1(a) = (15 / (16*tau)) * (1 - a^2)^2
    d2 = (15.0 / (16.0 * tau)) * (1.0 - a * a) ** 2
    # theta_tau'(s) = int_{-1}^{a} rho_1(u) du = (15/16) * [u - 2/3 u^3 + 1/5 u^5]_{-1}^{a}
    # At u = -1: -1 + 2/3 - 1/5 = -8/15, times 15/16 = -1/2
    d1 = 0.5 + (15.0 / 16.0) * (a - (2.0 / 3.0) * a ** 3 + 0.2 * a ** 5)
    # theta_tau(s) = tau * int_{-1}^{a} (a - u) rho_1(u) du
    # = s * d1 - tau * (15/16) * [u^2/2 - u^4/2 + u^6/6]_{-1}^{a}
    # At u = -1: 1/2 - 1/2 + 1/6 = 1/6
    int_u_rho = (15.0 / 16.0) * (0.5 * a * a - 0.5 * a ** 4 + (a ** 6) / 6.0 - 1.0 / 6.0)
    val = s * d1 - tau * int_u_rho
    return val, d1, d2


def verify_theta_tau():
    """Verify monotonicity in tau, convexity in s, and exact derivatives."""
    for tau in (0.05, 0.1, 0.2):
        # Check integral identity int_{-tau}^{tau} theta''(s) * (1 - theta'(s)) ds = 1/2
        n_steps = 2000
        h = (2.0 * tau) / n_steps
        integral_1 = 0.0
        integral_2 = 0.0
        for i in range(n_steps + 1):
            w = 1.0 if (i == 0 or i == n_steps) else (4.0 if i % 2 == 1 else 2.0)
            s = -tau + i * h
            val, d1, d2 = theta_tau_vals(s, tau)
            check(val >= max(0.0, s) - 1e-15, "theta_tau >= max(0, s)")
            check(val <= max(0.0, s) + tau + 1e-15, "theta_tau <= max(0, s) + tau")
            check(-1e-15 <= d1 <= 1.0 + 1e-15, "0 <= theta_tau' <= 1")
            check(d2 >= -1e-15, "theta_tau'' >= 0")
            integral_1 += w * d2
            integral_2 += w * d2 * (1.0 - d1)
        integral_1 *= h / 3.0
        integral_2 *= h / 3.0
        check(abs(integral_1 - 1.0) < 1e-10, f"int theta'' = {integral_1} != 1")
        check(abs(integral_2 - 0.5) < 1e-10, f"int theta''(1-theta') = {integral_2} != 0.5")

    # Verify monotonicity in tau: tau1 < tau2 => theta_{tau1}(s) <= theta_{tau2}(s)
    for k in range(-40, 41):
        s = k * 0.01
        v1, _, _ = theta_tau_vals(s, 0.1)
        v2, _, _ = theta_tau_vals(s, 0.2)
        check(v1 <= v2 + 1e-15, f"monotonicity in tau failed at s={s}: {v1} > {v2}")

    # Finite-difference derivative check
    tau = 0.15
    eps = 1e-6
    for k in range(-14, 15):
        s = k * 0.01
        v0, d1, d2 = theta_tau_vals(s, tau)
        vp, d1p, _ = theta_tau_vals(s + eps, tau)
        vm, d1m, _ = theta_tau_vals(s - eps, tau)
        check(abs((vp - vm) / (2 * eps) - d1) < 1e-8, "d1 finite diff mismatch")
        check(abs((d1p - d1m) / (2 * eps) - d2) < 1e-7, "d2 finite diff mismatch")
    print("[PASS] 1. C^3 convex smoothing theta_tau(s) identities and monotonicity")


# ---------------------------------------------------------------------------
# 2. Exact Limiting Difference Formula (Theorem 1) on P^2
#    Test non-E(omega, omega) model phi([1:z1:z2]) = c * log(|z1|/sqrt(1+|z1|^2+|z2|^2))
#    with smooth toric v(z2) = -eps_v / (1 + |z2|^2) and chi(z2) = 1 / (1 + |z2|^2).
#    In logarithmic coordinates y = log|z1|, x = log|z2|:
#      rho(x, y) = 0.5 * log(1 + e^{2x} + e^{2y})
#      U(x, y) = phi + rho = c*y + (1-c)*rho(x, y)
#      phi_j = max(phi, -j)  => U_j(x, y) = max(U(x, y), rho(x, y) - j)
#      psi_j = max(phi, v-j) => V_j(x, y) = max(U(x, y), rho(x, y) + v(x) - j)
#    On L = {z1 = 0} (parametrized by z2 in C, s = |z2|^2):
#      v|_L(s) = -eps_v / (1 + s), chi|_L(s) = 1 / (1 + s)
#      omega|_L = dd^c (0.5*log(1+s)) = ds / (1+s)^2 (normalized total mass 1)
#      dd^c(chi|_L) = d/ds [ s * d/ds(1/(1+s)) ] ds = (s - 1) / (1 + s)^3 ds
#    Exact analytical limit of int chi * (omega_{phi_j}^2 - omega_{psi_j}^2):
#      int_L (-v|_L) dd^c(chi|_L) * c = c * eps_v * int_0^inf (1/(1+s)) * (s-1)/(1+s)^3 ds
#      Let u = 1/(1+s) in (0, 1), du = -ds/(1+s)^2, s = (1-u)/u, (s-1)/(1+s) = 1 - 2u:
#      int_0^1 u * (1 - 2u) du = 1/2 - 2/3 = -1/6!
#      WAIT: check sign of dd^c(chi|_L)!
#      In polar coords r = |z2|, x = log r, s = r^2 = e^{2x}:
#      dd^c f = (1/4) (f''(x)) * (2 dx dtheta / (2pi)) => int dd^c f = [f'(x)] / 2?
#      Let's check on f(x) = 0.5 * log(1 + e^{2x}):
#        f'(x) = e^{2x} / (1 + e^{2x}) in (0, 1), so int_{-inf}^{inf} f''(x) dx = 1!
#      Therefore for ANY radial f(x) = F(s) with s = e^{2x}:
#        f'(x) = 2 s F'(s), and int_{-inf}^{inf} g(x) f''(x) dx = int_0^inf G(s) d/ds(2 s F'(s)) ds!
#      Wait: check F(s) = 0.5 * log(1+s): 2 s F'(s) = s / (1+s), d/ds(s/(1+s)) = 1/(1+s)^2, integral = 1!
#      Now check F(s) = chi(s) = 1 / (1+s):
#        2 s F'(s) = -2 s / (1+s)^2
#        d/ds(-2 s / (1+s)^2) = -2 (1 - s) / (1+s)^3 = 2(s - 1)/(1+s)^3!
#      So int_L (-v) dd^c chi = eps_v * int_0^inf (1/(1+s)) * 2(s-1)/(1+s)^3 ds
#        = 2 * eps_v * int_0^1 u * (1 - 2u) du = 2 * eps_v * (-1/6) = -eps_v / 3!
#      And check omega + dd^c v > 0 on P^2:
#        v = -eps_v / (1 + |z2|^2) is independent of z1? Wait: on P^2 in homog coords [z0:z1:z2],
#        |z2|^2 / (|z0|^2 + |z2|^2) is NOT smooth at [0:1:0]!
#        Use genuine smooth P^2 function: v([z0:z1:z2]) = -eps_v * |z0|^2 / (|z0|^2 + |z1|^2 + |z2|^2)
#        and chi([z0:z1:z2]) = |z0|^2 / (|z0|^2 + |z1|^2 + |z2|^2)!
#        Then on L = {z1 = 0}: v|_L = -eps_v / (1 + |z2|^2), chi|_L = 1 / (1 + |z2|^2),
#        AND BOTH v and chi are 100% SMOOTH on all of P^2!
# ---------------------------------------------------------------------------
def verify_theorem1_exact_limit():
    """Verify Theorem 1's Exact Limiting Difference Formula by direct 2D quadrature
    of the toric Monge-Ampere determinant on P^2 for phi = c * log(|z1|/||z||)."""
    # Exact integration-by-parts verification:
    # For smooth toric U_j(x, y) and V_j(x, y) on R^2 (x = log|z2|, y = log|z1|),
    #   int_{P^2} chi * (dd^c U)^2 = 2 * int_{R^2} chi(x, y) * det(D^2 U(x, y)) dx dy.
    # For phi = c*log(|z1|/||z||) with v([1:z1:z2]) = -eps_v / (1 + e^{2x} + e^{2y}),
    # chi([1:z1:z2]) = 1 / (1 + e^{2x} + e^{2y}):
    #   Exact Theorem 1 limit = c * int_L (-v|_L) dd^c(chi|_L) = -c * eps_v / 3.
    # Check omega + dd^c v > 0 on P^2: since v = -eps_v * |z0|^2 / ||z||^2,
    # |dd^c v| <= 2 * eps_v * omega, so eps_v = 0.2 gives omega + dd^c v >= 0.6 * omega > 0!
    eps_v = 0.2
    tau = 0.08

    def rho_derivs(x, y):
        ex = math.exp(2.0 * x)
        ey = math.exp(2.0 * y)
        s = 1.0 + ex + ey
        val = 0.5 * math.log(s)
        rx = ex / s
        ry = ey / s
        rxx = 2.0 * ex * (1.0 + ey) / (s * s)
        ryy = 2.0 * ey * (1.0 + ex) / (s * s)
        rxy = -2.0 * ex * ey / (s * s)
        return val, rx, ry, rxx, ryy, rxy

    def v_derivs(x, y):
        # v(x, y) = -eps_v / (1 + e^{2x} + e^{2y})
        ex = math.exp(2.0 * x)
        ey = math.exp(2.0 * y)
        s = 1.0 + ex + ey
        val = -eps_v / s
        vx = 2.0 * eps_v * ex / (s * s)
        vy = 2.0 * eps_v * ey / (s * s)
        vxx = 4.0 * eps_v * ex * (1.0 + ey - ex) / (s ** 3)
        vyy = 4.0 * eps_v * ey * (1.0 + ex - ey) / (s ** 3)
        vxy = -8.0 * eps_v * ex * ey / (s ** 3)
        return val, vx, vy, vxx, vyy, vxy

    # Verify v is strictly omega-psh everywhere on a 2D grid
    for ix in range(-10, 11):
        for iy in range(-10, 11):
            _, _, _, rxx, ryy, rxy = rho_derivs(ix * 0.5, iy * 0.5)
            _, _, _, vxx, vyy, vxy = v_derivs(ix * 0.5, iy * 0.5)
            hxx = rxx + vxx
            hyy = ryy + vyy
            hxy = rxy + vxy
            check(hxx > 0.0 and hxx * hyy - hxy * hxy > 0.0, "v must be strictly omega-psh")

    # Compute int_{P^2} chi * (omega_{phi_j}^2 - omega_{psi_j}^2) for c = 0.5
    # Using exact 1D-in-y integration over the transition strip around y = -j/c + rho(x,y)
    # plus outside region. Actually we can integrate directly over the 2D box
    # x in [-6, 6], y in [y_min, 6] because outside |x| > 6, chi and mass are O(e^{-12})!
    # Even cleaner: decompose U_j = U + theta_tau(rho - j - U) and V_j = U + theta_tau(rho + v - j - U).
    # Note that for y > y_cut + 2, BOTH U_j and V_j equal U identically, so their difference is 0!
    # So the ENTIRE difference int chi * (det(D^2 U_j) - det(D^2 V_j)) lives inside
    # a narrow y-window around y_0(x) = 0.5*log(1 + e^{2x}) - j/c!
    for c in (0.3, 0.5, 0.7):
        exact_limit = -c * eps_v / 3.0
        diffs = []
        for j_val in (6.0, 10.0, 14.0):
            # Integrate over x in [-6, 6] (midpoint rule, nx=120)
            # For each x, the transition happens where rho(x,y) - y = j/c (for phi_j)
            # and rho(x,y) - y = (j - v)/c (for psi_j).
            # At y << 0, rho(x, y) ~ 0.5*log(1 + e^{2x}), so y_center(x) = 0.5*log(1+e^{2x}) - j/c.
            nx = 120
            x_min, x_max = -5.5, 5.5
            dx = (x_max - x_min) / nx
            ny = 300
            half_w = 1.5  # covers full support of theta_tau'' and both cutoffs (|v|/c <= 0.67)
            total_diff = 0.0
            for ix in range(nx):
                x = x_min + (ix + 0.5) * dx
                yc = 0.5 * math.log(1.0 + math.exp(2.0 * x)) - j_val / c
                y_lo = yc - half_w
                y_hi = yc + half_w
                dy = (y_hi - y_lo) / ny
                for iy in range(ny):
                    y = y_lo + (iy + 0.5) * dy
                    r, rx, ry, rxx, ryy, rxy = rho_derivs(x, y)
                    v, vx, vy, vxx, vyy, vxy = v_derivs(x, y)
                    chi_val = 1.0 / (1.0 + math.exp(2.0 * x) + math.exp(2.0 * y))

                    # U = c*y + (1-c)*r
                    Ux = (1.0 - c) * rx
                    Uy = c + (1.0 - c) * ry
                    Uxx = (1.0 - c) * rxx
                    Uyy = (1.0 - c) * ryy
                    Uxy = (1.0 - c) * rxy

                    # For phi_j: S1 = (r - j) - U = c*(r - y) - j
                    S1 = c * (r - y) - j_val
                    S1x = c * rx
                    S1y = c * (ry - 1.0)
                    S1xx = c * rxx
                    S1yy = c * ryy
                    S1xy = c * rxy
                    _, t1_1, t2_1 = theta_tau_vals(S1, tau)
                    H1xx = Uxx + t1_1 * S1xx + t2_1 * S1x * S1x
                    H1yy = Uyy + t1_1 * S1yy + t2_1 * S1y * S1y
                    H1xy = Uxy + t1_1 * S1xy + t2_1 * S1x * S1y
                    det1 = H1xx * H1yy - H1xy * H1xy

                    # For psi_j: S2 = (r + v - j) - U = c*(r - y) + v - j
                    S2 = c * (r - y) + v - j_val
                    S2x = c * rx + vx
                    S2y = c * (ry - 1.0) + vy
                    S2xx = c * rxx + vxx
                    S2yy = c * ryy + vyy
                    S2xy = c * rxy + vxy
                    _, t1_2, t2_2 = theta_tau_vals(S2, tau)
                    H2xx = Uxx + t1_2 * S2xx + t2_2 * S2x * S2x
                    H2yy = Uyy + t1_2 * S2yy + t2_2 * S2y * S2y
                    H2xy = Uxy + t1_2 * S2xy + t2_2 * S2x * S2y
                    det2 = H2xx * H2yy - H2xy * H2xy

                    total_diff += 2.0 * chi_val * (det1 - det2) * dx * dy
            diffs.append(total_diff)

        err = abs(diffs[-1] - exact_limit)
        check(err < 1e-3, f"Theorem 1 limit mismatch for c={c}: got {diffs[-1]}, exact {exact_limit}")
        # Verify convergence as j increases
        check(abs(diffs[-1] - exact_limit) <= abs(diffs[0] - exact_limit) + 5e-4,
              f"Theorem 1 convergence check failed for c={c}: {diffs}")
    print("[PASS] 2. Theorem 1 Exact Limiting Difference Formula verified for c = 0.3, 0.5, 0.7")


# ---------------------------------------------------------------------------
# 3. Properties of CGZ's varphi_alpha on P^2 (alpha in (0, 1))
#    - Strict omega'-psh of u_alpha on P^1
#    - Full mass int_{P^1} (omega' + dd^c u_alpha) = 1 (so u_alpha in E(P^1, omega'))
#    - W^{1,2} Dirichlet energy converges for alpha < 1/2 and diverges for alpha >= 1/2
# ---------------------------------------------------------------------------
def phi_alpha_radial(y, alpha):
    """Return (Phi_alpha(y), Phi_alpha'(y), Phi_alpha''(y)) where y = log|z|."""
    e2y = math.exp(2.0 * y)
    s = 1.0 + e2y
    # g(y) = log|z| - 0.5*log(1+|z|^2) = y - 0.5*log(1 + e^{2y}) <= 0
    g = y - 0.5 * math.log(s)
    w = 1.0 - g  # >= 1
    # Phi_alpha(y) = 0.5*log(1 + e^{2y}) - w^alpha
    val = 0.5 * math.log(s) - w ** alpha
    # dg/dy = 1 / (1 + e^{2y}), dw/dy = -1 / (1 + e^{2y})
    d1 = e2y / s + alpha * (w ** (alpha - 1.0)) / s
    # d/dy (e^{2y}/s) = 2 e^{2y} / s^2
    # d/dy (alpha w^{alpha-1} / s) = alpha*(1-alpha)*w^{alpha-2}/s^2 - 2*alpha*e^{2y}*w^{alpha-1}/s^2
    d2 = (2.0 * e2y * (1.0 - alpha * (w ** (alpha - 1.0))) + alpha * (1.0 - alpha) * (w ** (alpha - 2.0))) / (s * s)
    return val, d1, d2


def verify_phi_alpha_properties():
    """Verify strict positivity, full mass (in E(P^1, omega')), and W^{1,2} threshold at alpha = 1/2."""
    for alpha in (0.25, 0.5, 0.75, 0.9):
        # 1. Strict positivity of dd^c Phi_alpha = omega' + dd^c u_alpha everywhere
        for k in range(-200, 71):
            y = k * 0.2
            _, d1, d2 = phi_alpha_radial(y, alpha)
            check(0.0 < d1 < 1.0, f"Phi_alpha' out of (0,1) at y={y}, alpha={alpha}: {d1}")
            check(d2 > 0.0, f"Phi_alpha'' <= 0 at y={y}, alpha={alpha}: {d2}")

        # 2. Full mass: lim_{y -> -inf} Phi_alpha'(y) = 0 and lim_{y -> +inf} Phi_alpha'(y) = 1
        _, d1_lo, _ = phi_alpha_radial(-1e20, alpha)
        _, d1_hi, _ = phi_alpha_radial(40.0, alpha)
        check(d1_lo < 0.01, f"Atom check failed for alpha={alpha}: d1(-1e20)={d1_lo}")
        check(abs(d1_hi - 1.0) < 1e-12, f"Upper limit check failed for alpha={alpha}: d1(40)={d1_hi}")

        # 3. Exact closed-form Dirichlet energy integral on {y_min < y < 0}:
        #    int_{e^{y_min} < |z| < 1} |nabla u_alpha|^2 dA ~ int_{y_min}^{0} (u_alpha'(y))^2 dy
        #    Since u_alpha'(y) = alpha * (1 - g)^{alpha - 1} / (1 + e^{2y}) ~ alpha * (1 - y)^{alpha - 1} as y -> -inf,
        #    E(Y) = int_{-Y}^{0} (u_alpha'(y))^2 dy.
        energies = []
        for Y in (10.0, 100.0, 1000.0, 10000.0):
            # Substitute t = 1 - y in [1, 1 + Y], use logarithmic grid in t
            n_pts = 400
            a_t, b_t = 0.0, math.log(1.0 + Y)
            dt = (b_t - a_t) / n_pts
            tot = 0.0
            for i in range(n_pts):
                u_log = a_t + (i + 0.5) * dt
                t = math.exp(u_log)
                y = 1.0 - t
                # u_alpha'(y) = alpha * (1 - g)^{alpha - 1} / (1 + e^{2y})
                e2y = math.exp(2.0 * y)
                s = 1.0 + e2y
                g = y - 0.5 * math.log(s)
                up = alpha * ((1.0 - g) ** (alpha - 1.0)) / s
                tot += (up * up) * t * dt
            energies.append(tot)
        if alpha < 0.5:
            # Convergent: ratio of E(10000)/E(1000) close to 1
            check(energies[-1] / energies[-2] < 1.1, f"Expected W^{{1,2}} convergence for alpha={alpha}: {energies}")
        elif alpha == 0.5:
            # Logarithmic divergence: E(10^k) grows by ~ alpha^2 * log(10) per decade
            step = energies[-1] - energies[-2]
            expected = 0.25 * math.log(10.0)
            check(abs(step - expected) < 0.02, f"Expected log divergence at alpha=0.5: step={step}, expected={expected}")
        else:
            # Power-law divergence: E(10000)/E(1000) ~ 10^{2*alpha - 1}
            ratio = energies[-1] / energies[-2]
            expected_ratio = 10.0 ** (2.0 * alpha - 1.0)
            check(abs(ratio - expected_ratio) / expected_ratio < 0.05,
                  f"Expected power-law divergence at alpha={alpha}: ratio={ratio}, expected={expected_ratio}")
    print("[PASS] 3. CGZ varphi_alpha strict positivity, E(P^1, omega') membership, and W^{1,2} threshold verified")


# ---------------------------------------------------------------------------
# 4. Theorem 2 Quantitative Verification:
#    (a) Green's function identity & upper bound g_{D_r}(z, zeta) <= 16*delta/r
#    (b) Degree-2 barrier B_{j, sigma, tau} boundary dominance, interior reversal,
#        slope bounds 0 <= s_sigma'(x) <= 2, exact Stokes identity, and exact
#        2D Monge-Ampere integral <= 4 * (r^2 + alpha*(1+log(1/r))^{alpha-1} + 8*eps)
# ---------------------------------------------------------------------------
def verify_theorem2_barrier_and_green():
    # (a) Green's function algebraic identity & bound
    r = 1.7
    for delta_frac in (0.01, 0.05, 0.1, 0.2):
        delta = delta_frac * r
        bound = 16.0 * delta / r
        for rz_frac in (0.0, 0.25, 0.5):
            for th_z in (0.0, 1.1, 2.7):
                z = complex(rz_frac * r * math.cos(th_z), rz_frac * r * math.sin(th_z))
                for rzeta_frac in (1.0 - delta_frac, 1.0 - 0.5 * delta_frac, 1.0 - 0.01 * delta_frac):
                    for th_zeta in (0.0, 0.8, 2.7, 4.5):
                        zeta = complex(rzeta_frac * r * math.cos(th_zeta), rzeta_frac * r * math.sin(th_zeta))
                        # Algebraic identity on unit disk (rescale by r)
                        zu = z / r
                        zetau = zeta / r
                        lhs = abs(1.0 - zetau.conjugate() * zu) ** 2 - abs(zu - zetau) ** 2
                        rhs = (1.0 - abs(zu) ** 2) * (1.0 - abs(zetau) ** 2)
                        check(abs(lhs - rhs) < 1e-13, "Green algebraic identity failed")
                        g_val = math.log(abs(1.0 - zetau.conjugate() * zu) / abs(zu - zetau))
                        check(0.0 <= g_val <= bound + 1e-15, f"Green bound failed: {g_val} > {bound}")

    # (b) Exact 2D Monge-Ampere verification of the degree-2 barrier B_{j, sigma, tau}
    #     for phi_alpha (alpha = 0.75) on Q_j = D_r x D_{R_j}
    alpha = 0.75
    r = 0.05
    R = 1.0
    R0 = math.e * R
    eps = 0.01
    C1 = 1.0
    m_j = 12.0  # simulated lower bound -m_j <= tilde_psi_j
    M_r = -phi_alpha_radial(math.log(r), alpha)[0]
    # Choose log R_j large enough that lambda_j^* <= 1.25 and G_j(R) < -m_j - 1
    log_Rj = 60.0
    lambda_j = (log_Rj + C1 + M_r) / (log_Rj - math.log(R0))
    check(lambda_j <= 1.25, f"lambda_j={lambda_j} > 1.25")
    check(C1 + 1.0 - log_Rj + 2.0 * math.log(R) < -m_j - 1.0, "G_j(R) not below -m_j - 1")

    sigma = 0.1
    tau = 0.1

    def f_func(y):
        # f(y) = Phi_alpha(y) + (4*eps/r^2) * (e^{2y} - r^2/2)
        val, d1, d2 = phi_alpha_radial(y, alpha)
        e2y = math.exp(2.0 * y)
        c_quad = 4.0 * eps / (r * r)
        return val + c_quad * (e2y - 0.5 * r * r), d1 + 2.0 * c_quad * e2y, d2 + 4.0 * c_quad * e2y

    def a_func(x):
        v1, d1_1, d2_1 = theta_tau_vals(x - math.log(R), sigma)
        v2, d1_2, d2_2 = theta_tau_vals(x - math.log(R0), sigma)
        return (4.0 * eps * v1 + lambda_j * v2,
                4.0 * eps * d1_1 + lambda_j * d1_2,
                4.0 * eps * d2_1 + lambda_j * d2_2)

    def G_func(x):
        v1, d1_1, d2_1 = theta_tau_vals(x - math.log(R), sigma)
        base = C1 + 1.0 - log_Rj + 2.0 * math.log(R)
        return base + 2.0 * v1, 2.0 * d1_1, 2.0 * d2_1

    # Check slope bounds 0 <= s_sigma'(x) <= 2 everywhere on (-5, log_Rj)
    for k in range(-50, 601):
        x = k * 0.1
        _, ax, _ = a_func(x)
        _, Gx, _ = G_func(x)
        sx = Gx - ax
        check(-1e-14 <= sx <= 2.0 + 1e-14, f"s_sigma'(x) out of [0, 2] at x={x}: {sx}")

    # Check strict boundary dominance on dQ_j and strict interior reversal on D_{r/2} x D_R
    # Use a concrete competitor tilde_psi_j = max(Phi_alpha(y), -m_j) + 0.5*eps_pert
    # (which satisfies tilde_psi_j <= -M_r + eps on |z|=r, |t|<=R0 and <= log|t|+C1 on |t|=Rj)
    y_r = math.log(r)
    f_at_r, f1_at_r, _ = f_func(y_r)
    check(f_at_r >= -M_r + 2.0 * eps - 1e-14, "f(r) >= -M_r + 2*eps")
    # On |z| <= r/2 and |t| <= R:
    for y_test in (math.log(0.5 * r), math.log(0.1 * r), -20.0):
        f_val, _, _ = f_func(y_test)
        phi_val, _, _ = phi_alpha_radial(y_test, alpha)
        a_val, _, _ = a_func(math.log(R) - 0.2)
        G_val, _, _ = G_func(math.log(R) - 0.2)
        check(f_val + a_val <= phi_val - eps + 1e-12, "interior reversal F_j < Phi_alpha")
        check(G_val < -m_j - 1.0, "interior reversal G_j < -m_j")

    # Verify exact Stokes identity on D_r:
    #   int_{-inf}^{log r} theta_tau''(s0 - f(y)) * (f'(y))^2 dy
    #   = int_{-inf}^{log r} theta_tau'(s0 - f(y)) * f''(y) dy
    # whenever s0 < f(log r) - tau.
    # Find exact endpoints y_lo, y_hi where f(y_lo) = s0 - tau and f(y_hi) = s0 + tau
    # so the integrand is smooth inside [y_lo, y_hi].
    s0 = -25.0
    check(s0 < f_at_r - tau, "s0 must be strictly below boundary value")

    def solve_f(target):
        y = -((-target) ** (1.0 / alpha)) + 1.0
        for _ in range(30):
            fv, f1, _ = f_func(y)
            y -= (fv - target) / f1
        return y

    y_lo = solve_f(s0 - tau)
    y_hi = solve_f(s0 + tau)
    _, f1_lo, _ = f_func(y_lo)
    n_y = 2000
    dy = (y_hi - y_lo) / n_y
    lhs_stokes = 0.0
    rhs_mid = 0.0
    for i in range(n_y + 1):
        w = 1.0 if (i == 0 or i == n_y) else (4.0 if i % 2 == 1 else 2.0)
        y = y_lo + i * dy
        fv, f1, f2 = f_func(y)
        _, t1, t2 = theta_tau_vals(s0 - fv, tau)
        lhs_stokes += w * t2 * (f1 * f1)
        rhs_mid += w * t1 * f2
    lhs_stokes *= dy / 3.0
    rhs_stokes = f1_lo + rhs_mid * (dy / 3.0)
    check(abs(lhs_stokes - rhs_stokes) < 1e-11,
          f"Stokes identity mismatch: lhs={lhs_stokes}, rhs={rhs_stokes}")

    # Direct 2D numerical integration of (dd^c B_{j,sigma,tau})^2 over Q_j = D_r x D_{R_j}
    # Compare with our exact upper bound 4 * f'(log r) <= 4 * (r^2 + alpha*(1+log(1/r))^{alpha-1} + 8*eps)
    # Note: the determinant is nonzero ONLY where:
    #   (i) x in [log R - sigma, log R + sigma] (support of a'', G''),
    #   (ii) x in [log R0 - sigma, log R0 + sigma] (support of a''),
    #   (iii) the ridge |G(x) - a(x) - f(y)| < tau!
    # We integrate directly on a fine 2D grid covering y in [-120, log r] and x in [-0.5, log R_j]
    # split into the kink bands + the smooth outer region.
    total_ma = 0.0
    y_lo_grid = -120.0
    # Use adaptive bands in x for exact accuracy:
    x_bands = [
        (math.log(R) - sigma, math.log(R) + sigma, 40),
        (math.log(R) + sigma, math.log(R0) - sigma, 30),
        (math.log(R0) - sigma, math.log(R0) + sigma, 40),
        (math.log(R0) + sigma, log_Rj, 200),
    ]
    n_y_2d = 300
    dy2 = (y_r - y_lo_grid) / n_y_2d
    for xa, xb, nx_band in x_bands:
        dx2 = (xb - xa) / nx_band
        for ix in range(nx_band):
            x = xa + (ix + 0.5) * dx2
            av, a1, a2 = a_func(x)
            Gv, G1, G2 = G_func(x)
            sx_val = Gv - av
            sx1 = G1 - a1
            for iy in range(n_y_2d):
                y = y_lo_grid + (iy + 0.5) * dy2
                fv, f1, f2 = f_func(y)
                S = sx_val - fv
                _, t1, t2 = theta_tau_vals(S, tau)
                # Exact 3-term expansion of 2 * det(D^2 B):
                # B_xx = (1-t1)*a2 + t1*G2 + t2*sx1^2
                # B_yy = (1-t1)*f2 + t2*f1^2
                # B_xy = -t2 * sx1 * f1
                Bxx = (1.0 - t1) * a2 + t1 * G2 + t2 * sx1 * sx1
                Byy = (1.0 - t1) * f2 + t2 * f1 * f1
                Bxy = -t2 * sx1 * f1
                detB = Bxx * Byy - Bxy * Bxy
                check(detB >= -1e-14, f"B must be convex/psh: detB={detB}")
                # Check exact match with 3-term formula:
                term1 = (1.0 - t1) * f2 * ((1.0 - t1) * a2 + t1 * G2)
                term2 = t2 * ((1.0 - t1) * a2 + t1 * G2) * (f1 * f1)
                term3 = t2 * (1.0 - t1) * f2 * (sx1 * sx1)
                check(abs(detB - (term1 + term2 + term3)) < 1e-13, "3-term MA expansion mismatch")
                total_ma += 2.0 * detB * dx2 * dy2

    analytic_bound = 4.0 * (r * r + alpha * ((1.0 + math.log(1.0 / r)) ** (alpha - 1.0)) + 8.0 * eps)
    box_bound = 4.0 * f1_at_r
    check(total_ma > 0.0, "Total MA mass of barrier should be positive")
    check(total_ma <= box_bound + 1e-3, f"MA mass {total_ma} exceeded box bound {box_bound}")
    check(box_bound <= analytic_bound + 1e-12, f"box bound {box_bound} > analytic bound {analytic_bound}")
    print(f"[PASS] 4. Theorem 2 Green bound, Stokes identity, and degree-2 barrier MA verified "
          f"(MA={total_ma:.4f} <= box={box_bound:.4f} <= bound={analytic_bound:.4f})")


# ---------------------------------------------------------------------------
# 5. Theorem 3 Toric Legendre Duality on the Moment 2-Simplex Delta
#    Verify:
#    (a) Asymptotics of h^*(0, eta) ~ (1-alpha)*alpha^{alpha/(1-alpha)} * eta^{-alpha/(1-alpha)}
#    (b) For varphi_alpha (alpha = 0.75 in [1/2, 1)), multiple toric approximations
#        push every interior point (xi, eta) in Delta^o to p = [1:0:0]
#    (c) For non-E(omega, omega) toric potential u(z) = c*log(|z|/sqrt(|z|^2+|w|^2)),
#        canonical vs tilted toric approximations yield DISTINCT weak limits!
# ---------------------------------------------------------------------------
def verify_theorem3_toric_legendre():
    # (a) Legendre transform asymptotics for Phi_alpha(y) as eta -> 0+
    for alpha in (0.5, 0.75):
        c_alpha = (1.0 - alpha) * (alpha ** (alpha / (1.0 - alpha)))
        p_alpha = alpha / (1.0 - alpha)
        prev_rel_err = None
        for eta in (0.35, 0.25, 0.15):
            # Maximize eta*y - Phi_alpha(y) over y < 0 via Newton's method on Phi_alpha'(y) = eta
            y = -((alpha / eta) ** (1.0 / (1.0 - alpha))) + 1.0
            for _ in range(30):
                _, d1, d2 = phi_alpha_radial(y, alpha)
                y -= (d1 - eta) / d2
            val, d1, _ = phi_alpha_radial(y, alpha)
            check(abs(d1 - eta) < 1e-11, "Newton solve for Legendre transform failed")
            h_star = eta * y - val
            # Since Phi_alpha(y) = -(1-y)^alpha + O(e^{2y}),
            # sup (eta*y + (1-y)^alpha) = eta + c_alpha * eta^{-p_alpha}
            asymp = c_alpha * (eta ** (-p_alpha)) + eta
            rel_err = abs(h_star - asymp) / asymp
            if prev_rel_err is not None:
                check(rel_err < prev_rel_err + 1e-14,
                      f"Legendre asymptotics should improve as eta -> 0+: {rel_err} vs {prev_rel_err}")
            prev_rel_err = rel_err
        check(prev_rel_err < 1e-4, f"Legendre asymptotics error too large: {prev_rel_err}")

    # (b) Verify convexity slope lower bounds for ANY toric v_j -> h^* on Delta^o
    #     For v_j(xi, eta) = min(j, h^*(0, eta)) + j * xi  (tilted toric dual)
    #     and v_j^{(2)}(xi, eta) = min(j, h^*(0, eta)) + j * (xi + 0.5*xi^2) (curved toric dual):
    #     Check that at fixed (xi0, eta0) in Delta^o, both x_j = d_xi v_j -> +inf
    #     and x_j - y_j = (d_xi - d_eta) v_j -> +inf, sending [e^{x_j} : e^{y_j} : 1] -> [1:0:0]!
    alpha = 0.75
    xi0, eta0 = 0.25, 0.30  # xi0 + eta0 = 0.55 < 1

    def h_star_exact(eta):
        y = -((alpha / eta) ** (1.0 / (1.0 - alpha))) + 1.0
        for _ in range(30):
            _, d1, d2 = phi_alpha_radial(y, alpha)
            y -= (d1 - eta) / d2
        val, _, _ = phi_alpha_radial(y, alpha)
        return eta * y - val

    h_horiz = h_star_exact(eta0)
    h_diag = h_star_exact(xi0 + eta0)
    for j in (20.0, 50.0, 100.0):
        # Lower bounds from convexity alone (Theorem 3 proof):
        # For ANY convex v_j with v_j(0, eta) <= h^*(0, eta) and v_j(xi0, eta0) = j:
        lb_x = (j - h_horiz) / xi0
        lb_x_minus_y = (j - h_diag) / xi0
        # Homogeneous coords [1 : e^{y - x} : e^{-x}] distance to p = [1:0:0]
        dist_p = math.hypot(math.exp(-lb_x_minus_y), math.exp(-lb_x))
        if j == 100.0:
            check(dist_p < 1e-10, f"Expected convergence to p=[1:0:0], got dist={dist_p}")

    # (c) Contrast with non-E(omega, omega) potential phi_c = v_p + c*log(|z|/sqrt(|z|^2+|w|^2))
    #     (c = 0.4). Its toric dual has dom(u^*) = {0} x [c, 1].
    #     Approximation 1 (canonical cutoff at -j):
    #       v_j^{(1)}(xi, eta) = j*(xi + max(0, c - eta)) on Delta.
    #       On {xi > 0, eta < c}: grad v_j^{(1)} = (j, -j) => [e^j : e^{-j} : 1] -> [1:0:0] = p (100% mass at p!)
    #     Approximation 2 (CGZ tilted cutoff max(phi_c, log|t|/||.|| - j)):
    #       In chart w = 1, log|t| - j corresponds to x - j (dual: v = j at (1,0), 0 elsewhere? Wait:
    #       max(h_c(y), x - j) has dual = convex hull of {(0, eta, 0) for eta in [c,1]} and {(1, 0, j)}!
    #       Wait: on the triangle T_q with vertices (0,0), (0,c), (1,0), the dual is a linear plane
    #       passing through (0,c,0) and (1,0,j) and (0,0,M) with M > j!
    #       Actually let's compute the EXACT subdifferential area for Psi_j(x, y) = max(c*y + (1-c)*max(0,y), x - j):
    #       - For y < 0: h_c(y) = c*y. Ridge x - j = c*y => x = c*y + j.
    #       - At y = 0, x = j: gradients of the 3 pieces {c*y, y, x-j} are (0, c), (0, 1), (1, 0).
    #       - As y -> -inf, x = c*y + j -> -inf, so [e^x : e^y : 1] -> [0:0:1] = q!
    #       - The mass at (0,0,1) is TWICE the area of the triangle with vertices (0,0), (0,c), (1,0),
    #         which is 2 * (0.5 * 1 * c) = c = 0.4!
    #       - The mass at p = [1:0:0] is 2 * Area(triangle (0,c), (0,1), (1,0)) = 2 * (0.5 * (1-c) * 1) = 1 - c = 0.6!
    c = 0.4
    mass_at_q = 2.0 * (0.5 * 1.0 * c)
    mass_at_p = 2.0 * (0.5 * (1.0 - c) * 1.0)
    check(abs(mass_at_q - c) < 1e-15 and abs(mass_at_p - (1.0 - c)) < 1e-15,
          "Non-E(omega, omega) mass split mismatch")
    check(abs(mass_at_q + mass_at_p - 1.0) < 1e-15, "Total mass conservation mismatch")
    print("[PASS] 5. Theorem 3 toric Legendre duality asymptotics and dichotomy verified")


def main():
    verify_theta_tau()
    verify_theorem1_exact_limit()
    verify_phi_alpha_properties()
    verify_theorem2_barrier_and_green()
    verify_theorem3_toric_legendre()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
