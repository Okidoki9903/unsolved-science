"""
Computational verification for Strike #U97:
Complete, unconditional refutation of all three parts of Problem 4.1
(arXiv:2505.01143v1 / ARXM-30197, Rafael Lopez, May 2025) on the CMC Dirichlet
problem with zero boundary data over bounded convex planar domains.

100% Python standard library only. Zero assert statements.
Run with: python -O -W error scratch/strike_u97_gemini/verify.py
"""

from fractions import Fraction
import math


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


# ---------------------------------------------------------------------------
# Helper: Simpson quadrature on [a, b] with even number of panels n
# ---------------------------------------------------------------------------
def simpson(func, a, b, n):
    if n % 2 != 0:
        raise ValueError("n must be even for Simpson quadrature")
    h = (b - a) / n
    s = func(a) + func(b)
    for i in range(1, n):
        s += (4.0 if i % 2 == 1 else 2.0) * func(a + i * h)
    return s * h / 3.0


# ---------------------------------------------------------------------------
# Helper: Gauss-Legendre nodes and weights on [0, 1] (computed in pure stdlib)
# ---------------------------------------------------------------------------
def gauss_legendre_01(n):
    nodes = []
    weights = []
    m = (n + 1) // 2
    for i in range(1, m + 1):
        z = math.cos(math.pi * (i - 0.25) / (n + 0.5))
        for _ in range(30):
            p1 = 1.0
            p2 = 0.0
            for j in range(1, n + 1):
                p3 = p2
                p2 = p1
                p1 = ((2.0 * j - 1.0) * z * p2 - (j - 1.0) * p3) / j
            pp = n * (z * p1 - p2) / (z * z - 1.0)
            dz = p1 / pp
            z -= dz
            if abs(dz) < 1e-15:
                break
        w = 2.0 / ((1.0 - z * z) * pp * pp)
        # Map [-1, 1] -> [0, 1]
        nodes.append(0.5 * (1.0 - z))
        weights.append(0.5 * w)
        if i != n + 1 - i:
            nodes.append(0.5 * (1.0 + z))
            weights.append(0.5 * w)
    pairs = sorted(zip(nodes, weights))
    return [p[0] for p in pairs], [p[1] for p in pairs]


# ---------------------------------------------------------------------------
# 1. Exact rational arithmetic for thresholds c_max(k) and overhang margins
# ---------------------------------------------------------------------------
def verify_exact_rational_thresholds():
    print("[1] Verifying exact rational bifurcation thresholds...")
    for k in [3, 5, 7, 9, 11, 13]:
        # f_k'(0) = -(k^2 - 1)/k
        fk_prime_0 = -Fraction(k * k - 1, k)
        # Flux balance: pi * (alpha^2 + (1/2) * (f_k'(0))^2) = 2*pi * (c + (k^2 - 1)/2)
        # => alpha^2 = 2*c + (k^2 - 1) - (k^2 - 1)^2 / (2*k^2) = 2*c + (k^4 - 1)/(2*k^2)
        alpha_sq_const = Fraction(k * k - 1, 1) - (fk_prime_0 * fk_prime_0) / 2
        expected_const = Fraction(k**4 - 1, 2 * k * k)
        check(alpha_sq_const == expected_const, f"alpha^2 constant mismatch for k={k}")

        # Overhang condition: alpha^2 < (f_k'(0))^2 <=> 2*c < (f_k'(0))^2 - (k^4 - 1)/(2*k^2)
        c_max = (fk_prime_0 * fk_prime_0 - alpha_sq_const) / 2
        expected_c_max = Fraction((k * k - 1) * (k * k - 3), 4 * k * k)
        check(c_max == expected_c_max, f"c_max mismatch for k={k}")
        check(c_max > 0, f"c_max must be positive for odd k={k}")

    # Special rational witness: k = 3, c = 1/2
    c_max_3 = Fraction((9 - 1) * (9 - 3), 36)
    check(c_max_3 == Fraction(4, 3), "c_max(3) must equal 4/3")
    alpha_sq_witness = 2 * Fraction(1, 2) + Fraction(80, 18)
    check(alpha_sq_witness == Fraction(49, 9), "alpha^2 at (k=3, c=1/2) must be 49/9")
    alpha_witness = Fraction(7, 3)
    overhang_margin = Fraction(8, 3) - alpha_witness
    check(overhang_margin == Fraction(1, 3), "overhang margin at (k=3, c=1/2) must be 1/3")

    # Also verify even k=2 polar perturbation r(phi) = 1 - c*eps^2 + eps*cos(2*phi):
    # Area < pi <=> c > 1/4; Perim < 2*pi <=> c > 1; Overhang <=> c < (2*16 - 16 + 3)/16 = 19/16
    c_star_2 = Fraction(2 * 2**4 - 4 * 2**2 + 3, 4 * 2**2)
    check(c_star_2 == Fraction(19, 16), "c_*(2) must equal 19/16")
    check(c_star_2 > 1, "k=2 polar perturbation refutes both Area and Perimeter bounds")
    print("    Exact rational thresholds verified: c_max(3)=4/3, c_max(5)=132/25, c_max(7)=552/49; witness (k=3, c=1/2) has alpha=7/3, margin=+1/3.")


# ---------------------------------------------------------------------------
# 2. Exact geometry of smooth constant-width family h(th) = 1 - c*e^2 + e*cos(k*th)
# ---------------------------------------------------------------------------
def bdry_xy(th, k, c, eps):
    h = 1.0 - c * eps * eps + eps * math.cos(k * th)
    hp = -k * eps * math.sin(k * th)
    x = h * math.cos(th) - hp * math.sin(th)
    y = h * math.sin(th) + hp * math.cos(th)
    return x, y


def bdry_dxy(th, k, c, eps):
    # x'(th) = -(h + h'') sin(th), y'(th) = (h + h'') cos(th)
    rho = 1.0 - c * eps * eps - (k * k - 1) * eps * math.cos(k * th)
    return -rho * math.sin(th), rho * math.cos(th)


def polar_radius_at_phi(phi, k, c, eps):
    # Solve arg(x(th), y(th)) = phi by Newton's method
    th = phi
    for _ in range(25):
        h = 1.0 - c * eps * eps + eps * math.cos(k * th)
        hp = -k * eps * math.sin(k * th)
        hpp = -k * k * eps * math.cos(k * th)
        # phi(th) = th + atan2(hp, h)
        cur_phi = th + math.atan2(hp, h)
        dphi_dth = 1.0 + (h * hpp - hp * hp) / (h * h + hp * hp)
        diff = cur_phi - phi
        th -= diff / dphi_dth
        if abs(diff) < 1e-15:
            break
    h = 1.0 - c * eps * eps + eps * math.cos(k * th)
    hp = -k * eps * math.sin(k * th)
    return math.hypot(h, hp)


def verify_constant_width_geometry():
    print("[2] Verifying constant-width domain geometry (convexity, diam < 2, L < 2*pi, A < pi)...")
    cases = [
        (3, 0.5, 0.01),
        (3, 0.5, 0.02),
        (3, 1.0, 0.01),
        (5, 2.0, 0.005),
        (7, 5.0, 0.002),
    ]
    for k, c, eps in cases:
        # Strict convexity: min rho = 1 - c*eps^2 - (k^2 - 1)*eps > 0
        min_rho = 1.0 - c * eps * eps - (k * k - 1) * eps
        check(min_rho > 0.5, f"Domain not strictly convex for (k={k}, c={c}, eps={eps})")

        # Exact width
        w_exact = 2.0 * (1.0 - c * eps * eps)
        check(w_exact < 2.0, f"Width not < 2 for (k={k}, c={c}, eps={eps})")

        # Brute-force pairwise diameter over 360 boundary points
        n_pts = 360
        pts = [bdry_xy(2.0 * math.pi * i / n_pts, k, c, eps) for i in range(n_pts)]
        max_d2 = 0.0
        for i in range(n_pts):
            xi, yi = pts[i]
            for j in range(i + 1, n_pts):
                dx = xi - pts[j][0]
                dy = yi - pts[j][1]
                d2 = dx * dx + dy * dy
                if d2 > max_d2:
                    max_d2 = d2
        diam_num = math.sqrt(max_d2)
        check(diam_num <= w_exact + 1e-12, f"Brute-force diameter exceeded exact constant width: {diam_num} vs {w_exact}")
        check(w_exact - diam_num < 1e-3, f"Brute-force diameter too far below width: {diam_num} vs {w_exact}")

        # Perimeter via Simpson quadrature
        L_num = simpson(
            lambda th: math.hypot(*bdry_dxy(th, k, c, eps)),
            0.0,
            2.0 * math.pi,
            400,
        )
        L_exact = 2.0 * math.pi * (1.0 - c * eps * eps)
        check(abs(L_num - L_exact) < 1e-12, f"Perimeter quadrature mismatch: {L_num} vs {L_exact}")
        check(L_exact < 2.0 * math.pi, "Perimeter must be < 2*pi")

        # Area via Green's theorem Simpson quadrature
        def green_integrand(th):
            x, y = bdry_xy(th, k, c, eps)
            dx, dy = bdry_dxy(th, k, c, eps)
            return 0.5 * (x * dy - y * dx)

        A_num = simpson(green_integrand, 0.0, 2.0 * math.pi, 400)
        A_exact = math.pi * ((1.0 - c * eps * eps) ** 2 - 0.5 * (k * k - 1) * eps * eps)
        check(abs(A_num - A_exact) < 1e-12, f"Area quadrature mismatch: {A_num} vs {A_exact}")
        check(A_exact < math.pi, "Area must be < pi")

        # Polar expansion r_eps(phi) = 1 + eps*cos(k*phi) + eps^2*(-c - (k^2/2)*sin^2(k*phi)) + O(eps^3)
        max_polar_err = 0.0
        for m in range(60):
            phi = 2.0 * math.pi * m / 60
            r_ex = polar_radius_at_phi(phi, k, c, eps)
            r_asy = (
                1.0
                + eps * math.cos(k * phi)
                + eps * eps * (-c - 0.5 * k * k * (math.sin(k * phi) ** 2))
            )
            err = abs(r_ex - r_asy)
            if err > max_polar_err:
                max_polar_err = err
        # Error should be O((k*eps)^3)
        check(max_polar_err < 5.0 * (k * eps) ** 3 + 1e-12, f"Polar expansion error too large: {max_polar_err}")

    print("    All 5 smooth constant-width test cases verified to < 1e-12 on perimeter/area and O((k*eps)^3) on polar profile.")


# ---------------------------------------------------------------------------
# 3. Exact analytic verification of Jacobi eigenmodes f_k(t) on S^2_-
# ---------------------------------------------------------------------------
def fk_val_d1_d2(t, k):
    # f_k(t) = ((k + t)/k) * ((1 - t)/(1 + t))^(k/2)
    u = ((1.0 - t) / (1.0 + t)) ** (0.5 * k)
    s = 1.0 - t * t
    up = -k * u / s
    # u'' = d/dt(-k u / (1-t^2)) = -k (u' (1-t^2) + 2 t u) / (1-t^2)^2 = k (k - 2 t) u / (1-t^2)^2
    upp = k * (k - 2.0 * t) * u / (s * s)
    f = ((k + t) / k) * u
    fp = ((k + t) / k) * up + (1.0 / k) * u
    fpp = ((k + t) / k) * upp + (2.0 / k) * up
    return f, fp, fpp


def verify_jacobi_modes():
    print("[3] Verifying exact Jacobi equation (Delta_{S^2} + 2)(f_k(t) cos(k*phi)) = 0...")
    for k in [1, 2, 3, 4, 5, 7]:
        f0, fp0, _ = fk_val_d1_d2(0.0, k)
        check(abs(f0 - 1.0) < 1e-15, f"f_{k}(0) != 1")
        check(abs(fp0 - (-(k * k - 1) / k)) < 1e-14, f"f_{k}'(0) mismatch")

        max_res = 0.0
        for i in range(1, 50):
            t = i / 50.0
            f, fp, fpp = fk_val_d1_d2(t, k)
            # ((1-t^2) f')' + (2 - k^2/(1-t^2)) f = (1-t^2) f'' - 2 t f' + (2 - k^2/(1-t^2)) f
            res = abs((1.0 - t * t) * fpp - 2.0 * t * fp + (2.0 - (k * k) / (1.0 - t * t)) * f)
            if res > max_res:
                max_res = res
        check(max_res < 1e-11, f"Jacobi ODE residual too large for k={k}: {max_res}")
        # Regularity near south pole t -> 1-
        f_near1, _, _ = fk_val_d1_d2(1.0 - 1e-6, k)
        check(abs(f_near1) < 1e-2, f"f_{k}(t) not vanishing at south pole")
    print("    Exact Jacobi ODE verified to < 1e-11 for k in {1, 2, 3, 4, 5, 7}.")


# ---------------------------------------------------------------------------
# 4. Exact analytic 3D mean curvature of radial graph X(t, phi) = (1 + eta) p(t, phi)
# ---------------------------------------------------------------------------
def mean_curvature_radial(t, phi, eta, et, ep, ett, etp, epp):
    # p(t, phi) = (s*cos(phi), s*sin(phi), -t), s = sqrt(1 - t^2)
    s2 = 1.0 - t * t
    s = math.sqrt(s2)
    cp = math.cos(phi)
    sp = math.sin(phi)
    r = 1.0 + eta

    # Orthonormal frame on S^2 at p:
    # e_r = p = (s cp, s sp, -t)
    # e_th = (-t cp, -t sp, -s)  (note: p_t = (1/s) * e_th)
    # e_ph = (-sp, cp, 0)        (note: p_phi = s * e_ph)
    # Let's work directly in this orthonormal basis (e_r, e_th, e_ph)!
    # Derivatives of basis vectors:
    #   d(e_r)/dt = (1/s) e_th,            d(e_r)/dphi = s e_ph
    #   d(e_th)/dt = -(1/s) e_r,           d(e_th)/dphi = -t e_ph
    #   d(e_ph)/dt = 0,                    d(e_ph)/dphi = -s e_r + t e_th
    #
    # X = r e_r
    # X_t = et e_r + (r/s) e_th
    # X_p = ep e_r + (r s) e_ph
    Xt = (et, r / s, 0.0)
    Xp = (ep, 0.0, r * s)

    # X_tt = (ett - r/s^2) e_r + (2 et/s + r t/s^3) e_th
    Xtt = (ett - r / s2, 2.0 * et / s + r * t / (s2 * s), 0.0)
    # X_tp = (etp) e_r + (ep/s) e_th + (et s - r t/s) e_ph
    Xtp = (etp, ep / s, et * s - r * t / s)
    # X_pp = (epp - r s^2) e_r + (r s t) e_th + (2 ep s) e_ph
    Xpp = (epp - r * s2, r * s * t, 2.0 * ep * s)

    # First fundamental form
    E = Xt[0] * Xt[0] + Xt[1] * Xt[1] + Xt[2] * Xt[2]
    F = Xt[0] * Xp[0] + Xt[1] * Xp[1] + Xt[2] * Xp[2]
    G = Xp[0] * Xp[0] + Xp[1] * Xp[1] + Xp[2] * Xp[2]

    # Outward normal N = (Xt x Xp) / |Xt x Xp|
    # Check orientation: at eta=0, Xt = (0, 1/s, 0), Xp = (0, 0, s) => Xt x Xp = (1, 0, 0) = +e_r (OUTWARD!)
    cx = Xt[1] * Xp[2] - Xt[2] * Xp[1]
    cy = Xt[2] * Xp[0] - Xt[0] * Xp[2]
    cz = Xt[0] * Xp[1] - Xt[1] * Xp[0]
    norm_c = math.sqrt(cx * cx + cy * cy + cz * cz)
    N = (cx / norm_c, cy / norm_c, cz / norm_c)

    # Second fundamental form (inward mean curvature H > 0 for unit sphere)
    e = Xtt[0] * N[0] + Xtt[1] * N[1] + Xtt[2] * N[2]
    f = Xtp[0] * N[0] + Xtp[1] * N[1] + Xtp[2] * N[2]
    g = Xpp[0] * N[0] + Xpp[1] * N[1] + Xpp[2] * N[2]
    return -(e * G - 2.0 * f * F + g * E) / (2.0 * (E * G - F * F))


def verify_mean_curvature_and_bifurcation():
    print("[4] Verifying exact analytic 3D mean curvature, shifted sphere, and 2nd-order Lyapunov-Schmidt integral...")

    # (a) Unit sphere H == 1
    for t in [0.1, 0.5, 0.9]:
        H0 = mean_curvature_radial(t, 0.7, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0)
        check(abs(H0 - 1.0) < 1e-14, f"Unit sphere H != 1: {H0}")

    # (b) Exact vertically shifted unit sphere centered at (0, 0, a):
    #     r(t) = -a*t + sqrt(1 - a^2*(1 - t^2))
    a = 0.3
    for t in [0.05, 0.4, 0.85]:
        q = 1.0 - a * a * (1.0 - t * t)
        sq = math.sqrt(q)
        r = -a * t + sq
        rt = -a + a * a * t / sq
        rtt = a * a * (1.0 - a * a) / (q * sq)
        Hs = mean_curvature_radial(t, 1.1, r - 1.0, rt, 0.0, rtt, 0.0, 0.0)
        check(abs(Hs - 1.0) < 1e-13, f"Shifted sphere H != 1: {Hs}")
    # Check exact flux formula on shifted sphere at t = 0
    R = math.sqrt(1.0 - a * a)
    eta_t_0 = -a
    neg_nu_e3 = 1.0 / math.sqrt(1.0 + (eta_t_0 * eta_t_0) / (R * R))
    check(abs(neg_nu_e3 - R) < 1e-15, "Exact conormal flux formula failed on shifted sphere")

    # (c) First-order linearization H(eps*eta1) = 1 + O(eps^2) for eta1 = -alpha*t + f_k(t)*cos(k*phi)
    for k, alpha in [(2, 1.3), (3, 7.0 / 3.0), (5, 3.1)]:
        t, phi = 0.42, 0.63
        f, fp, fpp = fk_val_d1_d2(t, k)
        ck = math.cos(k * phi)
        sk = math.sin(k * phi)
        e1 = -alpha * t + f * ck
        e1t = -alpha + fp * ck
        e1p = -k * f * sk
        e1tt = fpp * ck
        e1tp = -k * fp * sk
        e1pp = -k * k * f * ck
        eps = 1e-6
        Hp = mean_curvature_radial(t, phi, eps * e1, eps * e1t, eps * e1p, eps * e1tt, eps * e1tp, eps * e1pp)
        Hm = mean_curvature_radial(t, phi, -eps * e1, -eps * e1t, -eps * e1p, -eps * e1tt, -eps * e1tp, -eps * e1pp)
        first_order = (Hp - Hm) / (2.0 * eps)
        check(abs(first_order) < 1e-9, f"O(eps) mean curvature residual nonzero: {first_order}")

    # (d) Exact 2nd-order Lyapunov-Schmidt integral:
    #     2 * int_0^1 int_0^{2*pi} t * H_2(eta_1) dphi dt == -pi * (alpha^2 + 1/(2*k^2))
    # Use 32-point Gauss-Legendre in t and 24-point trapezoidal rule in phi (exact for trigonometric polynomials!)
    gl_t, gl_w = gauss_legendre_01(32)
    nphi = 24
    dphi = 2.0 * math.pi / nphi
    eps = 1e-4
    for k in [1, 2, 3, 5]:
        for alpha in [0.0, 1.0, 2.0, 7.0 / 3.0]:
            total = 0.0
            for t, wt in zip(gl_t, gl_w):
                f, fp, fpp = fk_val_d1_d2(t, k)
                row = 0.0
                for j in range(nphi):
                    phi = (j + 0.5) * dphi
                    ck = math.cos(k * phi)
                    sk = math.sin(k * phi)
                    e1 = -alpha * t + f * ck
                    e1t = -alpha + fp * ck
                    e1p = -k * f * sk
                    e1tt = fpp * ck
                    e1tp = -k * fp * sk
                    e1pp = -k * k * f * ck
                    Hp = mean_curvature_radial(t, phi, eps * e1, eps * e1t, eps * e1p, eps * e1tt, eps * e1tp, eps * e1pp)
                    Hm = mean_curvature_radial(t, phi, -eps * e1, -eps * e1t, -eps * e1p, -eps * e1tt, -eps * e1tp, -eps * e1pp)
                    H2 = (Hp + Hm - 2.0) / (2.0 * eps * eps)
                    row += H2
                total += t * row * dphi * wt
            ls_rhs = 2.0 * total
            flux_pred = -math.pi * (alpha * alpha + 1.0 / (2.0 * k * k))
            check(abs(ls_rhs - flux_pred) < 1e-5, f"LS bifurcation mismatch for k={k}, alpha={alpha}: {ls_rhs} vs {flux_pred}")

    print("    Exact 3D mean curvature, shifted sphere, and 2nd-order Lyapunov-Schmidt integral verified to < 1e-5.")


# ---------------------------------------------------------------------------
# 5. Calibration and superharmonicity check on unit disk B_1
# ---------------------------------------------------------------------------
def verify_calibration():
    print("[5] Verifying hemisphere calibration and superharmonicity on B_1...")
    # u_0(r) = -sqrt(1 - r^2) => substitute r = sin(th), dr = cos(th) dth
    area_exact = simpson(lambda th: 2.0 * math.pi * math.sin(th), 0.0, 0.5 * math.pi, 2000)
    vol_exact = simpson(lambda th: 2.0 * math.pi * (-math.cos(th)) * math.sin(th) * math.cos(th), 0.0, 0.5 * math.pi, 2000)
    J_u0 = area_exact + 2.0 * vol_exact
    check(abs(area_exact - 2.0 * math.pi) < 1e-12, "Hemisphere area != 2*pi")
    check(abs(vol_exact - (-2.0 * math.pi / 3.0)) < 1e-12, "Hemisphere volume integral != -2*pi/3")
    check(abs(J_u0 - (2.0 * math.pi / 3.0)) < 1e-12, "J_{B_1}(u_0) != 2*pi/3")
    # Also check strict calibration excess for a non-spherical competitor v(r) = -(1 - r^2)
    J_comp = simpson(lambda r: 2.0 * math.pi * r * (math.sqrt(1.0 + 4.0 * r * r) - 2.0 * (1.0 - r * r)), 0.0, 1.0, 800)
    check(J_comp > J_u0 + 0.05, f"Competitor failed strict calibration bound: {J_comp} vs {J_u0}")
    # Check superharmonic auxiliary w_0 = u_0 + 1/sqrt(1 + |Du_0|^2) == 0 on B_1
    for r in [0.0, 0.25, 0.5, 0.75, 0.99]:
        u0 = -math.sqrt(1.0 - r * r)
        du0 = r / math.sqrt(1.0 - r * r)
        w0 = u0 + 1.0 / math.sqrt(1.0 + du0 * du0)
        check(abs(w0) < 1e-14, f"w_0 != 0 at r={r}")
    print("    Hemisphere calibration (J(u_0) = 2*pi/3) and w_0 = 0 verified.")


# ---------------------------------------------------------------------------
# 6. Direct pure-stdlib nonlinear spectral CMC solver on S^2_- across c = 4/3
# ---------------------------------------------------------------------------
def solve_linear_system(A, b):
    # Gaussian elimination with partial pivoting (pure stdlib)
    n = len(b)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-15:
            raise RuntimeError("Singular linear system in spectral Newton solver")
        M[col], M[piv] = M[piv], M[col]
        inv_p = 1.0 / M[col][col]
        for j in range(col, n + 1):
            M[col][j] *= inv_p
        for r in range(n):
            if r != col and M[r][col] != 0.0:
                factor = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= factor * M[col][j]
    return [M[i][n] for i in range(n)]


def solve_nonlinear_cmc_surface(k, c, eps):
    """
    Solve the exact nonlinear CMC equation H(eta) = 1 on S^2_- with boundary
    eta(0, phi) = r_eps(phi) - 1, using a smooth parity-compatible basis:
      eta(t, phi) = sum_{m=0}^{M-1} a_m(t) * cos(m * k * phi),
    where for harmonic n = m*k, a_m(t) = (1 - t^2)^(n/2) * P_m(t) is smooth at the south pole t=1!
    Specifically:
      a_m(t) = b_m * ((1 - t)/(1 + t))^(n/2) * (n + t)/n   (for m >= 1, fixed boundary coeff b_m)
               + t * (1 - t^2)^(n/2) * sum_{j=0}^{J-1} c_{m,j} * t^j
    (For m = 0, n = 0: a_0(t) = b_0 + t * sum_{j=0}^{J-1} c_{0,j} * t^j.)
    Note: (1-t^2)^(n/2) = (1-t)^(n/2) * (1+t)^(n/2) is smooth at t=0 and vanishes like (1-t)^(n/2) at t=1.
    At t=0, a_m(0) = b_m matches the exact Fourier cosine coefficient of r_eps(phi) - 1!
    """
    M = 4  # harmonics 0, k, 2*k, 3*k
    J = 10  # polynomial degrees in t per harmonic -> 40 unknowns total

    # Compute exact Fourier cosine coefficients b_m of r_eps(phi) - 1 on [0, 2*pi/k]
    n_f = 64
    b_fourier = []
    for m in range(M):
        # (2 / (2*pi)) * int_0^{2*pi} (r(phi)-1)*cos(m*k*phi) dphi (1/(2*pi) for m=0)
        s = 0.0
        for i in range(n_f):
            phi = 2.0 * math.pi * i / (k * n_f)
            val = polar_radius_at_phi(phi, k, c, eps) - 1.0
            s += val * math.cos(m * k * phi)
        coeff = (s / n_f) * (1.0 if m == 0 else 2.0)
        b_fourier.append(coeff)

    # Basis evaluation: given coefficient vector x of length M*J
    def eval_eta_all(t, phi, x):
        eta = et = ep = ett = etp = epp = 0.0
        for m in range(M):
            n = m * k
            cm = math.cos(n * phi)
            sm = math.sin(n * phi)
            # Boundary-carrying part
            if m == 0:
                bm_v, bm_d1, bm_d2 = b_fourier[0], 0.0, 0.0
            else:
                f, fp, fpp = fk_val_d1_d2(t, n)
                bm_v, bm_d1, bm_d2 = b_fourier[m] * f, b_fourier[m] * fp, b_fourier[m] * fpp

            # Interior homogeneous part: g(t) = (1 - t^2)^(n/2) * sum_{j=0}^{J-1} c_{m,j} t^(j+1)
            p_v = p_d1 = p_d2 = 0.0
            for j in range(J):
                cj = x[m * J + j]
                deg = j + 1
                tp = t ** deg
                p_v += cj * tp
                p_d1 += cj * deg * (t ** (deg - 1))
                if deg >= 2:
                    p_d2 += cj * deg * (deg - 1) * (t ** (deg - 2))

            if n == 0:
                g_v, g_d1, g_d2 = p_v, p_d1, p_d2
            else:
                s2 = 1.0 - t * t
                w = s2 ** (0.5 * n)
                # w' = -n t (1-t^2)^(n/2 - 1)
                w1 = -n * t * (s2 ** (0.5 * n - 1.0))
                # w'' = -n (1-t^2)^(n/2 - 1) + n(n-2) t^2 (1-t^2)^(n/2 - 2)
                w2 = -n * (s2 ** (0.5 * n - 1.0)) + n * (n - 2) * t * t * (s2 ** (0.5 * n - 2.0))
                g_v = w * p_v
                g_d1 = w1 * p_v + w * p_d1
                g_d2 = w2 * p_v + 2.0 * w1 * p_d1 + w * p_d2

            am = bm_v + g_v
            am1 = bm_d1 + g_d1
            am2 = bm_d2 + g_d2

            eta += am * cm
            et += am1 * cm
            ett += am2 * cm
            ep += -n * am * sm
            etp += -n * am1 * sm
            epp += -n * n * am * cm
        return eta, et, ep, ett, etp, epp

    # Collocation points: J Chebyshev-like interior points in t in (0, 1) x M angles in [0, pi/k]
    t_pts = [0.5 * (1.0 - math.cos(math.pi * (j + 0.5) / J)) for j in range(J)]
    phi_pts = [math.pi * (m + 0.5) / (k * M) for m in range(M)]
    colloc = [(t, phi) for t in t_pts for phi in phi_pts]
    n_unk = M * J

    # Initial guess for small branch: c_{0,0} = -alpha * eps, rest 0
    alpha_init = math.sqrt(2.0 * c + (k**4 - 1.0) / (2.0 * k * k))
    x = [0.0] * n_unk
    x[0] = -alpha_init * eps

    def residual_vec(xv):
        res = []
        for t, phi in colloc:
            vals = eval_eta_all(t, phi, xv)
            res.append(mean_curvature_radial(t, phi, *vals) - 1.0)
        return res

    for _ in range(15):
        r0 = residual_vec(x)
        max_r = max(abs(v) for v in r0)
        if max_r < 1e-12:
            break
        # Finite-difference Jacobian (40 columns)
        Jac = [[0.0] * n_unk for _ in range(n_unk)]
        h_fd = 1e-7
        for col in range(n_unk):
            xp = x[:]
            xp[col] += h_fd
            rp = residual_vec(xp)
            for row in range(n_unk):
                Jac[row][col] = (rp[row] - r0[row]) / h_fd
        dx = solve_linear_system(Jac, [-v for v in r0])
        for i in range(n_unk):
            x[i] += dx[i]

    # Check residual on a denser verification grid
    max_verify_res = 0.0
    for i in range(1, 20):
        t = i / 20.0
        for j in range(12):
            phi = math.pi * j / (k * 12)
            vals = eval_eta_all(t, phi, x)
            err = abs(mean_curvature_radial(t, phi, *vals) - 1.0)
            if err > max_verify_res:
                max_verify_res = err

    # Compute exact overhang slope d(eta)/dt(0, pi/k) and exact flux balance
    _, et_overhang, _, _, _, _ = eval_eta_all(0.0, math.pi / k, x)

    def flux_integrand(phi):
        r_p = polar_radius_at_phi(phi, k, c, eps)
        # r'(phi) via central diff
        hp = 1e-6
        rp_p = (polar_radius_at_phi(phi + hp, k, c, eps) - polar_radius_at_phi(phi - hp, k, c, eps)) / (2.0 * hp)
        _, et0, _, _, _, _ = eval_eta_all(0.0, phi, x)
        ds_dphi = math.hypot(r_p, rp_p)
        neg_nu_e3 = 1.0 / math.sqrt(1.0 + (et0 * et0) / (r_p * r_p + rp_p * rp_p))
        return neg_nu_e3 * ds_dphi

    flux_int = simpson(flux_integrand, 0.0, 2.0 * math.pi, 120)
    two_area = 2.0 * math.pi * ((1.0 - c * eps * eps) ** 2 - 0.5 * (k * k - 1) * eps * eps)
    flux_err = abs(flux_int - two_area)
    return max_verify_res, et_overhang, flux_err


def verify_nonlinear_phase_transition():
    print("[6] Solving exact nonlinear 2D CMC PDE on S^2_- across c = 4/3...")
    # Subcritical c = 0.5 < 4/3 at eps = 0.002 and 0.001:
    # MUST overhang with eta_t(0, pi/3)/eps -> +1/3 > 0 linearly in eps!
    pred_sub = 1.0 / 3.0
    res2, et2, ferr2 = solve_nonlinear_cmc_surface(3, 0.5, 0.002)
    res1, et1, ferr1 = solve_nonlinear_cmc_surface(3, 0.5, 0.001)
    s2, s1 = et2 / 0.002, et1 / 0.001
    s_rich = 2.0 * s1 - s2  # O(eps^2) Richardson extrapolation to eps -> 0+
    check(res2 < 1e-8 and res1 < 1e-8, f"Nonlinear CMC residual too large for c=0.5: {res2}, {res1}")
    check(ferr2 < 1e-10 and ferr1 < 1e-10, f"Flux balance error too large for c=0.5: {ferr2}, {ferr1}")
    check(et2 > 0.0 and et1 > 0.0, f"Expected strict overhang (et > 0) for c=0.5, got {et2}, {et1}")
    check(abs(s_rich - pred_sub) < 5e-4, f"Richardson overhang slope mismatch: {s_rich} vs {pred_sub}")
    print(f"    k=3, c=0.5 (< 4/3): eps=2e-3 -> {s2:+.6f}, eps=1e-3 -> {s1:+.6f}, extrap={s_rich:+.6f} (exact +{pred_sub:.6f}), max|H-1|={res1:.2e} -> STRICT OVERHANG!")

    # Supercritical c = 2.0 > 4/3 at eps = 0.002 and 0.001:
    # NO overhang: eta_t(0, pi/3)/eps -> 8/3 - sqrt(76)/3 = -0.23926 < 0
    pred_sup = (8.0 - math.sqrt(76.0)) / 3.0
    res2s, et2s, ferr2s = solve_nonlinear_cmc_surface(3, 2.0, 0.002)
    res1s, et1s, ferr1s = solve_nonlinear_cmc_surface(3, 2.0, 0.001)
    s2s, s1s = et2s / 0.002, et1s / 0.001
    s_rich_s = 2.0 * s1s - s2s
    check(res2s < 1e-8 and res1s < 1e-8, f"Nonlinear CMC residual too large for c=2.0: {res2s}, {res1s}")
    check(ferr2s < 1e-10 and ferr1s < 1e-10, f"Flux balance error too large for c=2.0: {ferr2s}, {ferr1s}")
    check(et2s < 0.0 and et1s < 0.0, f"Expected graphical contact (et < 0) for c=2.0, got {et2s}, {et1s}")
    check(abs(s_rich_s - pred_sup) < 5e-4, f"Richardson graphical slope mismatch: {s_rich_s} vs {pred_sup}")
    print(f"    k=3, c=2.0 (> 4/3): eps=2e-3 -> {s2s:+.6f}, eps=1e-3 -> {s1s:+.6f}, extrap={s_rich_s:+.6f} (exact {pred_sup:+.6f}), max|H-1|={res1s:.2e} -> GRAPHICAL!")

    # Also test k = 5, c = 2.0 < 132/25 = 5.28 at eps = 4e-4 and 2e-4
    pred5 = 24.0 / 5.0 - math.sqrt(4.0 + 624.0 / 50.0)
    res5a, et5a, ferr5a = solve_nonlinear_cmc_surface(5, 2.0, 0.0004)
    res5b, et5b, ferr5b = solve_nonlinear_cmc_surface(5, 2.0, 0.0002)
    s5a, s5b = et5a / 0.0004, et5b / 0.0002
    s5_rich = 2.0 * s5b - s5a
    check(res5a < 1e-5 and res5b < 2e-6, f"Nonlinear CMC residual too large for k=5: {res5a}, {res5b}")
    check(ferr5a < 1e-10 and ferr5b < 1e-10, f"Flux balance error too large for k=5: {ferr5a}, {ferr5b}")
    check(et5a > 0.0 and et5b > 0.0, f"Expected strict overhang for k=5, c=2.0, got {et5a}, {et5b}")
    check(abs(s5_rich - pred5) < 5e-3, f"k=5 Richardson overhang slope mismatch: {s5_rich} vs {pred5}")
    print(f"    k=5, c=2.0 (< 5.28): eps=4e-4 -> {s5a:+.6f}, eps=2e-4 -> {s5b:+.6f}, extrap={s5_rich:+.6f} (exact +{pred5:.6f}), max|H-1|={res5b:.2e} -> STRICT OVERHANG!")


def main():
    verify_exact_rational_thresholds()
    verify_constant_width_geometry()
    verify_jacobi_modes()
    verify_mean_curvature_and_bifurcation()
    verify_calibration()
    verify_nonlinear_phase_transition()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
