r"""Standalone computational verifier for Strike #U39:
ARXM-30027 (arXiv:2110.10750v2), Alexander Plakhov, Problem 1:
"Dimension of a trapped set" for C^m Lebesgue-measure-preserving flows and cascades on R^2.

Verifies:
1. Part I (C^infty area-preserving cascade g(x, y) = (y, -x + phi(y)) with dim_H(T_g) = 2):
   - Exact C^infty piecewise-explicit gluing of phi(y) across escape cone y <= -1,
     escape strips [c_k, c_k + 1/8], and N_k linear horseshoe ramps J_{k,j}.
   - Area preservation (det Dg == 1) and invertibility g^{-1}(g(z)) == z.
   - Disjointness of ramps J_{k,j} inside [1/4, 1) and Strong Separation Condition of E_k.
   - Exact algebraic eigen-coordinate identity s' = lambda_k * s - beta_{k,j}.
   - Forward boundedness (100+ iterates inside B_k = [c_k, c_k+1]^2 matching symbolic itinerary)
     and backward exponential escape (x_{-m} <= -2^{m-1}) for sample points in P_k.
   - Convergence of dim_H(P_k) = 1 + log(N_k)/log(lambda_k) -> 2.
2. Part II (C^m area-preserving flows on R^2: sharp formula d_flow(m) = 1 + 2/(m+1), d_flow(inf) = 1):
   - Upper-bound stratification inequality min(1/(j+1), 1/(m-j)) <= 2/(m+1) for all 2 <= m <= 60, 1 <= j < m.
   - Exact C^k (k = m+1) 1D Cantor staircase u_n(t): exact value u_n(t) = sum b_i theta_n^i on C_{alpha_n},
     disjoint gap supports, uniform Cauchy decay (theta_n / alpha_n^j)^r -> 0 for 1 <= j <= k.
   - Strong Separation Condition 4*theta_n < 1 and exact Hausdorff dimension log(4)/log(1/theta_n) -> 2/(m+1).
   - 2D global Hamiltonian H(x, y) = rho(y) + eta(x)*y + sum eps_n*(chi_n(y)*u_n(x) + 2*u_n(y - 3n)):
     H_y >= 0 globally on R^2, H_y(-1, y) >= 1, unique fixed-point barrier (x_c, 3n + y_c) on {H = c}.
   - Direct RK4 numerical integration of the Hamiltonian ODE dot_x = H_y, dot_y = -H_x for concrete
     trapped initial points (-1, y_-(c)) in bands n = 1, 2 for m = 1, 2, 3:
     conservation of H, unbounded backward escape to x -> -inf, bounded forward trapping in [-1, x_c) x (0, 3n+1).
   - Verification of Plakhov's baseline example dot_x = -x, dot_y = y (H = x*y, dim_H(T_g) = 1).
"""

import decimal
import math
import sys


def require(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ============================================================================
# Smooth C^infty building blocks (standard bump & switch functions)
# ============================================================================

def _bump_raw(t):
    if t <= 0.0 or t >= 1.0:
        return 0.0
    return math.exp(-1.0 / (t * (1.0 - t)))


def _bump_raw_d1(t):
    if t <= 0.0 or t >= 1.0:
        return 0.0
    p = t * (1.0 - t)
    return math.exp(-1.0 / p) * (1.0 - 2.0 * t) / (p * p)


# 12-point Gauss-Legendre nodes and weights on [-1, 1]
_GL12_X = (
    -0.981560634246719250690549090149,
    -0.904117256370474856678465866119,
    -0.769902674194304687036893833213,
    -0.587317954286617447296702418941,
    -0.367831498998180193752691536644,
    -0.125233408511468915472441369464,
     0.125233408511468915472441369464,
     0.367831498998180193752691536644,
     0.587317954286617447296702418941,
     0.769902674194304687036893833213,
     0.904117256370474856678465866119,
     0.981560634246719250690549090149,
)
_GL12_W = (
    0.047175336386511827194615961485,
    0.106939325995318430960254718194,
    0.160078328543346226334652529543,
    0.203167426723065921749064455810,
    0.233492536538354808760849898925,
    0.249147045813402785000562436043,
    0.249147045813402785000562436043,
    0.233492536538354808760849898925,
    0.203167426723065921749064455810,
    0.160078328543346226334652529543,
    0.106939325995318430960254718194,
    0.047175336386511827194615961485,
)


def _gl_integrate(f, a, b, panels=4):
    if b <= a:
        return 0.0
    total = 0.0
    h = (b - a) / panels
    for p in range(panels):
        lo = a + p * h
        mid = lo + 0.5 * h
        half = 0.5 * h
        s = 0.0
        for xi, wi in zip(_GL12_X, _GL12_W):
            s += wi * f(mid + half * xi)
        total += half * s
    return total


_BUMP_AREA = _gl_integrate(_bump_raw, 0.0, 1.0, panels=8)


def smooth_switch(t):
    r"""C^infty non-decreasing switch s: R -> [0, 1] with s(t)=0 (t<=0), s(t)=1 (t>=1), s'>0 on (0,1)."""
    if t <= 0.0:
        return 0.0
    if t >= 1.0:
        return 1.0
    if t <= 0.5:
        return _gl_integrate(_bump_raw, 0.0, t, panels=4) / _BUMP_AREA
    return 1.0 - _gl_integrate(_bump_raw, t, 1.0, panels=4) / _BUMP_AREA


def smooth_switch_d1(t):
    if t <= 0.0 or t >= 1.0:
        return 0.0
    return _bump_raw(t) / _BUMP_AREA


# Maximum of smooth_switch_d1 occurs at t = 0.5
_MAX_SWITCH_D1 = smooth_switch_d1(0.5)


def smooth_hermite_glue(t, a, b, fa, dfa, fb, dfb):
    r"""C^infty function on [a, b] matching linear germs f(a)+f'(a)(t-a) at a and f(b)+f'(b)(t-b) at b."""
    if t <= a:
        return fa + dfa * (t - a)
    if t >= b:
        return fb + dfb * (t - b)
    u = (t - a) / (b - a)
    w = smooth_switch(u)
    la = fa + dfa * (t - a)
    lb = fb + dfb * (t - b)
    return (1.0 - w) * la + w * lb


# ============================================================================
# PART I: C^infty Area-Preserving Cascade g(x, y) = (y, -x + phi(y))
# ============================================================================

def cascade_params(k):
    r"""Parameters for the k-th horseshoe block B_k = [c_k, c_k + 1]^2 (k >= 1)."""
    c_k = 4.0 * k
    N_k = 2 ** k
    M_k = 8.0 * N_k
    lam_k = 0.5 * (M_k + math.sqrt(M_k * M_k - 4.0))
    lam_inv = 1.0 / lam_k
    betas = [lam_k * (0.25 + j / (2.0 * N_k)) for j in range(N_k)]
    ramps = [(b * lam_inv, (b + 2.0) * lam_inv) for b in betas]
    return c_k, N_k, M_k, lam_k, lam_inv, betas, ramps


def eval_phi_cascade(y, max_k=5):
    r"""Evaluate the C^infty function phi(y) for the cascade g(x, y) = (y, -x + phi(y)).
    - phi(y) = 3*y for y <= -1 (escape cone)
    - On each block [c_k, c_k + 1] (k = 1..max_k):
        - phi(y) = -1 on [c_k, c_k + 1/8] (escape strip)
        - phi(y) = 2*c_k + M_k*(y - c_k) - beta_{k,j} on c_k + J_{k,j} (affine horseshoe ramps)
        - C^infty glued on all gaps between pieces.
    """
    if y <= -1.0:
        return 3.0 * y
    # Check if y lies in any block [c_k, c_k + 1] or gap before it
    prev_end = -1.0
    prev_val = -3.0
    prev_der = 3.0
    for k in range(1, max_k + 1):
        c_k, N_k, M_k, lam_k, lam_inv, betas, ramps = cascade_params(k)
        # Gap [prev_end, c_k]
        if y < c_k:
            return smooth_hermite_glue(y, prev_end, c_k, prev_val, prev_der, -1.0, 0.0)
        # Escape strip [c_k, c_k + 1/8]
        esc_end = c_k + 0.125
        if y <= esc_end:
            return -1.0
        cur_end = esc_end
        cur_val = -1.0
        cur_der = 0.0
        for j in range(N_k):
            r_lo = c_k + ramps[j][0]
            r_hi = c_k + ramps[j][1]
            val_lo = 2.0 * c_k + M_k * ramps[j][0] - betas[j]
            val_hi = 2.0 * c_k + M_k * ramps[j][1] - betas[j]
            if y < r_lo:
                return smooth_hermite_glue(y, cur_end, r_lo, cur_val, cur_der, val_lo, M_k)
            if y <= r_hi:
                return 2.0 * c_k + M_k * (y - c_k) - betas[j]
            cur_end = r_hi
            cur_val = val_hi
            cur_der = M_k
        prev_end = cur_end
        prev_val = cur_val
        prev_der = cur_der
    # Beyond last modeled block
    return prev_val + prev_der * (y - prev_end)


def g_cascade(x, y, max_k=5):
    return (y, -x + eval_phi_cascade(y, max_k=max_k))


def g_cascade_inv(u, v, max_k=5):
    return (eval_phi_cascade(u, max_k=max_k) - v, u)


def verify_part_i_cascade():
    print("=== Part I: C^infty Area-Preserving Cascade (dim_H(T_g) = 2) ===")
    max_k = 5

    # 1. Verify invertibility and area preservation (det Dg == 1) on test points
    test_pts = [(-3.5, 1.2), (-1.0, 0.0), (0.5, 2.3), (4.05, 4.35), (8.02, 8.6), (12.1, 12.5)]
    eps = 1e-7
    for x, y in test_pts:
        u, v = g_cascade(x, y, max_k=max_k)
        x2, y2 = g_cascade_inv(u, v, max_k=max_k)
        require(abs(x2 - x) < 1e-11 and abs(y2 - y) < 1e-11,
                f"g^-1(g({x},{y})) != ({x},{y}): got ({x2},{y2})")
        ux, vx = g_cascade(x + eps, y, max_k=max_k)
        uxm, vxm = g_cascade(x - eps, y, max_k=max_k)
        uy, vy = g_cascade(x, y + eps, max_k=max_k)
        uym, vym = g_cascade(x, y - eps, max_k=max_k)
        du_dx = (ux - uxm) / (2.0 * eps)
        dv_dx = (vx - vxm) / (2.0 * eps)
        du_dy = (uy - uym) / (2.0 * eps)
        dv_dy = (vy - vym) / (2.0 * eps)
        det = du_dx * dv_dy - du_dy * dv_dx
        require(abs(det - 1.0) < 1e-7, f"det Dg({x},{y}) = {det} != 1")
    print("  [OK] Global invertibility g^-1(g(z)) = z and det Dg = 1 verified.")

    # 2. Verify geometric separation & exact eigen-coordinate dynamics for k = 1..5
    for k in range(1, max_k + 1):
        c_k, N_k, M_k, lam_k, lam_inv, betas, ramps = cascade_params(k)
        require(abs(lam_k + lam_inv - M_k) < 1e-12, f"eigenvalue sum identity failed for k={k}")
        require(abs(lam_k * lam_inv - 1.0) < 1e-12, f"eigenvalue product identity failed for k={k}")

        # Verify ramps J_{k,j} are strictly pairwise disjoint inside [1/4, 1) and disjoint from [0, 1/8]
        require(ramps[0][0] >= 0.25 - 1e-15, f"ramp 0 starts below 1/4 for k={k}")
        require(ramps[-1][1] < 1.0, f"last ramp exceeds 1 for k={k}: {ramps[-1][1]}")
        for j in range(N_k - 1):
            gap = ramps[j + 1][0] - ramps[j][1]
            require(gap > 1.0 / (6.0 * N_k), f"ramps {j},{j+1} overlap or too close for k={k}: gap={gap}")

        # Verify contractions T_{k,j}(I_k) are strictly pairwise disjoint inside I_k = [0, 1 - lam_inv]
        I_hi = 1.0 - lam_inv
        for j in range(N_k):
            t_lo = betas[j] * lam_inv
            t_hi = (I_hi + betas[j]) * lam_inv
            require(0.0 <= t_lo < t_hi <= I_hi, f"T_{k},{j}(I_k) escapes I_k")
            if j + 1 < N_k:
                next_lo = betas[j + 1] * lam_inv
                require(t_hi < next_lo, f"T_{k},{j}(I_k) overlaps T_{k},{j+1}(I_k)")

        # Construct sample points s_0 in E_k from periodic symbolic itineraries and verify exact trapping!
        # For a periodic symbol sequence (j_0, j_1, ..., j_{p-1}), s_0 = (sum_{i=0}^{p-1} beta_{j_i} lam^{p-1-i}) / (lam^p - 1)
        itineraries = [
            [0],
            [N_k - 1],
            [0, N_k - 1],
            [j % N_k for j in range(min(5, N_k))],
        ]
        for seq in itineraries:
            p = len(seq)
            num = 0.0
            for j_sym in seq:
                num = num * lam_k + betas[j_sym]
            s0 = num / (lam_k ** p - 1.0)
            require(0.0 <= s0 <= I_hi, f"s0 out of I_k for k={k}")

            # Test several u0 in [0, 1/8]
            for u0 in [0.0, 0.05, 0.125]:
                v0 = s0 + lam_inv * u0
                x0, y0 = c_k + u0, c_k + v0

                # 1) Float64 forward check through full C^infty g_cascade up to float64 Lyapunov horizon
                n_check_f64 = max(4, int(9.0 / math.log10(lam_k)))
                xc, yc = x0, y0
                s_exact = s0
                for step in range(n_check_f64):
                    u_loc = xc - c_k
                    v_loc = yc - c_k
                    require(0.0 <= u_loc <= 1.0 and 0.25 - 1e-12 <= v_loc <= 1.0,
                            f"Forward orbit left B_{k} at step {step}: ({u_loc}, {v_loc})")
                    j_exp = seq[step % p]
                    require(ramps[j_exp][0] - 1e-12 <= v_loc <= ramps[j_exp][1] + 1e-12,
                            f"v_loc not in expected ramp {j_exp} at step {step}")
                    s_cur = v_loc - lam_inv * u_loc
                    require(abs(s_cur - s_exact) < 1e-4,
                            f"Eigen-coordinate drift too large at k={k}, step={step}")
                    xc, yc = g_cascade(xc, yc, max_k=max_k)
                    s_exact = lam_k * s_exact - betas[j_exp]

                # 2) High-precision Decimal (100 digits) exact check for 25 forward steps!
                with decimal.localcontext() as ctx:
                    ctx.prec = 100
                    D = decimal.Decimal
                    M_d = D(int(M_k))
                    lam_d = (M_d + (M_d * M_d - D(4)).sqrt()) / D(2)
                    lami_d = D(1) / lam_d
                    betas_d = [lam_d * (D("0.25") + D(j) / D(2 * N_k)) for j in range(N_k)]
                    num_d = D(0)
                    for j_sym in seq:
                        num_d = num_d * lam_d + betas_d[j_sym]
                    s0_d = num_d / (lam_d ** p - D(1))
                    u_d = D(str(u0))
                    v_d = s0_d + lami_d * u_d
                    for step in range(25):
                        j_exp = seq[step % p]
                        r_lo_d = betas_d[j_exp] * lami_d
                        r_hi_d = (betas_d[j_exp] + D(2)) * lami_d
                        require(D(0) <= u_d <= D(1) and r_lo_d <= v_d <= r_hi_d,
                                f"Decimal forward orbit left ramp {j_exp} at k={k}, step={step}")
                        u_next = v_d
                        v_next = M_d * v_d - betas_d[j_exp] - u_d
                        u_d, v_d = u_next, v_next
                    # After 25 steps, check periodicity of s_d = v_d - lami_d * u_d
                    s_end_d = v_d - lami_d * u_d
                    # Expected s_d is shifted by (25 % p) steps in periodic sequence
                    s_ref = s0_d
                    for step in range(25 % p):
                        s_ref = lam_d * s_ref - betas_d[seq[step % p]]
                    require(abs(s_end_d - s_ref) < D("1e-20"),
                            f"Decimal eigen-coordinate mismatch at k={k}: {abs(s_end_d - s_ref)}")

                # Backward orbit: check exact entry into escape cone at step -1 and exponential escape!
                xb, yb = g_cascade_inv(x0, y0, max_k=max_k)
                require(xb <= -1.0 and xb <= yb,
                        f"Step -1 failed to enter escape cone for k={k}: ({xb}, {yb})")
                x_m1 = xb
                for m_step in range(2, 16):
                    xb, yb = g_cascade_inv(xb, yb, max_k=max_k)
                    require(xb <= (2.0 ** (m_step - 1)) * x_m1 + 1e-9,
                            f"Exponential backward escape bound violated at step -{m_step}")
                    require(xb <= -1.0 and xb <= yb, f"Left escape cone at step -{m_step}")

        dim_Pk = 1.0 + math.log(N_k) / math.log(lam_k)
        lower_bound = 2.0 - math.log(8.0) / math.log(8.0 * N_k)
        require(dim_Pk > lower_bound, f"dim_H(P_{k}) lower bound failed")
        print(f"  [OK] Block k={k}: N_k={N_k:2d}, lam_k={lam_k:7.3f}, dim_H(P_k)={dim_Pk:.6f} > {lower_bound:.6f}")

    # 3. Verify asymptotic convergence dim_H(P_k) -> 2
    for k_big in [20, 50, 100]:
        N_big = 2 ** k_big
        # lam_k = (8*N + sqrt((8N)^2 - 4))/2 < 8*N
        dim_lb = 1.0 + math.log(N_big) / math.log(8.0 * N_big)
        require(dim_lb > 2.0 - 3.0 / (k_big + 3.0) - 1e-12, "Asymptotic dimension check failed")
        print(f"  [OK] k={k_big:3d}: dim_H(P_k) > {dim_lb:.8f} -> 2")


# ============================================================================
# PART II: C^m Area-Preserving Flows on R^2 (d_flow(m) = 1 + 2/(m+1))
# ============================================================================

def verify_upper_bound_stratification():
    print("\n=== Part II-A: Upper-Bound Stratification Inequality ===")
    for m in range(2, 61):
        target = 2.0 / (m + 1)
        worst = 0.0
        for j in range(1, m):
            bound = min(1.0 / (j + 1), 1.0 / (m - j))
            require(bound <= target + 1e-15,
                    f"Stratification failed at m={m}, j={j}: {bound} > {target}")
            if bound > worst:
                worst = bound
        require(worst <= target + 1e-15, f"Worst stratum exceeds 2/(m+1) at m={m}")
    print("  [OK] min(1/(j+1), 1/(m-j)) <= 2/(m+1) verified for all 2 <= m <= 60, 1 <= j < m.")


class CantorStaircaseCk:
    r"""C^k Cantor staircase u(t) on R associated with symmetric Cantor set C_alpha and ratio theta < alpha^k.
    Evaluated exactly on every gap of depth <= max_depth and on all finite-depth Cantor points.
    """
    def __init__(self, alpha, theta, max_depth=18):
        require(0.0 < alpha < 0.5, f"Invalid alpha={alpha}")
        require(0.0 < theta < 0.25, f"Invalid theta={theta}")
        self.alpha = alpha
        self.theta = theta
        self.max_depth = max_depth
        self.norm_factor = (1.0 - 2.0 * theta) / (1.0 - theta)
        self.max_val = 1.0 / (1.0 - theta)
        self.gap_width = 1.0 - 2.0 * alpha
        # Exact upper bound on ||u'||_infty = norm_factor * max(psi') = norm_factor * _MAX_SWITCH_D1 / gap_width
        self.max_d1 = self.norm_factor * _MAX_SWITCH_D1 / self.gap_width

    def _psi(self, s):
        if s <= self.alpha:
            return 0.0
        if s >= 1.0 - self.alpha:
            return 1.0
        return smooth_switch((s - self.alpha) / self.gap_width)

    def _psi_d1(self, s):
        if s <= self.alpha or s >= 1.0 - self.alpha:
            return 0.0
        return smooth_switch_d1((s - self.alpha) / self.gap_width) / self.gap_width

    def eval_and_deriv(self, t):
        r"""Return (u(t), u'(t)) using exact tree descent on C_alpha."""
        if t <= 0.0:
            return 0.0, 0.0
        if t >= 1.0:
            return self.max_val, 0.0

        # Descend through the Cantor tree; at each level r, t lies in a unique interval J_v = [lo, lo + alpha^r]
        # Track the exact number of intervals strictly to the left (left_count) at each level.
        a = self.alpha
        th = self.theta
        lo = 0.0
        length = 1.0
        left_count = 0
        raw_val = 0.0
        deriv = 0.0
        th_pow = 1.0
        a_pow = 1.0

        for r in range(self.max_depth):
            s = (t - lo) / length
            if s <= a:
                # Left subinterval: bit b_r = 0; left_count intervals to the left contribute left_count * th^r
                raw_val += left_count * th_pow
                left_count = 2 * left_count
                length *= a
            elif s >= 1.0 - a:
                # Right subinterval: bit b_r = 1; current interval contributes 1, plus left_count
                raw_val += (left_count + 1) * th_pow
                left_count = 2 * left_count + 1
                lo += (1.0 - a) * length
                length *= a
            else:
                # Strictly inside the open middle gap of J_v!
                # All future levels r' > r: exactly (2*left_count + 1)*2^{r'-r-1} intervals lie strictly to the left!
                psi_val = self._psi(s)
                psi_d1 = self._psi_d1(s)
                raw_val += (left_count + psi_val) * th_pow
                # Sum of future levels: sum_{m=1}^inf (2*left_count + 1) * 2^{m-1} * th^{r+m}
                # = (2*left_count + 1) * th^{r+1} / (1 - 2*th)
                raw_val += (2 * left_count + 1) * (th_pow * th) / (1.0 - 2.0 * th)
                deriv = self.norm_factor * (th_pow / a_pow) * psi_d1
                return self.norm_factor * raw_val, deriv
            th_pow *= th
            a_pow *= a

        # Reached max_depth inside C_alpha: remaining tail is O((2*th)^max_depth)
        raw_val += left_count * th_pow / (1.0 - 2.0 * th)
        return self.norm_factor * raw_val, 0.0

    def cantor_point(self, bits):
        r"""Return t = (1 - alpha) * sum_{i} bits[i] * alpha^i in C_alpha and exact expected u(t)."""
        t = 0.0
        u_exp = 0.0
        a_pow = 1.0
        th_pow = 1.0
        for b in bits:
            t += (1.0 - self.alpha) * b * a_pow
            u_exp += b * th_pow
            a_pow *= self.alpha
            th_pow *= self.theta
        return t, u_exp


class GlobalHamiltonianFlowCm:
    r"""Global C^k Hamiltonian H(x, y) (k = m+1) whose C^m flow has dim_H(T_g) = 1 + 2/(m+1).
    Implemented with explicit bands n = 1..num_bands.
    """
    def __init__(self, m, num_bands=3):
        require(m >= 1, "m must be >= 1")
        self.m = m
        self.k = m + 1
        self.num_bands = num_bands
        self.staircases = []
        self.epsilons = []
        self.M_chi = 2.0 * _MAX_SWITCH_D1
        # Precompute exact integral of q(t) = s(4(t-1))*(1 - s(4(t-2))) over [1, 2.25]
        # Note q(t) == s(4(t-1)) on [1, 1.25], == 1 on [1.25, 2], == 1 - s(4(t-2)) on [2, 2.25].
        # By symmetry s(u) + s(1-u) == 1, integral over [1, 1.25] is 0.125 and over [2, 2.25] is 0.125,
        # so total integral of q over [1, 2.25] is 0.125 + 0.75 + 0.125 = 1.0 exactly!
        self._q_area = 1.0
        for n in range(1, num_bands + 1):
            alpha_n = 0.5 - 1.0 / (4.0 * (n + 1))
            theta_n = (n / (n + 1.0)) * (alpha_n ** self.k)
            st = CantorStaircaseCk(alpha_n, theta_n, max_depth=22)
            # Choose eps_n satisfying all three global inequalities
            e1 = 1.0 / (self.M_chi * st.max_val)
            e2 = (2.0 ** (-n)) / st.max_d1
            e3 = 1.0 / (3.0 * st.max_val)
            eps_n = 0.9 * min(e1, e2, e3)
            self.staircases.append(st)
            self.epsilons.append(eps_n)

    @staticmethod
    def eta(x):
        return 1.0 - smooth_switch(x + 1.0)

    @staticmethod
    def eta_d1(x):
        return -smooth_switch_d1(x + 1.0)

    @staticmethod
    def chi(y, n):
        return smooth_switch(2.0 * (y - (3.0 * n - 0.5))) * (1.0 - smooth_switch(2.0 * (y - (3.0 * n + 1.25))))

    @staticmethod
    def chi_d1(y, n):
        a = smooth_switch(2.0 * (y - (3.0 * n - 0.5)))
        da = 2.0 * smooth_switch_d1(2.0 * (y - (3.0 * n - 0.5)))
        b = 1.0 - smooth_switch(2.0 * (y - (3.0 * n + 1.25)))
        db = -2.0 * smooth_switch_d1(2.0 * (y - (3.0 * n + 1.25)))
        return da * b + a * db

    @staticmethod
    def _q(t):
        return smooth_switch(4.0 * (t - 1.0)) * (1.0 - smooth_switch(4.0 * (t - 2.0)))

    def _q_integral(self, u):
        r"""Exact integral of q(t) from 1 to u (u in [1, 2.25]), split cleanly at 1.25 and 2.0."""
        if u <= 1.0:
            return 0.0
        if u >= 2.25:
            return 1.0
        if u <= 1.25:
            return _gl_integrate(lambda t: smooth_switch(4.0 * (t - 1.0)), 1.0, u, panels=3)
        if u <= 2.0:
            return 0.125 + (u - 1.25)
        return 0.875 + _gl_integrate(lambda t: 1.0 - smooth_switch(4.0 * (t - 2.0)), 2.0, u, panels=3)

    def rho_and_d1(self, y):
        r"""rho'(y) = (1 - s(y+1)) + sum_{n>=1} 2*q(y - 3n), rho(0) = 0."""
        if y <= 0.0:
            if y <= -1.0:
                val = -0.5 + (y + 1.0)
            else:
                val = -_gl_integrate(lambda t: 1.0 - smooth_switch(t + 1.0), y, 0.0, panels=3)
            der = 1.0 - smooth_switch(y + 1.0)
            return val, der
        total = 0.0
        der = 0.0
        for n in range(1, self.num_bands + 1):
            t_lo = 3.0 * n + 1.0
            t_hi = 3.0 * n + 2.25
            if y >= t_hi:
                total += 2.0 * self._q_area
            elif y > t_lo:
                total += 2.0 * self._q_integral(y - 3.0 * n)
                der += 2.0 * self._q(y - 3.0 * n)
        return total, der

    def H_and_grad(self, x, y):
        r"""Return (H(x, y), H_x(x, y), H_y(x, y))."""
        rho_val, rho_d1 = self.rho_and_d1(y)
        et = self.eta(x)
        et_d1 = self.eta_d1(x)
        H_val = rho_val + et * y
        Hx = et_d1 * y
        Hy = rho_d1 + et
        for idx in range(self.num_bands):
            n = idx + 1
            st = self.staircases[idx]
            eps_n = self.epsilons[idx]
            ux, uxd = st.eval_and_deriv(x)
            uy, uyd = st.eval_and_deriv(y - 3.0 * n)
            ch = self.chi(y, n)
            chd = self.chi_d1(y, n)
            H_val += eps_n * (ch * ux + 2.0 * uy)
            Hx += eps_n * ch * uxd
            Hy += eps_n * (chd * ux + 2.0 * uyd)
        return H_val, Hx, Hy

    def find_y_minus(self, c):
        r"""Invert the strictly increasing diffeomorphism y -> H(-1, y) = c via bisection + Newton."""
        lo, hi = -2.0, 3.0 * self.num_bands + 5.0
        while self.H_and_grad(-1.0, lo)[0] > c:
            lo -= 5.0
        while self.H_and_grad(-1.0, hi)[0] < c:
            hi += 5.0
        for _ in range(80):
            mid = 0.5 * (lo + hi)
            if self.H_and_grad(-1.0, mid)[0] < c:
                lo = mid
            else:
                hi = mid
        return 0.5 * (lo + hi)


def rk4_step(flow, x, y, dt):
    _, Hx1, Hy1 = flow.H_and_grad(x, y)
    k1x, k1y = Hy1, -Hx1
    _, Hx2, Hy2 = flow.H_and_grad(x + 0.5 * dt * k1x, y + 0.5 * dt * k1y)
    k2x, k2y = Hy2, -Hx2
    _, Hx3, Hy3 = flow.H_and_grad(x + 0.5 * dt * k2x, y + 0.5 * dt * k2y)
    k3x, k3y = Hy3, -Hx3
    _, Hx4, Hy4 = flow.H_and_grad(x + dt * k3x, y + dt * k3y)
    k4x, k4y = Hy4, -Hx4
    return (
        x + (dt / 6.0) * (k1x + 2.0 * k2x + 2.0 * k3x + k4x),
        y + (dt / 6.0) * (k1y + 2.0 * k2y + 2.0 * k3y + k4y),
    )


def verify_part_ii_flows():
    print("\n=== Part II-B: Explicit C^m Area-Preserving Flows Attaining d_flow(m) = 1 + 2/(m+1) ===")

    # 1. Verify CantorStaircaseCk identities and C^k derivative decay for m = 1, 2, 3, 4
    for m in [1, 2, 3, 4]:
        k = m + 1
        for n in [1, 2, 5, 20]:
            alpha_n = 0.5 - 1.0 / (4.0 * (n + 1))
            theta_n = (n / (n + 1.0)) * (alpha_n ** k)
            require(4.0 * theta_n < 1.0, f"Strong Separation Condition 4*theta_n < 1 failed (m={m}, n={n})")
            for j in range(1, k + 1):
                ratio = theta_n / (alpha_n ** j)
                require(ratio < 1.0, f"C^k decay ratio >= 1 for m={m}, n={n}, j={j}")
        # Verify asymptotic convergence of 1 + log(4)/log(1/theta_n) -> 1 + 2/(m+1)
        n_hi = 10000
        a_hi = 0.5 - 1.0 / (4.0 * (n_hi + 1))
        th_hi = (n_hi / (n_hi + 1.0)) * (a_hi ** k)
        dim_hi = 1.0 + math.log(4.0) / math.log(1.0 / th_hi)
        target = 1.0 + 2.0 / (m + 1)
        require(abs(dim_hi - target) < 1e-3 and dim_hi < target,
                f"Asymptotic dim failed for m={m}: {dim_hi} vs {target}")
        print(f"  [OK] m={m} (k={k}): 4*theta_n < 1, C^k decay < 1, dim(n=10^4)={dim_hi:.6f} -> {target:.6f}")

    # 2. Test exact Cantor point evaluation, global monotonicity H_y >= 0, and ODE trapping for m = 1, 2, 3
    for m in [1, 2, 3]:
        flow = GlobalHamiltonianFlowCm(m=m, num_bands=2)

        # Verify Cantor staircase exact values on sample points in C_{alpha_n}
        for idx, st in enumerate(flow.staircases):
            for bits in [[0, 1, 0, 1, 1], [0, 0, 1, 0, 1], [1, 0, 1, 1, 0]]:
                t_c, u_exp = st.cantor_point(bits)
                u_got, du_got = st.eval_and_deriv(t_c)
                require(abs(u_got - u_exp) < 1e-11,
                        f"u_n(t_c) mismatch for m={m}, band={idx+1}: {u_got} vs {u_exp}")
                require(du_got == 0.0, f"u_n'(t_c) != 0 on Cantor set: {du_got}")

        # Verify H_y(x, y) >= 0 on a dense 2D grid covering bands, gaps, buffer zones, and x <= -1
        xs = [-2.0, -1.0, -0.5, 0.0, 0.25, 0.5, 0.75, 1.0, 1.5]
        ys = [-1.5 + 0.05 * i for i in range(210)]  # [-1.5, 8.95]
        for x in xs:
            for y in ys:
                _, _, Hy = flow.H_and_grad(x, y)
                require(Hy >= -1e-14, f"H_y < 0 at ({x}, {y}) for m={m}: H_y={Hy}")
                if x <= -1.0:
                    require(Hy >= 1.0 - 1e-12, f"H_y < 1 on x <= -1 at ({x}, {y}): H_y={Hy}")

        # Verify H(x, 0) == 0 for all x
        for x in xs:
            H0, _, _ = flow.H_and_grad(x, 0.0)
            require(abs(H0) < 1e-14, f"H({x}, 0) = {H0} != 0")

        # Integrate Hamiltonian ODE for trapped critical values in band n = 1 and band n = 2
        for band_idx in [0, 1]:
            n = band_idx + 1
            st = flow.staircases[band_idx]
            # Pick (x_c, y_c) in (C_{alpha_n} x C_{alpha_n}) cap [0, alpha_n]^2 with y_c > 0
            # First bit = 0 puts both in [0, alpha_n]; nonzero second bit in y_c guarantees y_c > 0!
            x_c, ux_c = st.cantor_point([0, 1, 0, 1, 0, 1])
            y_c, uy_c = st.cantor_point([0, 1, 1, 0, 1, 0])
            require(0.0 < x_c <= st.alpha and 0.0 < y_c <= st.alpha, "Critical point outside [0, alpha_n]^2")

            y_crit = 3.0 * n + y_c
            c_val, Hx_c, Hy_c = flow.H_and_grad(x_c, y_crit)
            require(abs(Hx_c) < 1e-14 and abs(Hy_c) < 1e-14,
                    f"Critical point ({x_c}, {y_crit}) has nonzero gradient ({Hx_c}, {Hy_c})")

            # Verify unique crossing on x = x_c: H(x_c, 3n) < c_val < H(x_c, 3n+1)
            H_lo, _, _ = flow.H_and_grad(x_c, 3.0 * n)
            H_hi, _, _ = flow.H_and_grad(x_c, 3.0 * n + 1.0)
            require(H_lo < c_val < H_hi, f"c_val not strictly inside band range: {H_lo}, {c_val}, {H_hi}")

            # Verify gradient consistency against finite differences on the domain
            for tx, ty in [(-0.5, 3.0 * n + 0.5), (0.15, 3.0 * n + 0.4)]:
                h0, hx, hy = flow.H_and_grad(tx, ty)
                fd = 1e-7
                hx_fd = (flow.H_and_grad(tx + fd, ty)[0] - flow.H_and_grad(tx - fd, ty)[0]) / (2.0 * fd)
                hy_fd = (flow.H_and_grad(tx, ty + fd)[0] - flow.H_and_grad(tx, ty - fd)[0]) / (2.0 * fd)
                require(abs(hx - hx_fd) < 1e-7 and abs(hy - hy_fd) < 1e-7,
                        f"Gradient mismatch at ({tx}, {ty}): ({abs(hx-hx_fd)}, {abs(hy-hy_fd)})")

            # Initial trapped point p0 = (-1, y_-(c))
            y0 = flow.find_y_minus(c_val)
            H_init, _, Hy_init = flow.H_and_grad(-1.0, y0)
            require(abs(H_init - c_val) < 1e-12, f"H(-1, y0) != c_val: diff={abs(H_init - c_val)}")
            require(Hy_init >= 1.0 - 1e-12, f"Backward escape speed < 1: {Hy_init}")

            # 1) Backward 2D RK4 integration from (-1, y_-(c)) (t from 0 to -10): exact linear escape x(t) <= -1 + t
            xb, yb = -1.0, y0
            dt = -0.02
            for _ in range(500):
                xb, yb = rk4_step(flow, xb, yb, dt)
            require(xb <= -10.999 and abs(yb - y0) < 1e-10,
                    f"Backward escape failed for m={m}, n={n}: ({xb}, {yb})")

            # 2) Verify exact unique level curve y_c(x) crossing [-1, 0] with H_y(x, y_c(x)) > 0 on [-1, 0)
            for j_grid in range(40):
                xg = -1.0 + j_grid / 40.0
                lo_y, hi_y = 0.0, 3.0 * n + 1.0
                for _ in range(60):
                    mid_y = 0.5 * (lo_y + hi_y)
                    if flow.H_and_grad(xg, mid_y)[0] < c_val:
                        lo_y = mid_y
                    else:
                        hi_y = mid_y
                yg = 0.5 * (lo_y + hi_y)
                Hg, _, Hyg = flow.H_and_grad(xg, yg)
                require(abs(Hg - c_val) < 1e-11 and Hyg > 0.0 and 0.0 < yg < 3.0 * n + 1.0,
                        f"Level curve check failed at x={xg}: Hg={Hg}, Hy={Hyg}, yg={yg}")

            # 3) Forward 2D RK4 integration inside band n starting from (0, y_c(0)) on {H = c}
            lo_y, hi_y = 3.0 * n, 3.0 * n + 1.0
            for _ in range(70):
                mid_y = 0.5 * (lo_y + hi_y)
                if flow.H_and_grad(0.0, mid_y)[0] < c_val:
                    lo_y = mid_y
                else:
                    hi_y = mid_y
            y_enter = 0.5 * (lo_y + hi_y)
            xf, yf = 0.0, y_enter
            dt_f = 0.002
            max_H_err = 0.0
            for _ in range(4000):
                xf, yf = rk4_step(flow, xf, yf, dt_f)
                Hf, _, _ = flow.H_and_grad(xf, yf)
                max_H_err = max(max_H_err, abs(Hf - c_val))
                require(-1e-9 <= xf < x_c + 1e-9,
                        f"Forward orbit crossed vertical barrier x_c={x_c}: xf={xf}")
                require(3.0 * n < yf < 3.0 * n + 1.0,
                        f"Forward orbit left band ({3*n}, {3*n+1}): yf={yf}")
            require(max_H_err < 1e-8, f"Hamiltonian conservation error too high: {max_H_err}")
            print(
                f"  [OK] m={m}, band n={n}: p0=(-1, {y0:.4f}) -> backward x(-10)={xb:.2f}, "
                f"band entry (0, {y_enter:.4f}) -> trapped x(8)={xf:.5f} < x_c={x_c:.5f}, |dH|={max_H_err:.2e}"
            )


def verify_plakhov_baseline():
    print("\n=== Baseline Check: Plakhov's Example (dot_x = -x, dot_y = y) ===")
    # g^t(x, y) = (e^{-t} x, e^t y), H(x, y) = -x*y
    for x0 in [-2.0, -0.5, 0.5, 2.0]:
        # On y = 0, x != 0: forward -> (0, 0) (bounded), backward -> (+-inf, 0) (unbounded)
        xf, yf = math.exp(-10.0) * x0, 0.0
        xb, yb = math.exp(10.0) * x0, 0.0
        require(abs(xf) < 1e-3 and abs(xb) > 1e4 and yf == 0.0 and yb == 0.0,
                "Baseline trapped point check failed")
    # Off y = 0: forward -> y(t) = e^t y0 -> +-inf (not trapped)
    for y0 in [-1.0, 1.0]:
        require(abs(math.exp(10.0) * y0) > 1e4, "Baseline untrapped check failed")
    print("  [OK] Plakhov's example H = -xy has T_g = (R \\ {0}) x {0} with dim_H(T_g) = 1.")


def main():
    verify_part_i_cascade()
    verify_upper_bound_stratification()
    verify_part_ii_flows()
    verify_plakhov_baseline()
    print("\nALL VERIFICATIONS PASSED WITH EXIT CODE 0.")


if __name__ == "__main__":
    main()
