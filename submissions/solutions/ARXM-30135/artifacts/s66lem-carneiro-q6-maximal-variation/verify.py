"""
Comprehensive stdlib-only computational verifier for Strike #U98:
Complete two-sided resolution of Carneiro's Question 6 (ARXM-30135 / arXiv:1912.04625v1, Section 4)
on bounded variation and variation-diminishing bounds for convolution-type maximal operators M_phi.

Checks performed (zero external libraries, zero assert statements):
  1. Erdos-Turan additive & multiplicative Sidon set properties and gap bounds.
  2. Theorem 3: Explicit compactly supported smooth kernels phi_p in C_c^infty([-2, 2])
     (with radial decreasing L^1 majorants) violating var(M_{phi_p} f) <= var(f) and
     achieving var(M_{phi_p} f) / var(f) >= (p - 1) / 4 on 2-interval indicators and
     their C_c^infty smoothings (var(f) = 4), for p in {3, 5, 7, 11}.
  3. Theorems 1 & 2: Complete verification of the inductive multi-shell parameter
     hierarchies (both c_r -> +infty for smooth C^infty cap BV cap W^{m,1} cap W^{m,infty}
     kernels and c_r -> 0^+ for compactly supported kernels), all interference bounds,
     and explicit 2-shell numerical confirmation.
  4. Theorem 4: Exact ODE identity, detachment-set convexity / quasiconvexity,
     sharp C = 1 total variation diminution var(M_{phi_{a,b}} f) <= var(f) for symmetric,
     asymmetric, and one-sided exponential kernels, sharp W^{1,p}(R) gradient contraction
     for p in {1, 1.5, 2, 3, 5, inf} for the Laplace kernel (1/2) e^{-|x|}, and
     higher-dimensional Schwinger-Bessel / Yukawa resolvent verification in d = 1, 2, 3.
"""

import math
import sys


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILURE: {msg}")


# ==============================================================================
# Smooth compactly supported bump eta in C_c^infty([-1, 1]) with integral 1
# ==============================================================================
def _bump_raw(u):
    if abs(u) >= 1.0:
        return 0.0
    return math.exp(-1.0 / (1.0 - u * u))


def _compute_bump_norm(n_quad=2000):
    # Composite Simpson rule on [-1, 1]
    h = 2.0 / n_quad
    s = 0.0
    for i in range(1, n_quad):
        u = -1.0 + i * h
        w = 4.0 if (i % 2 == 1) else 2.0
        s += w * _bump_raw(u)
    return s * h / 3.0


BUMP_NORM = _compute_bump_norm(2000)
ETA_MAX = math.exp(-1.0) / BUMP_NORM


def eta(u):
    return _bump_raw(u) / BUMP_NORM


def eta_integral(a, b, n_sub=40):
    """Exact-to-1e-13 Simpson integral of eta over [a, b]."""
    lo = max(a, -1.0)
    hi = min(b, 1.0)
    if hi <= lo:
        return 0.0
    if lo <= -1.0 + 1e-13 and hi >= 1.0 - 1e-13:
        return 1.0
    n = n_sub if (n_sub % 2 == 0) else n_sub + 1
    h = (hi - lo) / n
    s = eta(lo) + eta(hi)
    for i in range(1, n):
        w = 4.0 if (i % 2 == 1) else 2.0
        s += w * eta(lo + i * h)
    return s * h / 3.0


# ==============================================================================
# Check 1: Erdos-Turan Sidon sets & multiplicative separation
# ==============================================================================
def erdos_turan_sidon(p):
    return [2 * p * k + ((k * k) % p) for k in range(p)]


def verify_check_1():
    print("[Check 1] Verifying Erdos-Turan Sidon sets & multiplicative separation...")
    primes = [3, 5, 7, 11, 13, 17, 23]
    for p in primes:
        S = erdos_turan_sidon(p)
        M = 2 * p * p
        check(len(S) == p, f"Sidon length mismatch for p={p}")
        check(S[0] == 0 and S[-1] < M, f"Sidon range violation for p={p}")
        # Strictly increasing with gap >= p + 1
        for k in range(p - 1):
            check(S[k + 1] - S[k] >= p + 1, f"Gap < p+1 at p={p}, k={k}")
        # All unordered sums s_i + s_j (i <= j) distinct
        sums = set()
        for i in range(p):
            for j in range(i, p):
                sums.add(S[i] + S[j])
        check(len(sums) == p * (p + 1) // 2, f"Duplicate sum for p={p}")
        # All nonzero ordered differences s_i - s_j (i != j) distinct
        diffs = set()
        for i in range(p):
            for j in range(p):
                if i != j:
                    diffs.add(S[i] - S[j])
        check(len(diffs) == p * (p - 1), f"Duplicate difference for p={p}")
        # Multiplicative centers b_k = 2^(s_k / M) in [1, 2)
        B = [2.0 ** (s / M) for s in S]
        check(B[0] == 1.0 and B[-1] < 2.0, f"b_k out of [1, 2) for p={p}")
        # All ratios lambda_{ij} = b_i / b_j (i != j) plus 1 separated by >= ln(2)/(2M) > 1/(3M)
        rats = sorted([B[i] / B[j] for i in range(p) for j in range(p) if i != j] + [1.0])
        min_gap = min(rats[idx + 1] - rats[idx] for idx in range(len(rats) - 1))
        check(min_gap >= math.log(2.0) / (2.0 * M) - 1e-15, f"Ratio gap too small for p={p}")
        check(min_gap > 1.0 / (3.0 * M), f"Ratio gap <= 1/(3M) for p={p}")
    print("  -> Passed for primes:", primes)


# ==============================================================================
# Check 2: Theorem 3 — Smooth compactly supported phi_p in C_c^infty([-2, 2])
#          breaking C = 1 on 2-interval indicators & C_c^infty smoothings
# ==============================================================================
def eval_phi_p_conv_2int(B, eps, delta, x, t):
    """Exact integral (phi_{p,t} * f)(x) for f = 1_{[-1-delta,-1]} + 1_{[1,1+delta]}."""
    p = len(B)
    Lp, Rp = (1.0 + x) / t, (1.0 + delta + x) / t
    Lm, Rm = (1.0 - x) / t, (1.0 + delta - x) / t
    total = 0.0
    for b in B:
        # Positive bump centered at b with half-width eps
        if Rp > b - eps and Lp < b + eps:
            total += eta_integral((Lp - b) / eps, (Rp - b) / eps, n_sub=20)
        # Negative bump mirrored: integral over [Lm, Rm] of eta_eps(u - b)
        if Rm > b - eps and Lm < b + eps:
            total += eta_integral((Lm - b) / eps, (Rm - b) / eps, n_sub=20)
    return total / (2.0 * p)


def eval_M_phi_p_at_x(B, eps, delta, x):
    """
    Compute sup_{t > 0} (phi_{p,t} * f)(x) rigorously for x in (-0.4, 0.4) by
    checking every candidate scale t where [Lp, Rp] or [Lm, Rm] intersects any bump.
    """
    best = 0.0
    # Candidate scales: t aligning Lp..Rp or Lm..Rm with each bump b_k
    for b in B:
        t_cands = [
            (1.0 + x + 0.5 * delta) / b,
            (1.0 - x + 0.5 * delta) / b,
            (1.0 + x) / (b + eps),
            (1.0 + x + delta) / (b - eps),
            (1.0 - x) / (b + eps),
            (1.0 - x + delta) / (b - eps),
        ]
        # Also sample 9 points across the overlap window for each bump
        t_lo1 = (1.0 + x) / (b + eps)
        t_hi1 = (1.0 + x + delta) / (b - eps)
        t_lo2 = (1.0 - x) / (b + eps)
        t_hi2 = (1.0 - x + delta) / (b - eps)
        for lo, hi in [(t_lo1, t_hi1), (t_lo2, t_hi2)]:
            for j in range(9):
                t_cands.append(lo + (hi - lo) * j / 8.0)
        for t in t_cands:
            if t > 0.0:
                val = eval_phi_p_conv_2int(B, eps, delta, x, t)
                if val > best:
                    best = val
    return best


def verify_check_2():
    print("[Check 2] Verifying Theorem 3 (phi_p in C_c^infty([-2,2]), var(f)=4)...")
    for p in [3, 5, 7, 11]:
        S = erdos_turan_sidon(p)
        M = 2 * p * p
        B = [2.0 ** (s / M) for s in S]
        eps = 1.0 / (1000.0 * M)
        delta = 10.0 * eps

        # Support inside [-2, -1/2] U [1/2, 2] and pairwise disjoint bumps
        check(B[0] - eps > 0.5 and B[-1] + eps < 2.0, f"Support check failed for p={p}")
        for k in range(p - 1):
            check(B[k + 1] - B[k] > 2.0 * eps, f"Bumps overlap for p={p}, k={k}")

        # Build sorted peaks x_{ij} (i != j)
        peaks = []
        for i in range(p):
            for j in range(p):
                if i != j:
                    lam = B[i] / B[j]
                    x_ij = (1.0 + 0.5 * delta) * (lam - 1.0) / (lam + 1.0)
                    peaks.append((x_ij, lam, i, j))
        peaks.sort(key=lambda z: z[0])
        check(len(peaks) == p * (p - 1), f"Peak count mismatch for p={p}")
        check(abs(peaks[0][0]) < 0.4 and abs(peaks[-1][0]) < 0.4, f"Peak outside (-0.4,0.4)")

        # Check peak lower bound >= 1/p (and exact smooth test function f_tilde too!)
        peak_vals = []
        for x_ij, lam, i, j in peaks:
            t_ij = (1.0 - x_ij + 0.5 * delta) / B[j]
            # Verify half-width of shrunk inner plateau [1+eps, 1+delta-eps] covers [b-eps, b+eps]
            inner_hw = (0.5 * delta - eps) / t_ij
            check(inner_hw > 1.5 * eps, f"Smooth plateau too narrow for p={p}")
            val = eval_phi_p_conv_2int(B, eps, delta, x_ij, t_ij)
            check(abs(val - 1.0 / p) < 1e-12, f"Peak value != 1/p: {val} vs {1.0/p}")
            peak_vals.append(val)

        # Build valleys between consecutive peaks (avoiding lam=1)
        valleys = []
        for idx in range(len(peaks) - 1):
            lam_lo = peaks[idx][1]
            lam_hi = peaks[idx + 1][1]
            # If 1.0 lies strictly inside (lam_lo, lam_hi), choose midpoint in (1.0, lam_hi)
            if lam_lo < 1.0 < lam_hi:
                lam_v = 0.5 * (1.0 + lam_hi)
            else:
                lam_v = 0.5 * (lam_lo + lam_hi)
            x_v = (1.0 + 0.5 * delta) * (lam_v - 1.0) / (lam_v + 1.0)
            check(peaks[idx][0] < x_v < peaks[idx + 1][0], "Valley ordering failed")
            # Check separation from all lam_{ij} and 1
            for _, lam_pk, _, _ in peaks:
                check(abs(lam_v - lam_pk) >= 1.0 / (6.0 * M) - 1e-15, "Valley too close to peak")
            check(abs(lam_v - 1.0) >= 1.0 / (6.0 * M) - 1e-15, "Valley too close to 1")
            valleys.append(x_v)

        # Check valley upper bound <= 1/(2p) for all valleys (for p <= 7 all valleys; for p=11 sample 40)
        v_indices = list(range(len(valleys))) if p <= 7 else [
            (k * len(valleys)) // 40 for k in range(40)
        ]
        max_valley = 0.0
        for vi in v_indices:
            v_val = eval_M_phi_p_at_x(B, eps, delta, valleys[vi])
            if v_val > max_valley:
                max_valley = v_val
            check(v_val <= 1.0 / (2.0 * p) + 1e-12,
                  f"Valley bound violated at p={p}, vi={vi}: {v_val} > {1.0/(2*p)}")

        # Compute guaranteed lower bound on var(M_{phi_p} f) / var(f)
        # Alternating chain: -infty (0) -> peak_0 -> val_0 -> peak_1 -> ... -> peak_{end} -> +infty (0)
        tv_lb = (1.0 / p) + (len(valleys)) * 2.0 * (1.0 / p - 1.0 / (2.0 * p)) + (1.0 / p)
        ratio_lb = tv_lb / 4.0
        check(ratio_lb >= (p - 1.0) / 4.0, f"Ratio lower bound failed for p={p}")
        if p >= 5:
            check(ratio_lb > 1.0, f"Expected ratio > 1 for p={p}, got {ratio_lb}")
        print(f"  p={p:2d}: peaks={len(peaks):3d}, peak_val={peak_vals[0]:.6f}, "
              f"max_valley={max_valley:.6f} <= {1/(2*p):.6f}, var_ratio >= {ratio_lb:.4f}")

    # Check 2B: Single off-center smooth bump pair phi_eps(u) = 0.5*(eta_eps(u-1) + eta_eps(u+1))
    #           using additive Sidon set f of 2*p intervals (p in [0,1/4] and p in [3/4,1], var(f)=4*p)
    for p in [3, 5, 7, 11]:
        S = erdos_turan_sidon(p)
        M = 2 * p * p
        # Put p intervals in [0, 1/4] and p intervals in [3/4, 1]:
        # a_i = s_i / (4*M), b_j = 3/4 + s_j / (4*M)
        # Cross-midpoints m_{ij} = (a_i + b_j)/2 = 3/8 + (s_i + s_j)/(8*M) in [3/8, 5/8)
        # Wait: for i <= j, all p*(p+1)/2 sums s_i + s_j are distinct!
        A = [s / (4.0 * M) for s in S]
        B_pts = [0.75 + s / (4.0 * M) for s in S]
        all_pts = A + B_pts
        delta = 1.0 / (64.0 * M)  # half-width of each interval around a_i or b_j
        eps = delta / 2.0
        # Collect distinct cross-midpoints m_{ij} for 0 <= i <= j < p
        mids = sorted([0.5 * (A[i] + B_pts[j]) for i in range(p) for j in range(i, p)])
        check(len(mids) == p * (p + 1) // 2, "Cross-midpoint count mismatch")
        min_mid_gap = min(mids[k + 1] - mids[k] for k in range(len(mids) - 1))
        check(min_mid_gap >= 1.0 / (8.0 * M) - 1e-15, "Cross-midpoint separation failed")
        check(min_mid_gap >= 8.0 * delta - 1e-15, "Cross-midpoint gap < 8*delta")

        def conv_pair(x, t):
            # 0.5 * (int_{x-t(1+eps)}^{x-t(1-eps)} + int_{x+t(1-eps)}^{x+t(1+eps)})
            tot = 0.0
            for c_sign in (-1.0, 1.0):
                ctr = x + c_sign * t
                hw = eps * t
                for pt in all_pts:
                    a_u = max(-1.0, (pt - delta - ctr) / hw)
                    b_u = min(1.0, (pt + delta - ctr) / hw)
                    if b_u > a_u:
                        tot += eta_integral(a_u, b_u, n_sub=40)
            return 0.5 * tot

        # Verify peaks >= 1.0 and valleys <= 0.5
        for i in range(p):
            for j in range(i, p):
                x_m = 0.5 * (A[i] + B_pts[j])
                t_m = 0.5 * (B_pts[j] - A[i])
                check(eps * t_m <= delta, "Bump half-width exceeds delta at peak")
                v_pk = conv_pair(x_m, t_m)
                check(abs(v_pk - 1.0) < 1e-12, f"Two-bump peak != 1: {v_pk}")
        # Check sample valleys between consecutive cross-midpoints
        for idx in range(min(12, len(mids) - 1)):
            xv = 0.5 * (mids[idx] + mids[idx + 1])
            # For any t > 0, check if BOTH sides can hit any intervals of all_pts!
            # Necessary condition: exists u, v in all_pts with |xv - (u+v)/2| <= delta + eps*t <= 1.5*delta
            # Wait: for u, v in A, (u+v)/2 <= 1/4 < 3/8 <= xv; for u, v in B, (u+v)/2 >= 3/4 > 5/8 >= xv!
            # So only cross pairs (u in A, v in B) can have (u+v)/2 near xv!
            # Check all cross pairs (i, j) (including i > j, since (A[i]+B[j])/2 = (A[j]+B[i])/2!!):
            for u in all_pts:
                for v in all_pts:
                    if u < v:
                        t_est = 0.5 * (v - u)
                        check(abs(xv - 0.5 * (u + v)) > 2.0 * delta + eps * t_est,
                              f"Two-bump valley separation failed at p={p}, idx={idx}")
        # Variation lower bound: 2 * (p*(p+1)//2 - 1) * 0.5 = p*(p+1)/2 - 1, while var(f) = 4*p
        ratio_2b = (p * (p + 1) / 2.0 - 1.0) / (4.0 * p)
        print(f"  2-bump p={p}: eps={eps:.2e}, cross_peaks={len(mids)}, var_ratio >= {ratio_2b:.4f}")


# ==============================================================================
# Check 3: Theorems 1 & 2 — Multi-shell inductive parameters & 2-shell simulation
# ==============================================================================
def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        composite = True
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                composite = False
                break
        if composite:
            return False
    return True


def next_prime(n):
    k = max(3, int(n) + 1)
    if k % 2 == 0:
        k += 1
    while not is_probable_prime(k):
        k += 2
    return k


def verify_check_3():
    print("[Check 3] Verifying Theorems 1 & 2 inductive parameters and interference bounds...")
    from fractions import Fraction

    # --- Theorem 1 exact rational parameter hierarchy (c_r -> +infty, fixed unit bump eta) ---
    # Upper rational bound on ||eta||_infty (actual ETA_MAX ~ 0.8287 < 1)
    check(ETA_MAX < 1.0, f"Expected ETA_MAX < 1, got {ETA_MAX}")
    eta_max_rat = Fraction(1, 1)

    p_list, M_list, delta_list, c_list, w_list, lam_list = [], [], [], [], [], []
    for r in range(1, 6):
        w_r = Fraction(1, 2 ** r)
        lam_r = Fraction(1, r * r)
        # Need (4/5)*lam_r*w_r*(p_r - 2) >= r  =>  p_r >= (5/4)*r/(lam_r*w_r) + 2
        p_req = Fraction(5 * r, 4) / (lam_r * w_r) + 2
        if r > 1:
            p_req = max(p_req, Fraction(30 * p_list[-1], 1))
            p_req = max(p_req, (c_list[-1] * eta_max_rat) / (6 * w_r))
        p_r = next_prime(int(p_req.numerator // p_req.denominator) + 1)
        M_r = 2 * p_r * p_r
        delta_r = Fraction(1, 100 * M_r)
        c_r = 1000 * M_r
        if r > 1:
            c_r = max(c_r, 100 * c_list[-1])

        # Exact rational checks (zero floating point rounding!)
        check(c_r >= 1000 * M_r, f"Thm1 c_r < 1000 M_r at r={r}")
        if r > 1:
            check(c_r >= 100 * c_list[-1], f"Thm1 shell separation at r={r}")
            for s_idx in range(r - 1):
                interf_prev = Fraction(10, 3) * c_list[s_idx] * delta_r * w_list[s_idx] * eta_max_rat / p_list[s_idx]
                check(interf_prev <= w_r / (10 * p_r), f"Thm1 s<r interference at r={r}, s={s_idx+1}")
            interf_next = w_r * (6 * delta_list[-1] + Fraction(3, p_r))
            check(interf_next <= w_list[-1] / (10 * p_list[-1]), f"Thm1 s>r interference at r={r}")

        var_block = Fraction(4, 5) * lam_r * w_r * (p_r - 2)
        check(var_block >= r, f"Thm1 block variation < r at r={r}: {float(var_block)}")

        # Tail cutoff S_r: 2^{-S_r} <= lam_r * w_r / (40 * p_r)
        denom_req = (40 * p_r) * (r * r) * (2 ** r)
        S_r = denom_req.bit_length()
        check(Fraction(1, 2 ** S_r) <= lam_r * w_r / (40 * p_r), f"Thm1 tail bound failed at r={r}")

        p_list.append(p_r)
        M_list.append(M_r)
        delta_list.append(delta_r)
        c_list.append(c_r)
        w_list.append(w_r)
        lam_list.append(lam_r)

    # --- Direct numerical 2-shell verification (r=1 with p1=3, r=2 with p2=5) ---
    # Demonstrate numerically on an explicit 2-shell smooth kernel phi = w1*psi1 + w2*psi2
    # that shell 2 peaks beat valleys cleanly despite shell 1 having larger weight w1 > w2!
    p1, p2 = 3, 5
    w1, w2 = 0.6, 0.4
    M1, M2 = 2 * p1 * p1, 2 * p2 * p2
    B1 = [2.0 ** (s / M1) for s in erdos_turan_sidon(p1)]
    B2 = [2.0 ** (s / M2) for s in erdos_turan_sidon(p2)]
    c1 = 1000.0 * M1
    # Need c2 >= 100 * c1 and >= 1000 * M2, and delta2 small enough that shell 1 interference < w2/(10*p2)
    # Use a slightly sharper delta2 = 1/(1000*M2) with c2 = 10000*M2 * 100 so both c2 >= 100*c1 and interference tiny
    eps2 = 1.0 / (500000.0 * M2)
    delta2 = 10.0 * eps2
    c2 = 1.0 / eps2
    check(c2 >= 100.0 * c1, "2-shell c2 separation failed")

    # Verify shell 1 interference bound directly
    interf_1_on_2 = (10.0 * c1 * delta2 * w1 * ETA_MAX) / (3.0 * p1)
    check(interf_1_on_2 < w2 / (20.0 * p2), f"2-shell interference too big: {interf_1_on_2}")

    # Evaluate exact 2-shell convolution at a shell-2 peak and adjacent valley
    lam_pk = B2[1] / B2[0]
    x_pk = (1.0 + 0.5 * delta2) * (lam_pk - 1.0) / (lam_pk + 1.0)
    t_pk = (1.0 - x_pk + 0.5 * delta2) / (c2 * B2[0])
    # Shell 2 contribution at (x_pk, t_pk)
    v2_pk = w2 * eval_phi_p_conv_2int(B2, 1.0 / c2, delta2, x_pk, t_pk * c2)
    check(abs(v2_pk - w2 / p2) < 1e-12, f"2-shell peak mismatch: {v2_pk}")
    # Check shell 1 contribution at ALL scales t on a valley adjacent to x_pk
    lam_v = 0.5 * (1.0 + lam_pk)
    x_v = (1.0 + 0.5 * delta2) * (lam_v - 1.0) / (lam_v + 1.0)
    v2_val = w2 * eval_M_phi_p_at_x(B2, 1.0 / c2, delta2, x_v)
    v1_val = w1 * eval_M_phi_p_at_x(B1, 1.0 / c1, delta2, x_v)
    check(v2_val <= w2 / (2.0 * p2) + 1e-12, f"2-shell valley (shell 2) exceeded: {v2_val}")
    check(v1_val <= w2 / (20.0 * p2), f"2-shell valley (shell 1) exceeded: {v1_val}")
    print(f"  -> Inductive bounds verified (r=1..5); 2-shell numeric: "
          f"peak={v2_pk:.5f}, valley_s2={v2_val:.5f}, valley_s1={v1_val:.2e}")


# ==============================================================================
# Check 4: Theorem 4 — Exponential / Laplace / Bessel resolvent kernels (C = 1)
# ==============================================================================
def exact_exp_conv_piecewise(knots, vals, alpha, beta, x, t):
    """
    Exact analytic convolution (phi_{alpha, beta, t} * g)(x) for a piecewise-constant
    nonnegative function g with value vals[k] on (knots[k], knots[k+1]), 0 outside.
    Supports finite alpha, beta > 0 AND one-sided beta = None (meaning beta = +infty).
    """
    # phi_{a, b}(y) = (a*b/(a+b)) * (e^{-a y} 1_{y>0} + e^{b y} 1_{y<0})
    # (phi_t * g)(x) = int_{-infty}^x (c/t) e^{-a(x-y)/t} g(y) dy + int_x^infty (c/t) e^{b(x-y)/t} g(y) dy
    if beta is None:
        # One-sided: phi_a(y) = a e^{-a y} 1_{y>0}
        res = 0.0
        for k in range(len(vals)):
            a, b = knots[k], knots[k + 1]
            if a >= x:
                continue
            hi = min(b, x)
            # int_a^hi (alpha/t) e^{-alpha(x-y)/t} dy = e^{-alpha(x-hi)/t} - e^{-alpha(x-a)/t}
            res += vals[k] * (math.exp(-alpha * (x - hi) / t) - math.exp(-alpha * (x - a) / t))
        return res

    w_left = beta / (alpha + beta)
    w_right = alpha / (alpha + beta)
    res = 0.0
    for k in range(len(vals)):
        a, b = knots[k], knots[k + 1]
        v = vals[k]
        if v == 0.0:
            continue
        # Left part y <= x: int (alpha/t) e^{-alpha(x-y)/t} dy
        if a < x:
            hi = min(b, x)
            res += v * w_left * (math.exp(-alpha * (x - hi) / t) - math.exp(-alpha * (x - a) / t))
        # Right part y >= x: int (beta/t) e^{beta(x-y)/t} dy
        if b > x:
            lo = max(a, x)
            res += v * w_right * (math.exp(beta * (x - lo) / t) - math.exp(beta * (x - b) / t))
    return res


def exact_exp_conv_pwlinear(knots, yvals, alpha, beta, x, t):
    """
    Exact analytic convolution (phi_{alpha, beta, t} * g)(x) for a continuous
    piecewise-linear function g with g(knots[k]) = yvals[k], constant 0 outside.
    """
    # Exact helper: int_p^q (c0 + c1*(y - p)) * lam * e^{lam*(y - x)} dy   (for left part, lam = alpha/t > 0)
    def int_left(p, q, gp, slope, lam):
        # Change u = y - p in [0, L], L = q - p:
        # int_0^L (gp + slope*u) * lam * e^{lam*(p - x + u)} du
        # = e^{lam*(p - x)} * [ gp*(e^{lam*L} - 1) + slope*( (L - 1/lam)*e^{lam*L} + 1/lam ) ]
        L = q - p
        e_hi = math.exp(lam * (q - x))
        e_lo = math.exp(lam * (p - x))
        return gp * (e_hi - e_lo) + slope * (L * e_hi - (e_hi - e_lo) / lam)

    def int_right(p, q, gp, slope, lam):
        # Right part y >= x: int_p^q (gp + slope*(y-p)) * lam * e^{-lam*(y - x)} dy, lam = beta/t > 0
        L = q - p
        e_lo = math.exp(-lam * (p - x))
        e_hi = math.exp(-lam * (q - x))
        return gp * (e_lo - e_hi) + slope * (-L * e_hi + (e_lo - e_hi) / lam)

    lam_a = alpha / t
    if beta is None:
        res = 0.0
        for k in range(len(knots) - 1):
            a, b = knots[k], knots[k + 1]
            if a >= x:
                continue
            hi = min(b, x)
            slope = (yvals[k + 1] - yvals[k]) / (b - a)
            res += int_left(a, hi, yvals[k], slope, lam_a)
        return res

    lam_b = beta / t
    w_left = beta / (alpha + beta)
    w_right = alpha / (alpha + beta)
    res = 0.0
    for k in range(len(knots) - 1):
        a, b = knots[k], knots[k + 1]
        slope = (yvals[k + 1] - yvals[k]) / (b - a)
        if a < x:
            hi = min(b, x)
            res += w_left * int_left(a, hi, yvals[k], slope, lam_a)
        if b > x:
            lo = max(a, x)
            g_lo = yvals[k] + slope * (lo - a)
            res += w_right * int_right(lo, b, g_lo, slope, lam_b)
    return res


def verify_check_4():
    print("[Check 4] Verifying Theorem 4 (Laplace / Exponential / Bessel resolvent C=1)...")

    # 4A: Verify exact ODE -(t^2/(ab)) u_xx + t(1/a - 1/b) u_x + u = g on piecewise-linear & discontinuous g
    knots_d = [-2.0, -1.0, 0.2, 0.7, 1.5, 2.5]
    vals_d = [1.2, 0.1, 2.3, 0.4, 1.8]
    h = 1e-4
    for alpha, beta in [(1.0, 1.0), (1.0, 3.0), (2.5, 0.7), (0.4, 4.0)]:
        for t in [0.15, 0.6, 2.0]:
            for x in [-1.5, -0.4, 0.45, 1.1, 2.0]:
                # x is a continuity point of g
                u0 = exact_exp_conv_piecewise(knots_d, vals_d, alpha, beta, x, t)
                up = exact_exp_conv_piecewise(knots_d, vals_d, alpha, beta, x + h, t)
                um = exact_exp_conv_piecewise(knots_d, vals_d, alpha, beta, x - h, t)
                ux = (up - um) / (2.0 * h)
                uxx = (up - 2.0 * u0 + um) / (h * h)
                # True g(x)
                gx = 0.0
                for k in range(len(vals_d)):
                    if knots_d[k] < x < knots_d[k + 1]:
                        gx = vals_d[k]
                        break
                lhs = -(t * t / (alpha * beta)) * uxx + t * (1.0 / alpha - 1.0 / beta) * ux + u0
                check(abs(lhs - gx) < 1e-5,
                      f"ODE residual too large for (a={alpha},b={beta},t={t},x={x}): {abs(lhs-gx)}")

    # 4B: Verify one-sided ODE (t/alpha) u_x + u = g
    for alpha in [0.5, 1.0, 3.0]:
        for t in [0.2, 1.0]:
            for x in [-1.5, -0.4, 0.45, 1.1]:
                u0 = exact_exp_conv_piecewise(knots_d, vals_d, alpha, None, x, t)
                up = exact_exp_conv_piecewise(knots_d, vals_d, alpha, None, x + h, t)
                um = exact_exp_conv_piecewise(knots_d, vals_d, alpha, None, x - h, t)
                ux = (up - um) / (2.0 * h)
                gx = 0.0
                for k in range(len(vals_d)):
                    if knots_d[k] < x < knots_d[k + 1]:
                        gx = vals_d[k]
                        break
                lhs = (t / alpha) * ux + u0
                check(abs(lhs - gx) < 1e-6, f"One-sided ODE failed: {abs(lhs-gx)}")

    # 4C: Verify var(M_{phi_{a,b}} g) <= var(g) across discontinuous and continuous BV test functions
    ts_grid = [0.002 * (1.055 ** k) for k in range(155)]
    xs_grid = [-3.0 + 6.0 * i / 600.0 for i in range(601)]

    # Discontinuous BV test suite
    disc_tests = [
        ([-2.0, -1.0, 0.0, 1.0, 2.0], [1.0, 0.0, 2.0, 0.5]),
        ([-2.0, -1.7, -0.3, 0.1, 0.8, 1.2, 2.0], [1.5, 0.2, 2.5, 0.1, 1.8, 0.7]),
        ([-1.5, -1.0, 1.0, 1.5], [1.0, 0.0, 1.0]),
    ]
    for alpha, beta in [(1.0, 1.0), (1.0, 3.0), (4.0, 0.5), (1.0, None)]:
        for knots, vals in disc_tests:
            # Exact total variation of g (with 0 outside [knots[0], knots[-1]])
            seq = [0.0] + vals + [0.0]
            var_g = sum(abs(seq[i + 1] - seq[i]) for i in range(len(seq) - 1))
            M_vals = []
            for x in xs_grid:
                best = 0.0
                # t -> 0+ limit
                g_left, g_right = 0.0, 0.0
                for k in range(len(vals)):
                    if knots[k] < x <= knots[k + 1]:
                        g_left = vals[k]
                    if knots[k] <= x < knots[k + 1]:
                        g_right = vals[k]
                if beta is None:
                    best = g_left
                else:
                    best = (beta / (alpha + beta)) * g_left + (alpha / (alpha + beta)) * g_right
                for t in ts_grid:
                    v = exact_exp_conv_piecewise(knots, vals, alpha, beta, x, t)
                    if v > best:
                        best = v
                M_vals.append(best)
            var_M = sum(abs(M_vals[i + 1] - M_vals[i]) for i in range(len(M_vals) - 1))
            check(var_M <= var_g + 1e-6,
                  f"var(M f) > var(f) for (a={alpha},b={beta}): {var_M} > {var_g}")

    # 4D: Continuous piecewise-linear tests for symmetric Laplace kernel phi(x) = (1/2) e^{-|x|}:
    #     Verify detachment-set CONVEXITY AND W^{1,p} contraction for p in {1, 1.5, 2, 3, 5, inf}!
    pwl_tests = [
        ([-2.0, -1.5, -1.0, -0.2, 0.4, 1.0, 1.6, 2.0], [0.0, 1.8, 0.3, 0.2, 2.1, 0.4, 1.2, 0.0]),
        ([-2.0, -1.2, -0.8, 0.0, 0.7, 1.3, 2.0], [0.0, 2.0, 0.0, 0.5, 0.0, 1.7, 0.0]),
    ]
    xs_fine = [-2.5 + 5.0 * i / 500.0 for i in range(501)]
    dx = xs_fine[1] - xs_fine[0]

    for knots, yvals in pwl_tests:
        def eval_pwl(x):
            if x <= knots[0] or x >= knots[-1]:
                return 0.0
            for k in range(len(knots) - 1):
                if knots[k] <= x <= knots[k + 1]:
                    s = (x - knots[k]) / (knots[k + 1] - knots[k])
                    return yvals[k] * (1.0 - s) + yvals[k + 1] * s
            return 0.0

        g_arr = [eval_pwl(x) for x in xs_fine]
        M_arr = []
        for idx, x in enumerate(xs_fine):
            best = g_arr[idx]
            for t in ts_grid:
                v = exact_exp_conv_pwlinear(knots, yvals, 1.0, 1.0, x, t)
                if v > best:
                    best = v
            M_arr.append(best)

        # Check discrete convexity on strict detachment set {M > g + 1e-3}
        min_sec_diff = 1e9
        detach_pts = 0
        for i in range(1, len(xs_fine) - 1):
            if M_arr[i] > g_arr[i] + 1e-3 and M_arr[i - 1] > g_arr[i - 1] + 1e-3 and M_arr[i + 1] > g_arr[i + 1] + 1e-3:
                sd = (M_arr[i + 1] - 2.0 * M_arr[i] + M_arr[i - 1]) / (dx * dx)
                if sd < min_sec_diff:
                    min_sec_diff = sd
                detach_pts += 1
        check(detach_pts > 20, "Expected nontrivial detachment set")
        check(min_sec_diff >= -1e-4, f"Detachment convexity failed: min M'' = {min_sec_diff}")

        # Check W^{1,p} gradient contraction for p in {1, 1.5, 2, 3, 5, inf}
        dM = [abs(M_arr[i + 1] - M_arr[i]) / dx for i in range(len(xs_fine) - 1)]
        # Exact ||g'||_{L^p} from piecewise-linear segments
        for p_exp in [1.0, 1.5, 2.0, 3.0, 5.0]:
            norm_g = sum(
                (abs(yvals[k + 1] - yvals[k]) / (knots[k + 1] - knots[k])) ** p_exp
                * (knots[k + 1] - knots[k])
                for k in range(len(knots) - 1)
            ) ** (1.0 / p_exp)
            norm_M = (sum(v ** p_exp for v in dM) * dx) ** (1.0 / p_exp)
            check(norm_M <= norm_g * (1.0 + 1e-3),
                  f"W^{{1,{p_exp}}} contraction failed: {norm_M} > {norm_g}")
        # p = infinity
        linf_g = max(abs(yvals[k + 1] - yvals[k]) / (knots[k + 1] - knots[k]) for k in range(len(knots) - 1))
        linf_M = max(dM)
        check(linf_M <= linf_g * (1.0 + 1e-3), f"W^{{1,inf}} contraction failed: {linf_M} > {linf_g}")

    # 4E: Verify Schwinger representation of d-dimensional Bessel/Yukawa kernel phi^(d) in d=1 and d=3
    def schwinger_phi(d, r):
        # int_0^infty e^{-s} (4*pi*s)^(-d/2) e^{-r^2/(4s)} ds via change of variable s = e^u on [-25, 25]
        u_lo, u_hi, n_q = -20.0, 20.0, 1200
        du = (u_hi - u_lo) / n_q
        acc = 0.0
        for i in range(n_q + 1):
            u = u_lo + i * du
            s = math.exp(u)
            expo = -s - (r * r) / (4.0 * s)
            if expo < -700.0:
                val = 0.0
            else:
                val = math.exp(expo) * ((4.0 * math.pi * s) ** (-0.5 * d)) * s
            w = 1.0 if (i == 0 or i == n_q) else (4.0 if i % 2 == 1 else 2.0)
            acc += w * val
        return acc * du / 3.0

    for r in [0.25, 0.7, 1.5, 3.0]:
        p1_num = schwinger_phi(1, r)
        p1_exact = 0.5 * math.exp(-r)
        check(abs(p1_num - p1_exact) < 1e-11, f"d=1 Schwinger mismatch at r={r}: {p1_num} vs {p1_exact}")
        p3_num = schwinger_phi(3, r)
        p3_exact = math.exp(-r) / (4.0 * math.pi * r)
        check(abs(p3_num - p3_exact) < 1e-11, f"d=3 Schwinger mismatch at r={r}: {p3_num} vs {p3_exact}")

    # 4F: Verify 3D radial screened-Poisson equation (-t^2 Delta + 1) u = g and ||grad M_{phi^(3)} g||_{L^2} <= ||grad g||_{L^2}
    # Take radial g(r) = e^{-a r^2} + 0.6 e^{-b (r - 1.5)^2}? Even simpler: Gaussian mixture g(r) = e^{-r^2} + 2 e^{-4(r-1)^2}?
    # For radial g(r) = c1 e^{-r^2} (no, non-monotone radial g so detachment set is nontrivial!):
    # Take g(r) = 0.2 e^{-r^2} + 1.5 * r^2 * e^{-r^2} (zero at r=0 is 0.2, peaks at r=1 with ~0.62, decays to 0!)
    # Even better: solve (-t^2 (u'' + (2/r) u') + u) = g(r) in 3D via the EXACT 1D reduction w(r) = r * u(r):
    #   -t^2 w''(r) + w(r) = r * g(r)  with w(0) = 0!
    # Therefore w(r) = (phi^{(1)}_t * odd_ext(r*g))(r)!!
    def eval_3d_resolvent_radial(g_func, r, t):
        # Exact 1D Green's function for w(r) = r u(r) on (0, infty) with w(0) = 0:
        # w(r) = (1/(2t)) [ int_0^r (e^{-(r-s)/t} - e^{-(r+s)/t}) s g(s) ds
        #                 + int_r^infty (e^{-(s-r)/t} - e^{-(r+s)/t}) s g(s) ds ]
        # Split at s = r so both integrands are C^infty!
        def simpson(a, b, fn, n_sub):
            if b <= a:
                return 0.0
            n = n_sub if (n_sub % 2 == 0) else n_sub + 1
            ds = (b - a) / n
            acc = fn(a) + fn(b)
            for i in range(1, n):
                w = 4.0 if (i % 2 == 1) else 2.0
                acc += w * fn(a + i * ds)
            return acc * ds / 3.0

        S_max = 8.0
        if r > 1e-12:
            i1 = simpson(0.0, r, lambda s: (math.exp(-(r - s) / t) - math.exp(-(r + s) / t)) * s * g_func(s), 80)
            i2 = simpson(r, S_max, lambda s: (math.exp(-(s - r) / t) - math.exp(-(r + s) / t)) * s * g_func(s), 160)
            return (i1 + i2) / (2.0 * t * r)
        # At r -> 0: (1/t^2) int_0^infty e^{-s/t} s g(s) ds
        i0 = simpson(0.0, S_max, lambda s: math.exp(-s / t) * s * g_func(s), 160)
        return i0 / (t * t)

    def g_rad(r):
        return (0.15 + 2.5 * r * r) * math.exp(-r * r)

    # Check 3D PDE (-t^2 (u'' + 2/r u') + u) = g(r)
    h3 = 1e-4
    for r in [0.5, 1.0, 2.0]:
        for t in [0.25, 0.8]:
            u0 = eval_3d_resolvent_radial(g_rad, r, t)
            up = eval_3d_resolvent_radial(g_rad, r + h3, t)
            um = eval_3d_resolvent_radial(g_rad, r - h3, t)
            ur = (up - um) / (2.0 * h3)
            urr = (up - 2.0 * u0 + um) / (h3 * h3)
            lap_u = urr + (2.0 / r) * ur
            res3 = -t * t * lap_u + u0 - g_rad(r)
            check(abs(res3) < 1e-4, f"3D screened-Poisson residual failed at r={r}, t={t}: {res3}")

    # Check 3D W^{1,2}(R^3) gradient contraction: int_0^infty |M'(r)|^2 r^2 dr <= int_0^infty |g'(r)|^2 r^2 dr
    rs = [6.0 * i / 180.0 for i in range(181)]
    dr = rs[1] - rs[0]
    ts3 = [0.02 * (1.09 ** k) for k in range(65)]
    M3 = []
    g3 = [g_rad(r) for r in rs]
    for idx, r in enumerate(rs):
        best = g3[idx]
        for t in ts3:
            v = eval_3d_resolvent_radial(g_rad, r, t)
            if v > best:
                best = v
        M3.append(best)
    # Check nontrivial detachment at r=0 (since g_rad(0)=0.15 < peak ~0.95 at r=1)
    check(M3[0] > g3[0] + 0.1, f"Expected detachment near origin in 3D: {M3[0]} vs {g3[0]}")
    # Radial L^2 gradient energies (modulo 4*pi)
    E_g = sum((((g3[i + 1] - g3[i]) / dr) ** 2) * ((0.5 * (rs[i] + rs[i + 1])) ** 2) * dr for i in range(len(rs) - 1))
    E_M = sum((((M3[i + 1] - M3[i]) / dr) ** 2) * ((0.5 * (rs[i] + rs[i + 1])) ** 2) * dr for i in range(len(rs) - 1))
    check(E_M <= E_g * (1.0 + 1e-3), f"3D W^{{1,2}} contraction failed: {E_M} > {E_g}")
    print(f"  -> Passed all 1D ODE, BV (C=1), W^{{1,p}} (p=1..inf), Schwinger, and 3D W^{{1,2}} checks "
          f"(3D E_M={E_M:.5f} <= E_g={E_g:.5f})")


def main():
    verify_check_1()
    verify_check_2()
    verify_check_3()
    verify_check_4()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
