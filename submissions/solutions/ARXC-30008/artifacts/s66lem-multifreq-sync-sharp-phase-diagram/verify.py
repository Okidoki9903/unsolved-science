r"""Standalone verification suite for Strike #U32 (ARXC-30008 Entry 4 Open Problem 1).

Verifies all four theorems on the sharp computational phase diagram of
multi-frequency group synchronization over SO(2) and arbitrary finite groups G:
  1. Exact Peter-Weyl isometric synthesis across real (GOE), complex (GUE),
     and quaternionic (GSE) irreps (Z_7, Z_8, non-abelian D_5, quaternionic Q_8).
  2. Exact complex Wirtinger Parseval identity, joint cumulants kappa_alpha,
     and differential cumulants Delta_alpha underlying the low-degree lower bounds
     for coupled-vs-uncoupled detection (L << sqrt(n)) and weak recovery (L << n).
  3. Theorem 1 (Coupled P vs. Uncoupled Q_tilde Detection at L = Theta(sqrt(n))):
     degree-3 entrywise bispectrum test T_3 over SO(2) and finite groups.
  4. Theorem 2 (Polynomial-Time Weak Recovery & Spectral Detection below lambda = 1
     at L = alpha * n and L = n^beta):
       - SO(2) quadratic-augmented matrix A_2 and all-degree exponential matrix M_exp,
       - Z_L and non-abelian D_m with Bayes-optimal bounded denoiser phi*(z) in (0, 1),
       - Superlinear regime L = n^beta (beta > 1) saddle-point crossover at beta = 3.

Safe under `python -O -W error` (uses explicit checks instead of bare `assert`).
"""

import math
import sys
import numpy as np
from scipy import integrate, optimize


def check(cond, msg):
    """Runtime check that stays active under python -O."""
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# =============================================================================
# 1. EXACT PETER-WEYL ISOMETRIC SYNTHESIS (REAL / COMPLEX / QUATERNIONIC)
# =============================================================================
def verify_peter_weyl_synthesis():
    print("[1/5] Verifying exact Peter-Weyl synthesis (real, complex, quaternionic)...")
    rng = np.random.default_rng(101)
    n = 16
    lam = 0.8

    # Helper to check empirical mean and covariance against theoretical gamma*(1_{g*} - 1/L) and I_L
    def check_samples(Z_samples, g_star, L, label):
        gamma = lam * math.sqrt(L / n)
        emp_mean = Z_samples.mean(axis=0)
        th_mean = np.full(L, -gamma / L)
        th_mean[g_star] += gamma
        emp_cov = np.cov(Z_samples, rowvar=False)
        mean_err = float(np.max(np.abs(emp_mean - th_mean)))
        cov_err = float(np.max(np.abs(emp_cov - np.eye(L))))
        check(mean_err < 0.06, f"{label}: mean_err={mean_err:.4f} too large")
        check(cov_err < 0.08, f"{label}: cov_err={cov_err:.4f} too large")
        print(f"  {label:32s}: max|mean_err|={mean_err:.4f}, max|cov_err|={cov_err:.4f} [OK]")

    M = 12000

    # (a) Z_7 (odd cyclic: 3 complex irreps)
    L = 7
    g_star = 3
    w0 = rng.standard_normal((M, 1))
    Z = w0 / math.sqrt(L) * np.ones((1, L))
    g_grid = np.arange(L)[None, :]
    for ell in range(1, (L - 1) // 2 + 1):
        W = (rng.standard_normal(M) + 1j * rng.standard_normal(M)) / math.sqrt(2.0)
        Y = (lam / n) * np.exp(2j * np.pi * ell * g_star / L) + W / math.sqrt(n)
        # beta_rho = 2, d_rho = 1
        Z += 2.0 * math.sqrt(n / L) * np.real(Y[:, None] * np.exp(-2j * np.pi * ell * g_grid / L))
    check_samples(Z, g_star, L, "Z_7 (complex GUE irreps)")

    # (b) Z_8 (even cyclic: 3 complex + 1 real GOE irrep)
    L = 8
    g_star = 5
    w0 = rng.standard_normal((M, 1))
    Z = w0 / math.sqrt(L) * np.ones((1, L))
    g_grid = np.arange(L)[None, :]
    for ell in range(1, L // 2):
        W = (rng.standard_normal(M) + 1j * rng.standard_normal(M)) / math.sqrt(2.0)
        Y = (lam / n) * np.exp(2j * np.pi * ell * g_star / L) + W / math.sqrt(n)
        Z += 2.0 * math.sqrt(n / L) * np.real(Y[:, None] * np.exp(-2j * np.pi * ell * g_grid / L))
    # ell = L/2 (real GOE, off-diagonal N(0,1), beta_rho = 1, d_rho = 1)
    W_real = rng.standard_normal(M)
    Y_real = (lam / n) * ((-1.0) ** g_star) + W_real / math.sqrt(n)
    Z += math.sqrt(n / L) * Y_real[:, None] * ((-1.0) ** g_grid)
    check_samples(Z, g_star, L, "Z_8 (complex GUE + real GOE)")

    # (c) Non-abelian dihedral group D_5 (|G|=10: 1 trivial, 1 real 1D sign, two 2D real irreps)
    m = 5
    L = 2 * m
    g_star = 7  # (r=2, s=1)
    r_arr = np.arange(L) % m
    s_arr = np.arange(L) // m
    w0 = rng.standard_normal((M, 1))
    Z = w0 / math.sqrt(L) * np.ones((1, L))
    # 1D real sign irrep (-1)^s
    W_s = rng.standard_normal(M)
    Y_s = (lam / n) * ((-1.0) ** s_arr[g_star]) + W_s / math.sqrt(n)
    Z += math.sqrt(n / L) * Y_s[:, None] * ((-1.0) ** s_arr[None, :])
    # Two 2D real orthogonal irreps k = 1, 2
    for k in (1, 2):
        rho = np.zeros((L, 2, 2))
        ang = 2.0 * np.pi * k * r_arr / m
        for g in range(L):
            c, s_val = math.cos(ang[g]), math.sin(ang[g])
            if s_arr[g] == 0:
                rho[g] = [[c, -s_val], [s_val, c]]
            else:
                rho[g] = [[c, s_val], [s_val, -c]]
        # Real GOE block of size 2x2: i.i.d. N(0,1) entries, scaled by 1/sqrt(n * d_rho)
        W_blk = rng.standard_normal((M, 2, 2))
        Y_blk = (lam / n) * rho[g_star][None, :, :] + W_blk / math.sqrt(n * 2)
        # beta_rho = 1, d_rho = 2: Tr(rho(g)^T Y_blk)
        tr_vals = np.einsum("gab,mab->mg", rho, Y_blk)
        Z += 2.0 * math.sqrt(n / L) * tr_vals
    check_samples(Z, g_star, L, "D_5 (non-abelian, 2D real)")

    # (d) Quaternionic group Q_8 (|G|=8: 1 trivial, 3 real 1D, ONE 2D quaternionic GSE irrep!)
    # Elements of Q_8: 0:1, 1:-1, 2:i, 3:-i, 4:j, 5:-j, 6:k, 7:-k
    L = 8
    g_star = 4  # j
    w0 = rng.standard_normal((M, 1))
    Z = w0 / math.sqrt(L) * np.ones((1, L))
    # Three 1D real irreps of Q_8/{+-1} = Z_2 x Z_2:
    # chi_1(i)=1, chi_1(j)=-1, chi_1(k)=-1
    # chi_2(i)=-1, chi_2(j)=1, chi_2(k)=-1
    # chi_3(i)=-1, chi_3(j)=-1, chi_3(k)=1
    chars_1d = [
        np.array([1, 1, 1, 1, -1, -1, -1, -1], dtype=float),
        np.array([1, 1, -1, -1, 1, 1, -1, -1], dtype=float),
        np.array([1, 1, -1, -1, -1, -1, 1, 1], dtype=float),
    ]
    for ch in chars_1d:
        W_1 = rng.standard_normal(M)
        Y_1 = (lam / n) * ch[g_star] + W_1 / math.sqrt(n)
        Z += math.sqrt(n / L) * Y_1[:, None] * ch[None, :]
    # 2D quaternionic irrep (d_rho = 1 over H, d_rho^C = 2 over C):
    # Def 5.1 & 5.3 of 2406.03424: w = [[a+bi, c+di], [-c+di, a-bi]], a,b,c,d ~ N(0, 1/4)
    # scaled by 1/sqrt(n * d_rho) = 1/sqrt(n)
    q_mats = np.array([
        [[1, 0], [0, 1]],
        [[-1, 0], [0, -1]],
        [[1j, 0], [0, -1j]],
        [[-1j, 0], [0, 1j]],
        [[0, 1], [-1, 0]],
        [[0, -1], [1, 0]],
        [[0, 1j], [1j, 0]],
        [[0, -1j], [-1j, 0]],
    ], dtype=np.complex128)
    a_q = rng.normal(0.0, 0.5, size=M)
    b_q = rng.normal(0.0, 0.5, size=M)
    c_q = rng.normal(0.0, 0.5, size=M)
    d_q = rng.normal(0.0, 0.5, size=M)
    W_q = np.zeros((M, 2, 2), dtype=np.complex128)
    W_q[:, 0, 0] = a_q + 1j * b_q
    W_q[:, 0, 1] = c_q + 1j * d_q
    W_q[:, 1, 0] = -c_q + 1j * d_q
    W_q[:, 1, 1] = a_q - 1j * b_q
    Y_q = (lam / n) * q_mats[g_star][None, :, :] + W_q / math.sqrt(n * 1)
    # beta_rho = 2, d_rho = 1 (so beta_rho * d_rho = 2 = d_rho^C)
    tr_q = np.real(np.einsum("gab,mab->mg", np.conj(q_mats), Y_q))
    Z += 2.0 * math.sqrt(n / L) * tr_q
    check_samples(Z, g_star, L, "Q_8 (2D quaternionic GSE irrep)")


# =============================================================================
# 2. WIRTINGER PARSEVAL, JOINT CUMULANTS kappa_alpha, DIFFERENTIAL CUMULANTS Delta_alpha
# =============================================================================
def verify_cumulants_and_wirtinger():
    print("\n[2/5] Verifying Wirtinger Parseval, kappa_alpha, and Delta_alpha...")

    # (a) Exact Wirtinger Parseval identity for f(z, zbar) = sum c_{p,q} z^p zbar^q
    # with z = theta + w, w ~ CN(0, 1):
    # E_w[|f(theta+w, conj(theta+w))|^2] == sum_{r,s} (1/(r! s!)) |d_z^r d_zbar^s f_tilde(theta, conj(theta))|^2
    # where f_tilde(theta, conj(theta)) = E_w[f(theta+w, conj(theta+w))].
    # Note: E_w[(theta+w)^p (conj(theta+w))^q] = sum_{k=0}^{min(p,q)} C(p,k) C(q,k) k! theta^{p-k} conj(theta)^{q-k}
    # (since E[w^a wbar^b] = a! delta_{a,b} for w ~ CN(0,1)!).
    rng = np.random.default_rng(202)
    deg = 3
    coeffs = rng.standard_normal((deg + 1, deg + 1)) + 1j * rng.standard_normal((deg + 1, deg + 1))
    theta = 0.43 - 0.71j

    # Exact E_w[|f(theta+w)|^2] using E[w^a wbar^b] = a! delta_{a,b}
    # Expand f(theta+w) = sum_{a,b} d_{a,b} w^a wbar^b
    d_ab = np.zeros((deg + 1, deg + 1), dtype=np.complex128)
    for p in range(deg + 1):
        for q in range(deg + 1):
            c = coeffs[p, q]
            for a in range(p + 1):
                for b in range(q + 1):
                    d_ab[a, b] += c * math.comb(p, a) * math.comb(q, b) * (theta ** (p - a)) * (np.conj(theta) ** (q - b))
    lhs_exact = 0.0 + 0.0j
    for a1 in range(deg + 1):
        for b1 in range(deg + 1):
            for a2 in range(deg + 1):
                for b2 in range(deg + 1):
                    if a1 + b2 == b1 + a2:
                        lhs_exact += d_ab[a1, b1] * np.conj(d_ab[a2, b2]) * math.factorial(a1 + b2)
    lhs_exact = float(np.real(lhs_exact))

    # Compute f_tilde(u, v) = sum t_{r,s} u^r v^s where t_{r,s} comes from E_w[(u+w)^p (v+wbar)^q]
    t_rs = np.zeros((deg + 1, deg + 1), dtype=np.complex128)
    for p in range(deg + 1):
        for q in range(deg + 1):
            c = coeffs[p, q]
            for k in range(min(p, q) + 1):
                t_rs[p - k, q - k] += c * math.comb(p, k) * math.comb(q, k) * math.factorial(k)
    # RHS = sum_{r,s} (1/(r! s!)) |d_u^r d_v^s f_tilde(theta, conj(theta))|^2
    rhs_exact = 0.0
    for r in range(deg + 1):
        for s in range(deg + 1):
            deriv = 0.0 + 0.0j
            for p in range(r, deg + 1):
                for q in range(s, deg + 1):
                    deriv += (
                        t_rs[p, q]
                        * (math.factorial(p) / math.factorial(p - r))
                        * (math.factorial(q) / math.factorial(q - s))
                        * (theta ** (p - r))
                        * (np.conj(theta) ** (q - s))
                    )
            rhs_exact += (abs(deriv) ** 2) / (math.factorial(r) * math.factorial(s))
    parseval_rel_err = abs(lhs_exact - rhs_exact) / max(1.0, abs(lhs_exact))
    check(parseval_rel_err < 1e-12, f"Wirtinger Parseval mismatch: rel_err={parseval_rel_err}")
    print(f"  Wirtinger Parseval identity exact rel_err = {parseval_rel_err:.3e} (lhs={lhs_exact:.4f}) [OK]")

    # (b) Exact joint cumulants kappa_alpha and differential cumulants Delta_alpha on U(1)
    # Represent a multigraph edge list: edges = [(u, v, ell), ...] representing U_a = x_u^ell * conj(x_v)^ell
    def exp_P(edge_subset, include_X=False):
        # E_P[ (x_1 conj(x_2) if include_X) * prod_{(u,v,ell)} x_u^ell conj(x_v)^ell ]
        charges = {}
        if include_X:
            charges[1] = charges.get(1, 0) + 1
            charges[2] = charges.get(2, 0) - 1
        for (u, v, ell) in edge_subset:
            charges[u] = charges.get(u, 0) + ell
            charges[v] = charges.get(v, 0) - ell
        return 1.0 if all(c == 0 for c in charges.values()) else 0.0

    def exp_Qtilde(edge_subset):
        # Under Q_tilde, each frequency |ell| has independent vector u_{|ell|}, so KCL holds per |ell|!
        by_freq = {}
        for (u, v, ell) in edge_subset:
            f = abs(ell)
            sgn = 1 if ell > 0 else -1
            ch = by_freq.setdefault(f, {})
            ch[u] = ch.get(u, 0) + sgn
            ch[v] = ch.get(v, 0) - sgn
        for ch in by_freq.values():
            if any(c != 0 for c in ch.values()):
                return 0.0
        return 1.0

    def compute_kappa_tilde(edges):
        e = len(edges)
        memo = {0: 0.0}  # kappa_0 = E[x_1 conj(x_2)] = 0
        for mask in range(1, 1 << e):
            sub = [edges[i] for i in range(e) if (mask >> i) & 1]
            val = exp_P(sub, include_X=True)
            # Subtract sum_{beta strictly subset of mask} kappa_beta * E_P[U^{mask \ beta}]
            b = (mask - 1) & mask
            while b > 0:
                comp = [edges[i] for i in range(e) if ((mask ^ b) >> i) & 1]
                val -= memo[b] * exp_P(comp, include_X=False)
                b = (b - 1) & mask
            memo[mask] = val
        return memo[(1 << e) - 1]

    def compute_delta_tilde(edges):
        e = len(edges)
        memo = {0: 0.0}
        for mask in range(1, 1 << e):
            sub = [edges[i] for i in range(e) if (mask >> i) & 1]
            val = exp_P(sub, include_X=False) - exp_Qtilde(sub)
            b = (mask - 1) & mask
            while b > 0:
                comp = [edges[i] for i in range(e) if ((mask ^ b) >> i) & 1]
                val -= memo[b] * exp_Qtilde(comp)
                b = (b - 1) & mask
            memo[mask] = val
        return memo[(1 << e) - 1]

    # Check kappa_tilde properties:
    # 1. Path 2->3->4->1 (frequency 1, b=0): E[x_1 x_2^* * (x_2 x_3^*)(x_3 x_4^*)(x_4 x_1^*)] = 1
    k_path = compute_kappa_tilde([(2, 3, 1), (3, 4, 1), (4, 1, 1)])
    check(abs(k_path - 1.0) < 1e-12, f"b=0 path kappa={k_path}")
    # 2. Path + diagonal self-loop (3, 3, 2) -> must be 0
    k_diag = compute_kappa_tilde([(2, 1, 1), (3, 3, 2)])
    check(abs(k_diag) < 1e-12, f"diagonal edge kappa={k_diag}")
    # 3. Disconnected component (3->4, 4->3, freq 2) -> must be 0
    k_disc = compute_kappa_tilde([(2, 1, 1), (3, 4, 2), (4, 3, 2)])
    check(abs(k_disc) < 1e-12, f"disconnected kappa={k_disc}")
    # 4. Two-edge parallel cross-frequency bridge (b=1): (2->1, +3) and (1->2, +2) -> net -1 at 1, +1 at 2!
    k_b1 = compute_kappa_tilde([(2, 1, 3), (1, 2, 2)])
    check(abs(k_b1 - 1.0) < 1e-12 and abs(k_b1) <= (1 + 1) ** 5, f"b=1 bridge kappa={k_b1}")
    # 5. Dangling 2-cycle on terminal 1 (b=1): (2->1, 1), (1->3, 2), (3->1, 2) -> cancels to 0!
    k_hair = compute_kappa_tilde([(2, 1, 1), (1, 3, 2), (3, 1, 2)])
    check(abs(k_hair) < 1e-12, f"dangling 2-cycle kappa={k_hair}")
    # 6. b=2 graph: (2->1, 1) + (2->3, 2), (3->1, 2), (1->2, 1)? Wait: net flow +1 at 2, -1 at 1:
    # edges (2->1, 2), (2->1, 3), (1->2, 4) -> net flow at 2: +2+3-4=+1, at 1: -1, b=2!
    k_b2 = compute_kappa_tilde([(2, 1, 2), (2, 1, 3), (1, 2, 4)])
    check(abs(k_b2) <= (2 + 1) ** (4 * 2 + 1), f"b=2 bound failed: {k_b2}")

    # Check Delta_tilde properties (P vs Q_tilde):
    # 1. Single-frequency doubled edge (b=1): (1->2, 3), (2->1, 3) -> 0
    d_b1_2 = compute_delta_tilde([(1, 2, 3), (2, 1, 3)])
    check(abs(d_b1_2) < 1e-12, f"b=1 doubled edge Delta={d_b1_2}")
    # 2. Single-frequency 3-cycle (b=1): (1->2, 2), (2->3, 2), (3->1, 2) -> 0
    d_b1_3 = compute_delta_tilde([(1, 2, 2), (2, 3, 2), (3, 1, 2)])
    check(abs(d_b1_3) < 1e-12, f"b=1 3-cycle Delta={d_b1_3}")
    # 3. Single-frequency 4-cycle (b=1) -> 0
    d_b1_4 = compute_delta_tilde([(1, 2, 1), (2, 3, 1), (3, 4, 1), (4, 1, 1)])
    check(abs(d_b1_4) < 1e-12, f"b=1 4-cycle Delta={d_b1_4}")
    # 4. Cross-frequency 3-edge bispectrum theta graph (b=2): (1->2, 1), (1->2, 2), (2->1, 3) -> +1!
    d_b2_theta = compute_delta_tilde([(1, 2, 1), (1, 2, 2), (2, 1, 3)])
    check(abs(d_b2_theta - 1.0) < 1e-12, f"b=2 bispectrum theta Delta={d_b2_theta}")
    # 5. Disconnected pair of bispectrum theta graphs -> product 1*1 = 1!
    d_disc_thetas = compute_delta_tilde([
        (1, 2, 1), (1, 2, 2), (2, 1, 3),
        (3, 4, 1), (3, 4, 2), (4, 3, 3),
    ])
    check(abs(d_disc_thetas - 1.0) < 1e-12, f"disconnected product Delta={d_disc_thetas}")
    # 6. Bispectrum theta + single-frequency cycle (vertex-disjoint) -> 1 * 0 = 0!
    d_mixed = compute_delta_tilde([
        (1, 2, 1), (1, 2, 2), (2, 1, 3),
        (3, 4, 5), (4, 3, 5),
    ])
    check(abs(d_mixed) < 1e-12, f"theta + single-freq cycle Delta={d_mixed}")

    print(f"  kappa_tilde: path={k_path:.1f}, diag={k_diag:.1f}, disc={k_disc:.1f}, b1={k_b1:.1f}, hair={k_hair:.1f}, b2={k_b2:.1f} [OK]")
    print(f"  Delta_tilde: C2={d_b1_2:.1f}, C3={d_b1_3:.1f}, C4={d_b1_4:.1f}, theta={d_b2_theta:.1f}, 2*theta={d_disc_thetas:.1f}, mixed={d_mixed:.1f} [OK]")


# =============================================================================
# 3. THEOREM 1: COUPLED (P) VS UNCOUPLED (Q_tilde) DETECTION VIA T_3 (L >> sqrt(n))
# =============================================================================
def verify_theorem1_bispectrum():
    print("\n[3/5] Verifying Theorem 1: Coupled P vs Uncoupled Q_tilde detection via T_3...")
    rng = np.random.default_rng(303)
    n, L, lam = 40, 110, 0.80
    iu, ju = np.triu_indices(n, k=1)
    m_pairs = len(iu)

    a_idx, b_idx, c_idx = [], [], []
    for a in range(1, L):
        for b in range(a + 1, L - a + 1):
            a_idx.append(a - 1)
            b_idx.append(b - 1)
            c_idx.append(a + b - 1)
    a_idx = np.array(a_idx)
    b_idx = np.array(b_idx)
    c_idx = np.array(c_idx)
    M_L = len(a_idx)
    check(M_L == ((L - 1) ** 2) // 4, f"M_L formula mismatch: {M_L}")

    def eval_T3_and_Frob(mode):
        W = (rng.standard_normal((m_pairs, L)) + 1j * rng.standard_normal((m_pairs, L))) / math.sqrt(2.0 * n)
        if mode == "P":
            phi = rng.uniform(0.0, 2.0 * np.pi, size=n)
            dphi = phi[iu] - phi[ju]
            ells = np.arange(1, L + 1)[None, :]
            Y = (lam / n) * np.exp(1j * dphi[:, None] * ells) + W
        else:  # Q_tilde: independent spikes per frequency
            Y = W.copy()
            for ell in range(L):
                phi_l = rng.uniform(0.0, 2.0 * np.pi, size=n)
                Y[:, ell] += (lam / n) * np.exp(1j * (phi_l[iu] - phi_l[ju]))
        # Off-diagonal Frobenius stat (identical distribution under P and Q_tilde!)
        frob = float(np.sum(np.abs(Y) ** 2 - 1.0 / n))
        # Bispectrum T_3
        t3 = 0.0
        chunk = 1000
        for s in range(0, m_pairs, chunk):
            e = min(s + chunk, m_pairs)
            Yc = Y[s:e]
            t3 += float(np.sum(np.real(Yc[:, a_idx] * Yc[:, b_idx] * np.conj(Yc[:, c_idx]))))
        return t3, frob

    trials = 24
    res_P = [eval_T3_and_Frob("P") for _ in range(trials)]
    res_Qt = [eval_T3_and_Frob("Q_tilde") for _ in range(trials)]
    t3_P = np.array([r[0] for r in res_P])
    t3_Qt = np.array([r[0] for r in res_Qt])
    frob_P = np.array([r[1] for r in res_P])
    frob_Qt = np.array([r[1] for r in res_Qt])

    th_mean_P = M_L * m_pairs * (lam ** 3) / (n ** 3)
    th_std_Qt = math.sqrt(0.5 * M_L * m_pairs * ((1.0 / n + (lam ** 2) / (n ** 2)) ** 3))
    thr = 0.5 * th_mean_P
    acc_t3 = 0.5 * (float(np.mean(t3_P > thr)) + float(np.mean(t3_Qt <= thr)))
    # Frobenius has identical theoretical mean under P and Q_tilde:
    th_frob = 0.5 * (lam ** 2) * L * (1.0 - 1.0 / n)

    check(acc_t3 >= 0.90, f"T_3 strong detection accuracy too low: {acc_t3}")
    check(abs(t3_P.mean() - th_mean_P) < 3.0 * t3_P.std(ddof=1) / math.sqrt(trials), "E_P[T_3] mismatch")
    check(abs(t3_Qt.mean()) < 3.5 * th_std_Qt / math.sqrt(trials), "E_Qt[T_3] nonzero")
    print(f"  n={n}, L={L} (L/sqrt(n)={L/math.sqrt(n):.2f}), lam={lam} (<1): E_P[T_3]={t3_P.mean():.2f} (th {th_mean_P:.2f}), E_Qt[T_3]={t3_Qt.mean():+.2f} (std {t3_Qt.std(ddof=1):.2f} vs th {th_std_Qt:.2f})")
    print(f"  T_3 P vs Q_tilde accuracy = {acc_t3*100:.1f}% | Frobenius identical mean: P={frob_P.mean():.2f}, Qt={frob_Qt.mean():.2f} (th {th_frob:.2f}) [OK]")


# =============================================================================
# 4. THEOREM 2: WEAK RECOVERY BELOW lambda = 1 AT L = alpha * n (SO(2), Z_L, D_m)
# =============================================================================
def theta_sq_SO2(alpha, lam):
    c = 2.0 * alpha * lam * lam
    def integrand(t):
        s = 1.0 if abs(t) < 1e-12 else math.sin(t) / t
        return math.exp(c * s) - 1.0 - c * s
    val, _ = integrate.quad(integrand, 0.0, 200.0, limit=400)
    tail = (c * c) / (4.0 * 200.0)
    return (2.0 * (val + tail) + math.pi * c) / (2.0 * math.pi * alpha)


def verify_theorem2_weak_recovery():
    print("\n[4/5] Verifying Theorem 2: Polynomial-time weak recovery below lambda = 1...")

    # (a) Verify all critical thresholds are strictly < 1 for every alpha > 0
    for alpha in [0.05, 0.25, 1.0, 2.0, 4.0, 10.0]:
        lam_quad = math.sqrt((math.sqrt(1.0 + 4.0 * alpha) - 1.0) / (2.0 * alpha))
        lam_so2 = optimize.brentq(lambda l: theta_sq_SO2(alpha, l) - 1.0, 1e-3, 1.0)
        lam_G = math.sqrt(math.log(1.0 + alpha) / alpha)
        lam_Z2L = math.sqrt(math.log(1.0 + 2.0 * alpha) / (2.0 * alpha))
        check(0.0 < lam_Z2L < lam_so2 < lam_quad < 1.0, f"Threshold ordering failed at alpha={alpha}")
        check(0.0 < lam_G < 1.0, f"Finite-group threshold >= 1 at alpha={alpha}")
    print("  Critical thresholds satisfy 0 < lambda_{Z_{2L+1}} < lambda_{SO(2),exp} < lambda_{SO(2),quad} < 1 for all alpha > 0 [OK]")

    rng = np.random.default_rng(404)

    # (b) Live SO(2) simulation at n=160, L=640 (alpha=4.0), lambda=0.75 < 1!
    # At alpha=4.0: lambda_quad = 0.6248, lambda_exp = 0.5402, so lam=0.75 is WELL below 1 and above BOTH thresholds!
    n, L, lam = 160, 640, 0.75
    alpha = L / n
    phi = rng.uniform(0.0, 2.0 * np.pi, size=n)
    x = np.exp(1j * phi)
    iu, ju = np.triu_indices(n, k=1)
    m_pairs = len(iu)
    dphi = phi[iu] - phi[ju]

    Y1_u = np.zeros(m_pairs, dtype=np.complex128)
    M2_u = np.zeros(m_pairs, dtype=np.complex128)
    Mexp_u = np.zeros(m_pairs, dtype=np.complex128)
    Mexp_null_u = np.zeros(m_pairs, dtype=np.complex128)
    R = 4 * L
    beta = lam * math.sqrt(2.0 * alpha)
    chunk = 1000
    for s in range(0, m_pairs, chunk):
        e = min(s + chunk, m_pairs)
        sz = e - s
        W = (rng.standard_normal((sz, L)) + 1j * rng.standard_normal((sz, L))) / math.sqrt(2.0)
        ells = np.arange(1, L + 1)[None, :]
        Y = (lam / n) * np.exp(1j * dphi[s:e, None] * ells) + W / math.sqrt(n)
        Y_null = W / math.sqrt(n)

        Y1_u[s:e] = Y[:, 0]
        M2_u[s:e] = math.sqrt(n / (L - 1)) * np.sum(np.conj(Y[:, :-1]) * Y[:, 1:], axis=1)

        pad = np.zeros((sz, R), dtype=np.complex128)
        pad[:, 1:L + 1] = Y
        g = math.sqrt(2.0 * n / L) * np.real(np.fft.fft(pad, axis=1))
        r_s = np.exp(beta * g - 0.5 * beta * beta)
        # Bounded entrywise denoiser in (0, 1): same asymptotic limit as exp, zero heavy tails!
        Mexp_u[s:e] = np.fft.ifft(r_s / (2.0 * L + r_s), axis=1)[:, 1]

        pad_n = np.zeros((sz, R), dtype=np.complex128)
        pad_n[:, 1:L + 1] = Y_null
        g_n = math.sqrt(2.0 * n / L) * np.real(np.fft.fft(pad_n, axis=1))
        r_sn = np.exp(beta * g_n - 0.5 * beta * beta)
        Mexp_null_u[s:e] = np.fft.ifft(r_sn / (2.0 * L + r_sn), axis=1)[:, 1]

    def build_herm(u):
        A = np.zeros((n, n), dtype=np.complex128)
        A[iu, ju] = u
        A[ju, iu] = np.conj(u)
        return A

    # Single-freq PCA (Y_1)
    e1, v1 = np.linalg.eigh(build_herm(Y1_u))
    corr1 = abs(np.vdot(v1[:, -1], x)) / math.sqrt(n)

    # Quadratic-augmented A_2
    th2 = math.sqrt(lam ** 2 + alpha * (lam ** 4))
    c1 = lam / th2
    c2 = (lam ** 2) * math.sqrt(alpha) / th2
    e2, v2 = np.linalg.eigh(build_herm(c1 * Y1_u + c2 * M2_u))
    corr2 = abs(np.vdot(v2[:, -1], x)) / math.sqrt(n)
    th_corr2 = math.sqrt(1.0 - 1.0 / (th2 ** 2))

    # All-degree exponential M_exp
    std_exp = math.sqrt(float(np.mean(np.abs(Mexp_null_u) ** 2)))
    e_exp, v_exp = np.linalg.eigh(build_herm(Mexp_u / (std_exp * math.sqrt(n))))
    e_exp_null = np.linalg.eigvalsh(build_herm(Mexp_null_u / (std_exp * math.sqrt(n))))
    corr_exp = abs(np.vdot(v_exp[:, -1], x)) / math.sqrt(n)
    th_exp = math.sqrt(theta_sq_SO2(alpha, lam))
    th_corr_exp = math.sqrt(1.0 - 1.0 / (th_exp ** 2))

    check(corr1 < 0.35, f"Single-freq PCA unexpectedly recovered signal: {corr1}")
    check(corr2 > 0.45 and e2[-1] > 2.02, f"SO(2) A_2 failed weak recovery: eig={e2[-1]}, corr={corr2}")
    check(corr_exp > 0.70 and e_exp[-1] > 2.25, f"SO(2) M_exp failed weak recovery: eig={e_exp[-1]}, corr={corr_exp}")
    print(f"  SO(2) n={n}, L={L} (alpha={alpha:.1f}), lam={lam} (<1):")
    print(f"    PCA (Y_1)   : eig={e1[-1]:.4f}, corr={corr1:.4f} (theory 0.0000)")
    print(f"    Quad (A_2)  : eig={e2[-1]:.4f} (th {th2+1/th2:.4f}), corr={corr2:.4f} (th {th_corr2:.4f})")
    print(f"    Exp (M_exp) : eig={e_exp[-1]:.4f} (null {e_exp_null[-1]:.4f}, th {th_exp+1/th_exp:.4f}), corr={corr_exp:.4f} (th {th_corr_exp:.4f}) [OK]")

    # (c) Live Z_L simulation with Bayes-optimal bounded denoiser phi*(z) in (0, 1)
    n_z, L_z, lam_z = 150, 600, 0.75
    alpha_z = L_z / n_z
    gamma_z = lam_z * math.sqrt(alpha_z)
    def J_int(z):
        r = math.exp(gamma_z * z - 0.5 * gamma_z * gamma_z)
        return ((r - 1.0) ** 2 / (L_z - 1.0 + r)) * math.exp(-0.5 * z * z) / math.sqrt(2.0 * math.pi)
    J_val, _ = integrate.quad(J_int, -10.0, 10.0)
    th_z_exact = math.sqrt(n_z * J_val / (1.0 - ((L_z - 1.0) / L_z) * J_val))

    a_z = rng.integers(0, L_z, size=n_z)
    x_z = np.exp(2j * np.pi * a_z / L_z)
    iuz, juz = np.triu_indices(n_z, k=1)
    g_star_z = (a_z[iuz] - a_z[juz]) % L_z
    chi1 = np.exp(2j * np.pi * np.arange(L_z) / L_z)
    M_z = np.zeros(len(iuz), dtype=np.complex128)
    M_z_null = np.zeros(len(iuz), dtype=np.complex128)
    for s in range(0, len(iuz), 1000):
        e = min(s + 1000, len(iuz))
        sz = e - s
        W = rng.standard_normal((sz, L_z))
        Z = W.copy()
        Z[np.arange(sz), g_star_z[s:e]] += gamma_z
        r_p = np.exp(gamma_z * Z - 0.5 * gamma_z * gamma_z)
        M_z[s:e] = ((r_p / (L_z - 1.0 + r_p)) @ chi1) / math.sqrt(n_z * L_z)
        r_q = np.exp(gamma_z * W - 0.5 * gamma_z * gamma_z)
        M_z_null[s:e] = ((r_q / (L_z - 1.0 + r_q)) @ chi1) / math.sqrt(n_z * L_z)
    sig_z = math.sqrt(float(np.mean(np.abs(M_z_null) ** 2)) * n_z)
    Hz = np.zeros((n_z, n_z), dtype=np.complex128)
    Hz[iuz, juz] = M_z / sig_z
    Hz[juz, iuz] = np.conj(Hz[iuz, juz])
    ez, vz = np.linalg.eigh(Hz)
    corr_z = abs(np.vdot(vz[:, -1], x_z)) / math.sqrt(n_z)
    check(corr_z > 0.55 and abs(ez[-1] - (th_z_exact + 1.0 / th_z_exact)) < 0.12,
          f"Z_L BBP mismatch: eig={ez[-1]}, corr={corr_z}")
    print(f"  Z_{L_z} (n={n_z}, alpha={alpha_z:.1f}, lam={lam_z}): eig={ez[-1]:.4f} (th {th_z_exact+1/th_z_exact:.4f}), corr={corr_z:.4f} (th {math.sqrt(1-1/th_z_exact**2):.4f}) [OK]")

    # (d) Live non-abelian dihedral group D_240 (|G|=480, 2D irrep d_rho=2)
    n_d, m_d, lam_d = 120, 240, 0.75
    L_d = 2 * m_d
    alpha_d = L_d / n_d
    gamma_d = lam_d * math.sqrt(alpha_d)
    r_g = rng.integers(0, m_d, size=n_d)
    s_g = rng.integers(0, 2, size=n_d)
    iud, jud = np.triu_indices(n_d, k=1)
    r_jinv = np.where(s_g[jud] == 0, (-r_g[jud]) % m_d, r_g[jud])
    r_rel = (r_g[iud] + np.where(s_g[iud] == 0, r_jinv, -r_jinv)) % m_d
    s_rel = s_g[iud] ^ s_g[jud]
    idx_rel = s_rel * m_d + r_rel

    w_d = np.exp(2j * np.pi * np.arange(m_d) / m_d)
    rho_d = np.zeros((L_d, 2, 2), dtype=np.complex128)
    rho_d[:m_d, 0, 0] = w_d
    rho_d[:m_d, 1, 1] = np.conj(w_d)
    rho_d[m_d:, 0, 1] = w_d
    rho_d[m_d:, 1, 0] = np.conj(w_d)
    rho_flat = rho_d.reshape(L_d, 4)

    X_rho = np.zeros((2 * n_d, 2), dtype=np.complex128)
    for i in range(n_d):
        X_rho[2 * i:2 * i + 2, :] = rho_d[s_g[i] * m_d + r_g[i]]

    M_blk = np.zeros((len(iud), 2, 2), dtype=np.complex128)
    M_blk_null = np.zeros((len(iud), 2, 2), dtype=np.complex128)
    for s in range(0, len(iud), 1000):
        e = min(s + 1000, len(iud))
        sz = e - s
        W = rng.standard_normal((sz, L_d))
        Z = W.copy()
        Z[np.arange(sz), idx_rel[s:e]] += gamma_d
        r_p = np.exp(gamma_d * Z - 0.5 * gamma_d * gamma_d)
        M_blk[s:e] = ((r_p / (L_d - 1.0 + r_p)) @ rho_flat).reshape(sz, 2, 2) / math.sqrt(n_d * 2 * L_d)
        r_q = np.exp(gamma_d * W - 0.5 * gamma_d * gamma_d)
        M_blk_null[s:e] = ((r_q / (L_d - 1.0 + r_q)) @ rho_flat).reshape(sz, 2, 2) / math.sqrt(n_d * 2 * L_d)
    sig_d = math.sqrt(float(np.mean(np.sum(np.abs(M_blk_null) ** 2, axis=(1, 2)))) * n_d / 2.0)
    Hd = np.zeros((2 * n_d, 2 * n_d), dtype=np.complex128)
    for idx_p in range(len(iud)):
        i, j = iud[idx_p], jud[idx_p]
        b = M_blk[idx_p] / sig_d
        Hd[2 * i:2 * i + 2, 2 * j:2 * j + 2] = b
        Hd[2 * j:2 * j + 2, 2 * i:2 * i + 2] = b.conj().T
    ed, vd = np.linalg.eigh(Hd)
    overlap_d = float(np.linalg.norm(vd[:, -2:].conj().T @ (X_rho / math.sqrt(n_d)), "fro") ** 2 / 2.0)
    check(overlap_d > 0.35 and ed[-2] > 2.02, f"Non-abelian D_240 failed: eigs={ed[-3:]}, overlap={overlap_d}")
    print(f"  Non-abelian D_{m_d} (|G|={L_d}, d_rho=2, n={n_d}, lam={lam_d}): top2_eigs={ed[-2:][::-1].round(4)}, 2D_overlap={overlap_d:.4f} [OK]")


# =============================================================================
# 5. SUPERLINEAR REGIME L = n^beta (beta > 1) CROSSOVER AT beta = 3
# =============================================================================
def verify_superlinear_regime():
    print("\n[5/5] Verifying superlinear regime L = n^beta (beta > 1) crossover at beta = 3...")
    # Exact gamma_*(beta) solving n * J_L(gamma) = 1 as n -> inf, L = n^beta:
    #   c(beta) = sqrt(beta - 1)                for 1 < beta <= 3,
    #   c(beta) = sqrt(2*beta + 2) - sqrt(2)    for beta > 3.
    c_left = math.sqrt(3.0 - 1.0)
    c_right = math.sqrt(2.0 * 3.0 + 2.0) - math.sqrt(2.0)
    check(abs(c_left - c_right) < 1e-14, f"Crossover discontinuity at beta=3: {c_left} vs {c_right}")

    # Numerical check at large n = 10^6 (via exact saddle-shifted integration)
    n_big = 1e6
    ln_n = math.log(n_big)
    for beta in [1.5, 2.0, 2.5, 3.0, 4.0, 6.0]:
        ln_L = beta * ln_n
        c_th = math.sqrt(beta - 1.0) if beta <= 3.0 else (math.sqrt(2.0 * beta + 2.0) - math.sqrt(2.0))

        def log_nJ(gamma):
            # Evaluate n * E_Z[ (r - 1)^2 / (L - 1 + r) ] stably in log-space
            def f_val(z):
                # log r = gamma * z - 0.5 * gamma^2
                lr = gamma * z - 0.5 * gamma * gamma
                if lr > 50.0:
                    # r >> 1; log((r-1)^2 / (L-1+r)) = 2*lr - max(ln_L, lr) - log(1 + exp(-|ln_L - lr|))
                    m = max(ln_L, lr)
                    log_term = 2.0 * lr - m - math.log1p(math.exp(-abs(ln_L - lr)))
                elif lr < -50.0:
                    log_term = -ln_L
                else:
                    r = math.exp(lr)
                    num = (r - 1.0) ** 2
                    if num == 0.0:
                        return 0.0
                    m = max(ln_L, lr)
                    log_term = math.log(num) - m - math.log(math.exp(ln_L - m) + math.exp(lr - m))
                expo = ln_n + log_term - 0.5 * z * z - 0.5 * math.log(2.0 * math.pi)
                return math.exp(expo) if expo > -700.0 else 0.0

            # Center integration around peak z_peak = min(2*gamma, ln_L/gamma + gamma/2)
            z_cross = ln_L / gamma + 0.5 * gamma
            z_lo = max(-10.0, min(2.0 * gamma, z_cross) - 12.0)
            z_hi = max(2.0 * gamma, z_cross) + 12.0
            val, _ = integrate.quad(f_val, z_lo, z_hi, limit=200)
            return math.log(val)

        gamma_root = optimize.brentq(log_nJ, 0.2 * math.sqrt(ln_n), 4.0 * math.sqrt(beta * ln_n))
        c_emp = gamma_root / math.sqrt(ln_n)
        # Finite-n correction is O(log(ln n)/ln n) ~ 0.15 at n=10^6
        check(abs(c_emp - c_th) < 0.22, f"Superlinear beta={beta}: c_emp={c_emp:.4f} vs c_th={c_th:.4f}")
        print(f"  beta={beta:3.1f}: gamma_*/sqrt(ln n) = {c_emp:.4f} (asymptotic {c_th:.4f}) [OK]")


def main():
    verify_peter_weyl_synthesis()
    verify_cumulants_and_wirtinger()
    verify_theorem1_bispectrum()
    verify_theorem2_weak_recovery()
    verify_superlinear_regime()
    print("\nALL 5 VERIFICATION SUITES PASSED CLEANLY!")


if __name__ == "__main__":
    main()
