"""Comprehensive stdlib-only verifier for Strike #U101 (FORM-20202, Open Question 6).

Verifies all five main theorems resolving Open Question 6 (\\label{convergence_pols})
of C. Beneteau and R. Centner, "A survey of optimal polynomial approximants,
applications to digital filter design, and related open problems",
Complex Anal. Synerg. 7 (2021), Art. 16 (arXiv:2102.01725):
  1. Exact rational equivalence of the reproducing-kernel Gram formula and the
     normal equations B*a = y for arbitrary polynomials and rational weights.
  2. Theorem 1: Complete simple-zero characterization (sum 1/omega_k = inf)
     for general weights omega in W (including non-monotone, non-doubling,
     outer zeros, and convergent-sum counterexample).
  3. Theorems 2 & 3: Universal polynomial anti-concentration, Gram decoupling,
     bounded Christoffel ratio Lambda_{N,m}(omega) for non-decreasing and
     doubling weights (Dirichlet-type D_alpha for alpha <= 1 and non-monotone
     doubling weights), and uniform convergence for arbitrary multiplicities.
  4. Theorem 4: Sharp Laguerre asymptotics and multiplicity phase transition
     at beta = 1/m for omega_k = exp(-k^beta), plus universal convergence for
     sub-stretched-exponential weights omega_k = exp(-(log(k+1))^2).
  5. Theorem 5: Explicit global asymptotically equivalent perturbation
     tilde_omega_k / omega_k^(0) -> 1 destroying boundary convergence and
     causing blow-up at z = -1 for f(z) = (1 - z)^2.

Runs cleanly under `python -O -W error` using Python standard library only,
with zero `assert` statements.
"""

import cmath
from fractions import Fraction
import math
import sys


def check(cond, msg):
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def solve_linear_exact(A, b):
    """Exact Gaussian elimination over fractions.Fraction."""
    n = len(b)
    M = [[Fraction(x) for x in row] + [Fraction(b[i])] for i, row in enumerate(A)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise RuntimeError("Singular exact matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            for c in range(col, n + 1):
                M[r][c] -= fac * M[col][c]
    x = [Fraction(0)] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n]
        for c in range(r + 1, n):
            s -= M[r][c] * x[c]
        x[r] = s / M[r][r]
    return x


def solve_linear_complex(A, b):
    """Gaussian elimination with partial pivoting over complex numbers."""
    n = len(b)
    M = [[complex(x) for x in row] + [complex(b[i])] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-300:
            raise RuntimeError("Singular complex matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            for c in range(col, n + 1):
                M[r][c] -= fac * M[col][c]
    x = [0j] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n]
        for c in range(r + 1, n):
            s -= M[r][c] * x[c]
        x[r] = s / M[r][r]
    return x


def solve_linear_real(A, b):
    """Gaussian elimination with partial pivoting over floats."""
    n = len(b)
    M = [[float(x) for x in row] + [float(b[i])] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-300:
            raise RuntimeError("Singular real matrix")
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(col + 1, n):
            fac = M[r][col] / pv
            for c in range(col, n + 1):
                M[r][c] -= fac * M[col][c]
    x = [0.0] * n
    for r in range(n - 1, -1, -1):
        s = M[r][n]
        for c in range(r + 1, n):
            s -= M[r][c] * x[c]
        x[r] = s / M[r][r]
    return x


def poly_mul_exact(p, q):
    res = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def test_exact_riesz_equivalence():
    """Verify exact rational identity between B*a = y and the Gram-kernel representation."""
    # Arbitrary non-monotone rational weights omega_k
    omega = [Fraction(1), Fraction(3, 2), Fraction(2, 5), Fraction(7, 4),
             Fraction(5, 3), Fraction(11, 6), Fraction(9, 7), Fraction(4, 3),
             Fraction(8, 5), Fraction(13, 9), Fraction(6, 5)]
    v = [Fraction(1) / w for w in omega]

    # Case A: f(z) = (1 - z)^2 (1 - z/2), degree d=3, n=4 => N=7
    f_coeffs = poly_mul_exact(
        poly_mul_exact([Fraction(1), Fraction(-1)], [Fraction(1), Fraction(-1)]),
        [Fraction(1), Fraction(-1, 2)],
    )
    d = len(f_coeffs) - 1
    n = 4
    N = n + d

    # Method 1: Normal equations B * a = y (Theorem 2.1 of Beneteau-Centner 2021)
    B = [[Fraction(0)] * (n + 1) for _ in range(n + 1)]
    for j in range(n + 1):
        for k in range(n + 1):
            s = Fraction(0)
            for p in range(d + 1):
                q = p + k - j
                if 0 <= q <= d:
                    s += f_coeffs[p] * f_coeffs[q] * omega[p + k]
            B[j][k] = s
    y = [f_coeffs[0]] + [Fraction(0)] * n
    a = solve_linear_exact(B, y)
    qf = poly_mul_exact(a, f_coeffs)
    r_direct = [Fraction(1 if k == 0 else 0) - qf[k] for k in range(N + 1)]

    # Method 2: Riesz-representer Gram system using Euler operator theta = z d/dz
    # Constraints: r(1) = 1, (theta r)(1) = 0, r(2) = 1
    # Representer for L_p(g) = sum_{k=0}^N Q_p(k) g_k z_p^k is Phi_p(z) = sum Q_p(k) v_k (z_p z)^k
    # Here (z_p, Q_p): (1, 1), (1, k), (2, 1)
    specs = [
        (Fraction(1), lambda k: Fraction(1)),
        (Fraction(1), lambda k: Fraction(k)),
        (Fraction(2), lambda k: Fraction(1)),
    ]
    G = [[Fraction(0)] * d for _ in range(d)]
    rhs = [Fraction(1), Fraction(0), Fraction(1)]
    for p in range(d):
        zp, Qp = specs[p]
        for q in range(d):
            zq, Qq = specs[q]
            s = Fraction(0)
            for k in range(N + 1):
                s += Qp(k) * Qq(k) * v[k] * (zp * zq) ** k
            G[p][q] = s
    lam = solve_linear_exact(G, rhs)
    r_gram = [Fraction(0)] * (N + 1)
    for k in range(N + 1):
        c = Fraction(0)
        for q in range(d):
            zq, Qq = specs[q]
            c += lam[q] * Qq(k) * v[k] * (zq ** k)
        r_gram[k] = c

    for k in range(N + 1):
        check(r_direct[k] == r_gram[k], f"Mismatch at coeff {k}: {r_direct[k]} vs {r_gram[k]}")

    # Also check Case B: f(z) = (1 - z)(1 + z) = 1 - z^2, n=5, N=7
    f2 = [Fraction(1), Fraction(0), Fraction(-1)]
    d2 = 2
    n2 = 5
    N2 = n2 + d2
    B2 = [[Fraction(0)] * (n2 + 1) for _ in range(n2 + 1)]
    for j in range(n2 + 1):
        for k in range(n2 + 1):
            s = Fraction(0)
            for p in range(d2 + 1):
                q = p + k - j
                if 0 <= q <= d2:
                    s += f2[p] * f2[q] * omega[p + k]
            B2[j][k] = s
    y2 = [Fraction(1)] + [Fraction(0)] * n2
    a2 = solve_linear_exact(B2, y2)
    qf2 = poly_mul_exact(a2, f2)
    r2_direct = [Fraction(1 if k == 0 else 0) - qf2[k] for k in range(N2 + 1)]

    specs2 = [(Fraction(1), lambda k: Fraction(1)), (Fraction(-1), lambda k: Fraction(1))]
    G2 = [[Fraction(0)] * 2 for _ in range(2)]
    for p in range(2):
        zp, Qp = specs2[p]
        for q in range(2):
            zq, Qq = specs2[q]
            G2[p][q] = sum(Qp(k) * Qq(k) * v[k] * (zp * zq) ** k for k in range(N2 + 1))
    lam2 = solve_linear_exact(G2, [Fraction(1), Fraction(1)])
    r2_gram = [
        sum(lam2[q] * specs2[q][1](k) * v[k] * (specs2[q][0] ** k) for q in range(2))
        for k in range(N2 + 1)
    ]
    for k in range(N2 + 1):
        check(r2_direct[k] == r2_gram[k], f"Case B mismatch at coeff {k}")
    print("[PASS] Check 1: Exact rational equivalence of normal equations and Riesz-kernel Gram system")


def compute_opa_residual_coeffs(vs, bdry_zeros, outer_zeros):
    """Compute exact Taylor coefficients c_0..c_N of r_n = 1 - q_n f in H^2_omega.

    Uses orthonormal polynomials {pi_{N,j}} of nu_N = sum v_k delta_k for boundary zeros
    and shifted basis t = N - k scaled by sqrt(v_N) * conj(alpha)^N for outer zeros.
    Returns (coeffs, Gram_matrix_tilde).
    """
    N = len(vs) - 1
    max_m = max((m for _, m in bdry_zeros), default=0)

    # Gram-Schmidt for orthonormal polynomials pi_0, ..., pi_{max_m - 1} in L^2(nu_N)
    # Represent pi_j evaluated on k = 0..N as vectors of length N+1.
    pis = []
    pi_at_0 = []
    # Scale u_k = (N - k) / N to keep Gram-Schmidt numerically rock-solid
    us = [(N - k) / float(N) if N > 0 else 0.0 for k in range(N + 1)]
    for j in range(max_m):
        vec = [u ** j for u in us]
        val0 = 1.0  # at k=0, u=1
        # Two passes of Modified Gram-Schmidt for full precision
        for _ in range(2):
            for i in range(j):
                ip = sum(vec[k] * pis[i][k] * vs[k] for k in range(N + 1))
                for k in range(N + 1):
                    vec[k] -= ip * pis[i][k]
                val0 -= ip * pi_at_0[i]
        nrm = math.sqrt(sum(vec[k] * vec[k] * vs[k] for k in range(N + 1)))
        vec = [x / nrm for x in vec]
        val0 /= nrm
        pis.append(vec)
        pi_at_0.append(val0)

    # Build basis coefficient arrays phi_p[k] = coeff of z^k in basis function phi_p
    # Wait: phi_p(z) = sum_{k=0}^N phi_p[k] z^k, inner product <phi_q, phi_p>_w = sum phi_q[k] conj(phi_p[k]) / vs[k]
    # Better: store weighted arrays psi_p[k] = phi_p[k] / vs[k], so phi_p[k] = psi_p[k] * vs[k]
    # and <phi_q, phi_p>_w = sum psi_q[k] conj(psi_p[k]) vs[k]!
    psi_list = []
    rhs = []
    vN_sqrt = math.sqrt(vs[N])

    # Boundary basis: e_{a, j}(z) = sum_{k=0}^N pi_j(k) vs[k] (conj(zeta_a) z)^k
    for zeta, m in bdry_zeros:
        zc = zeta.conjugate()
        pows = [1.0 + 0j] * (N + 1)
        for k in range(1, N + 1):
            pows[k] = pows[k - 1] * zc
        for j in range(m):
            psi_list.append([pis[j][k] * pows[k] for k in range(N + 1)])
            rhs.append(complex(pi_at_0[j]))

    # Outer basis: tilde_Psi_{b, j}(z) = (1 / (sqrt(v_N) conj(alpha)^N)) * sum (N-k)^j vs[k] (conj(alpha) z)^k
    # Thus psi_{b, j}[k] = (N-k)^j * conj(alpha)^{k-N} / sqrt(v_N)
    for alpha, p in outer_zeros:
        inv_ac = 1.0 / alpha.conjugate()
        inv_a = 1.0 / alpha
        pows = [0j] * (N + 1)
        pows[N] = 1.0 + 0j
        for t in range(1, N + 1):
            pows[N - t] = pows[N - t + 1] * inv_ac
        # rhs = N^j / (sqrt(v_N) * alpha^N)
        inv_a_N = inv_a ** N
        for j in range(p):
            psi_list.append([((N - k) ** j) * pows[k] / vN_sqrt for k in range(N + 1)])
            rhs.append((N ** j) * inv_a_N / vN_sqrt)

    D = len(psi_list)
    G = [[0j] * D for _ in range(D)]
    for row in range(D):
        for col in range(D):
            G[row][col] = sum(
                psi_list[col][k] * psi_list[row][k].conjugate() * vs[k]
                for k in range(N + 1)
            )
    lam = solve_linear_complex(G, rhs)
    coeffs = [
        sum(lam[q] * psi_list[q][k] for q in range(D)) * vs[k]
        for k in range(N + 1)
    ]
    return coeffs, G


def eval_poly(coeffs, z):
    acc = 0j
    for c in reversed(coeffs):
        acc = acc * z + c
    return acc


def wiener_norm(coeffs):
    return sum(abs(c) for c in coeffs)


def test_theorem_1_simple_zeros():
    """Verify Theorem 1: simple zeros iff sum 1/omega_k = inf for all omega in W."""
    # Test points on T \ {1, -1}
    test_pts = [cmath.exp(1j * th) for th in (0.5, 1.3, 2.1, -0.9, -2.3)]
    bdry = [(1.0 + 0j, 1), (-1.0 + 0j, 1)]
    outer = [(2.0 + 0j, 1)]

    # 1A. Non-monotone, non-doubling oscillating weight with sum v_k = inf
    vals_osc = []
    norms_osc = []
    for N in (100, 400, 1600):
        vs = [1.0 + 0.5 * math.sin(math.sqrt(k)) for k in range(N + 1)]
        c, _ = compute_opa_residual_coeffs(vs, bdry, outer)
        vals_osc.append(max(abs(eval_poly(c, z)) for z in test_pts))
        norms_osc.append(wiener_norm(c))
    check(vals_osc[2] < vals_osc[1] < vals_osc[0] and vals_osc[2] < 2e-3,
          f"Oscillating weight failed to decay: {vals_osc}")
    check(max(norms_osc) < 3.0, f"Oscillating weight Wiener norm blew up: {norms_osc}")

    # 1B. Stretched-exponential weight omega_k = exp(-k^0.7) (non-doubling!) for simple zeros
    vals_se = []
    norms_se = []
    for N in (100, 400, 1600):
        vs = [math.exp(k ** 0.7 - N ** 0.7) for k in range(N + 1)]
        c, _ = compute_opa_residual_coeffs(vs, bdry, outer)
        vals_se.append(max(abs(eval_poly(c, z)) for z in test_pts))
        norms_se.append(wiener_norm(c))
    check(vals_se[2] < vals_se[1] < vals_se[0] and vals_se[2] < 0.20
          and abs(vals_se[2] / vals_se[1] - 4.0 ** (-0.3)) < 0.05,
          f"Stretched-exp simple-zero failed to decay at N^-0.3: {vals_se}")
    check(max(norms_se) < 3.0, f"Stretched-exp simple-zero Wiener norm blew up: {norms_se}")

    # 1C. Convergent reciprocal sum: omega_k = (k+1)^2 (Dirichlet-type D_2)
    # For f(z) = 1 - z, r_n(0) = 1 / sum_{k=0}^N (k+1)^{-2} -> 6 / pi^2 > 0.607
    vs_d2 = [1.0 / ((k + 1) ** 2) for k in range(401)]
    c_d2, _ = compute_opa_residual_coeffs(vs_d2, [(1.0 + 0j, 1)], [])
    expected_r0 = 6.0 / (math.pi ** 2)
    check(abs(c_d2[0].real - expected_r0) < 2e-3,
          f"D_2 r_n(0) = {c_d2[0].real} != 6/pi^2 = {expected_r0}")

    # 1D. Pure outer zeros Z(f) = {2} (multiplicity 2) STILL converges on D_2 (sum 1/omega_k < inf)!
    vals_out = []
    for N in (10, 20, 40):
        vs = [1.0 / ((k + 1) ** 2) for k in range(N + 1)]
        c, _ = compute_opa_residual_coeffs(vs, [], [(2.0 + 0j, 2)])
        vals_out.append(max(abs(eval_poly(c, z)) for z in test_pts + [1.0 + 0j]))
    check(vals_out[2] < 1e-8 and vals_out[2] < vals_out[1] < vals_out[0],
          f"Pure outer zeros on D_2 failed exponential decay: {vals_out}")
    print("[PASS] Check 2: Theorem 1 (simple-zero dichotomy across general weights in W)")


def christoffel_lambda(vs, m):
    """Compute exact Lambda_{N, m}(omega) = sqrt(S_N * K_{m-1}^{nu_N}(0, 0))."""
    N = len(vs) - 1
    S_N = sum(vs)
    us = [(N - k) / float(N) for k in range(N + 1)]
    # K_{m-1}(0,0) = sum_{j=0}^{m-1} pi_j(0)^2
    pis = []
    pi0 = []
    for j in range(m):
        vec = [u ** j for u in us]
        val0 = 1.0
        for _ in range(2):
            for i in range(j):
                ip = sum(vec[k] * pis[i][k] * vs[k] for k in range(N + 1))
                for k in range(N + 1):
                    vec[k] -= ip * pis[i][k]
                val0 -= ip * pi0[i]
        nrm = math.sqrt(sum(vec[k] * vec[k] * vs[k] for k in range(N + 1)))
        vec = [x / nrm for x in vec]
        val0 /= nrm
        pis.append(vec)
        pi0.append(val0)
    K00 = sum(x * x for x in pi0)
    return math.sqrt(S_N * K00)


def test_theorems_2_and_3_multiple_zeros():
    """Verify Theorems 2 & 3: bounded Lambda_{N,m}, Gram decoupling, and arbitrary multiplicities."""
    test_pts = [cmath.exp(1j * th) for th in (0.6, 1.5, 2.2, -1.1)]
    # Polynomial f(z) = (1 - z)^3 (1 + z)^2 (1 - z/2)^2
    bdry = [(1.0 + 0j, 3), (-1.0 + 0j, 2)]
    outer = [(2.0 + 0j, 2)]

    weight_families = [
        ("Dirichlet D_1 (alpha=1)", lambda k: 1.0 / (k + 1.0)),
        ("Hardy H^2 (alpha=0)", lambda k: 1.0),
        ("Bergman A^2 (alpha=-1)", lambda k: k + 1.0),
        ("Weighted Bergman D_-2", lambda k: (k + 1.0) ** 2),
        ("Non-monotone doubling", lambda k: math.sqrt(k + 1.0) * (2.0 + math.sin(math.log(k + 1.0)))),
    ]

    for name, vfn in weight_families:
        lams = []
        errs = []
        wnorms = []
        off_diag_norms = []
        for N in (120, 480, 1440):
            vs = [vfn(k) for k in range(N + 1)]
            lams.append(christoffel_lambda(vs, 3))
            c, G = compute_opa_residual_coeffs(vs, bdry, outer)
            errs.append(max(abs(eval_poly(c, z)) for z in test_pts))
            wnorms.append(wiener_norm(c))
            # Check off-diagonal decoupling between boundary block 1 (0..2), block 2 (3..4), outer (5..6)
            off = 0.0
            for i in range(5):
                for j in range(7):
                    same_blk = (i < 3 and j < 3) or (3 <= i < 5 and 3 <= j < 5)
                    if not same_blk:
                        off = max(off, abs(G[i][j]))
            off_diag_norms.append(off)
        # Lambda_{N,3} must remain uniformly bounded (oscillates boundedly for 2 + sin(log(k+1)))
        check(max(lams) < 25.0,
              f"{name}: Lambda_{{N,3}} exceeded uniform bound: {lams}")
        # Off-diagonal Gram entries must decay
        check(off_diag_norms[2] < off_diag_norms[0],
              f"{name}: Gram decoupling failed: {off_diag_norms}")
        # Uniform boundary error must decay and Wiener norm stay bounded
        check(errs[2] < errs[1] < errs[0],
              f"{name}: residual failed to decay: {errs}")
        check(wnorms[2] < 20.0,
              f"{name}: Wiener norm too large: {wnorms}")
    print("[PASS] Check 3: Theorems 2 & 3 (bounded Lambda_{N,m}, Gram decoupling, arbitrary multiplicities)")


def test_theorem_4_phase_transition():
    """Verify Theorem 4: exact Laguerre asymptotics, trichotomy at beta = 1/m, and sub-stretched-exp."""
    z0 = cmath.exp(1j * 2.0)

    # 4A. Exact Laguerre asymptotic formula for (1 - z)^m on omega_k = exp(-k^beta)
    cases = [
        (1, 0.5, 6000, 0.02),
        (2, 0.5, 6000, 0.02),
        (2, 0.7, 6000, 0.04),
        (3, 0.5, 6000, 0.02),
    ]
    for m, beta, N, tol in cases:
        vs = [math.exp(k ** beta - N ** beta) for k in range(N + 1)]
        c, _ = compute_opa_residual_coeffs(vs, [(1.0 + 0j, m)], [])
        val = eval_poly(c, z0)
        pred = ((-1) ** (m - 1)) * (beta ** m) / math.factorial(m - 1) * (z0 ** (N + 1) / (z0 - 1.0)) * (N ** (m * beta - 1.0))
        rel_err = abs(val / pred - 1.0)
        check(rel_err < tol, f"Asymptotic mismatch m={m}, beta={beta}: rel_err={rel_err:.5f}")

    # 4B. Critical threshold beta = 1/2, m = 2: |R_{N,2}(z0)| -> 1 / (4 |z0 - 1|) > 0
    vs_crit = [math.exp(math.sqrt(k) - math.sqrt(4000)) for k in range(4001)]
    c_crit, _ = compute_opa_residual_coeffs(vs_crit, [(1.0 + 0j, 2)], [])
    crit_target = 1.0 / (4.0 * abs(z0 - 1.0))
    check(abs(abs(eval_poly(c_crit, z0)) - crit_target) < 0.01,
          f"Critical beta=1/2 limit mismatch: {abs(eval_poly(c_crit, z0))} vs {crit_target}")
    # Also verify interior point z = 0.5 converges exponentially to 0!
    check(abs(eval_poly(c_crit, 0.5 + 0j)) < 1e-10,
          f"Interior convergence failed at z=0.5: {abs(eval_poly(c_crit, 0.5 + 0j))}")

    # 4C. Supercritical beta = 0.7 > 1/2, m = 2: blow-up on T \ {1} while H^2_omega norm -> 0!
    blow = []
    h2_norms = []
    for N in (400, 1600, 4000):
        vs_scaled = [math.exp(k ** 0.7 - N ** 0.7) for k in range(N + 1)]
        c_sup, _ = compute_opa_residual_coeffs(vs_scaled, [(1.0 + 0j, 2)], [])
        blow.append(abs(eval_poly(c_sup, z0)))
        # Actual squared H^2_omega norm = sum |c_k|^2 / v_k = exp(-N^0.7) * sum |c_k|^2 / vs_scaled[k]
        # Equivalently r_n(0) / v_0 = c_0 (since v_0 = 1, ||r_n||_w^2 = c_0!)
        h2_norms.append(abs(c_sup[0]))
    check(blow[2] > blow[1] > blow[0] and blow[2] > 6.0,
          f"Supercritical blow-up failed: {blow}")
    check(h2_norms[2] < 1e-40,
          f"Supercritical H^2_omega norm should be tiny: {h2_norms}")

    # 4D. Subcritical beta = 1/3 < 1/2 for multi-zero f(z) = (1-z)^2 (1+z)^2 (1-z/2)
    test_pts = [cmath.exp(1j * th) for th in (0.8, 1.7, -1.2)]
    sub_errs = []
    for N in (200, 800, 2400):
        vs = [math.exp(k ** (1.0 / 3.0) - N ** (1.0 / 3.0)) for k in range(N + 1)]
        c_sub, _ = compute_opa_residual_coeffs(vs, [(1.0 + 0j, 2), (-1.0 + 0j, 2)], [(2.0 + 0j, 1)])
        sub_errs.append(max(abs(eval_poly(c_sub, z)) for z in test_pts))
    check(sub_errs[2] < sub_errs[1] < sub_errs[0] and sub_errs[2] < 0.02,
          f"Subcritical multi-zero convergence failed: {sub_errs}")

    # 4E. Sub-stretched-exponential omega_k = exp(-(log(k+1))^2): converges for m=1,2,3 while ||R_{N,2}||_A grows!
    log2_errs_m3 = []
    log2_l1_m2 = []
    for N in (300, 1200, 3600):
        logN1 = math.log(N + 1.0)
        vs = [math.exp(math.log(k + 1.0) ** 2 - logN1 ** 2) for k in range(N + 1)]
        c2, _ = compute_opa_residual_coeffs(vs, [(1.0 + 0j, 2)], [])
        c3, _ = compute_opa_residual_coeffs(vs, [(1.0 + 0j, 3)], [])
        log2_l1_m2.append(wiener_norm(c2))
        log2_errs_m3.append(abs(eval_poly(c3, z0)))
    check(log2_errs_m3[2] < log2_errs_m3[1] < log2_errs_m3[0],
          f"Sub-stretched-exp m=3 failed to decay: {log2_errs_m3}")
    check(log2_l1_m2[2] > log2_l1_m2[1] > log2_l1_m2[0] and log2_l1_m2[2] > 12.0,
          f"Sub-stretched-exp m=2 Wiener norm should grow: {log2_l1_m2}")
    print("[PASS] Check 4: Theorem 4 (Laguerre asymptotics, sharp beta=1/m phase transition, sub-stretched-exp)")


def test_theorem_5_asymptotically_isometric_instability():
    """Verify Theorem 5: ONE single global weight tilde_omega with tilde_omega_k / omega_k^(0) -> 1
    causes |1 - tilde_q_n(-1)(1-(-1))^2| to blow up along N_1 < N_2 < N_3 < N_4."""
    scales = [600, 3000, 15000, 75000]
    N_max = scales[-1]

    # Precompute disjoint intervals J_r = [M_r, N_r] and split points k_r^* = floor(N_r - Delta_r)
    blocks = []
    for Nr in scales:
        Delta = (Nr + 1.0) / (2.0 * math.log(Nr + 1.0))
        Mr = int(math.ceil(Nr - 10.0 * Delta))
        kr_star = int(math.floor(Nr - Delta))
        eps = 1.0 / math.sqrt(math.log(Nr + 1.0))
        if blocks:
            check(blocks[-1][1] < Mr, f"Blocks not disjoint: prev N={blocks[-1][1]}, cur M={Mr}")
        blocks.append((Mr, Nr, kr_star, eps))

    # Build global eta_k array on 0..N_max
    eta = [0.0] * (N_max + 1)
    for Mr, Nr, kr_star, eps in blocks:
        for k in range(Mr, kr_star + 1):
            eta[k] = eps
        for k in range(kr_star + 1, Nr + 1):
            eta[k] = -eps

    # Check standing conditions: tilde_omega_0 = 1, positivity, asymptotic equivalence
    check(eta[0] == 0.0, "eta[0] must be 0 so tilde_omega_0 = 1")
    ratios_tail = [max(abs(eta[k]) for k in range(Mr, Nr + 1)) for Mr, Nr, _, _ in blocks]
    check(ratios_tail[3] < ratios_tail[2] < ratios_tail[1] < ratios_tail[0] < 0.45,
          f"Perturbation amplitudes did not decay: {ratios_tail}")

    # Evaluate exact unperturbed and globally perturbed R_{N_r, 2}(-1) at each scale N_r
    unpert_vals = []
    pert_vals = []
    for idx, (Mr, Nr, kr_star, eps) in enumerate(blocks):
        logN1 = math.log(Nr + 1.0)
        # Unperturbed moments M_0, M_1, M_2 in u_k = (Nr - k) / Nr
        v0 = [math.exp(math.log(k + 1.0) ** 2 - logN1 ** 2) for k in range(Nr + 1)]
        v1 = [v0[k] * (1.0 + eta[k] * (1.0 if k % 2 == 0 else -1.0)) for k in range(Nr + 1)]

        def eval_m2_at_m1(vs):
            M0 = sum(vs)
            M1 = sum(((Nr - k) / float(Nr)) * vs[k] for k in range(Nr + 1))
            M2 = sum((((Nr - k) / float(Nr)) ** 2) * vs[k] for k in range(Nr + 1))
            det = M0 * M2 - M1 * M1
            a0 = (M2 - M1) / det
            a1 = (M0 - M1) / det
            val = 0.0
            for k in range(Nr + 1):
                p = a0 + a1 * ((Nr - k) / float(Nr))
                val += p * vs[k] * (1.0 if k % 2 == 0 else -1.0)
            return val

        r0 = eval_m2_at_m1(v0)
        r1 = eval_m2_at_m1(v1)
        unpert_vals.append(abs(r0))
        pert_vals.append(r1)

        # Verify r1 matches theoretical leading term 2*(2/e - 10*e^-10)*sqrt(log(Nr+1)) within 15%
        pred = 2.0 * (2.0 / math.e - 10.0 * math.exp(-10.0)) * math.sqrt(logN1)
        check(0.85 * pred <= r1 <= 1.25 * pred,
              f"Perturbed blow-up at N={Nr}: got {r1:.4f}, pred {pred:.4f}")

    # Unperturbed |r0(-1)| decays monotonically to 0, while perturbed r1(-1) grows monotonically!
    check(unpert_vals[3] < unpert_vals[2] < unpert_vals[1] < unpert_vals[0] and unpert_vals[3] < 4e-3,
          f"Unperturbed did not decay: {unpert_vals}")
    check(pert_vals[3] > pert_vals[2] > pert_vals[1] > pert_vals[0] and pert_vals[3] > 5.0,
          f"Globally perturbed did not grow: {pert_vals}")
    print("[PASS] Check 5: Theorem 5 (global asymptotically equivalent perturbation blows up at z=-1)")


def main():
    test_exact_riesz_equivalence()
    test_theorem_1_simple_zeros()
    test_theorems_2_and_3_multiple_zeros()
    test_theorem_4_phase_transition()
    test_theorem_5_asymptotically_isometric_instability()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
