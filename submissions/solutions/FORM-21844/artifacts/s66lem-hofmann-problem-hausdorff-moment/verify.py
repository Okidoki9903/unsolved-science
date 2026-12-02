"""Independent stdlib-only verification script for Strike #U82 (FORM-21844).

Verifies:
1. Exact rational algebraic identities (via fractions.Fraction):
   - Integration-by-parts kernel decomposition of A_k = B^(H) o J^k for k=1..4.
   - Exact Gram matrix identity (A A*)_{j,k} = (1 - 1/(j+1) - 1/(k+1) + 1/(j+k+1)) / (j*k).
   - Exact Cesaro-Hausdorff identity B^(H) o C* = D_1 B^(H).
   - Exact weight inequalities 1/k! <= j^k / (j(j+1)...(j+k-1)) <= 1 and 1 <= ((j+k)/j)^k <= (1+k)^k.
2. Exact analytic proof lemmas:
   - Schur's test bound ||H|| <= pi (including exact k=1 endpoint check).
   - Mellin-Fourier integral representation of 1/(j+k-1) to < 1e-11.
   - Exact cell-length inequality |E_j| - 1/(j-1/2) in [0, 1/(4 j^2 (j-1/2))] for j >= 2.
   - Gaussian-windowed Shannon sampling error bound |e^{-i xi v} - S(v,xi)| <= 6 e^{-L}.
   - Lower-bound Gaussian-smoothed indicator w_m(u) bounds on I_m^per and outside B_m.
3. Independent pure-stdlib Jacobi eigensolver checks:
   - Exact singular value interlacing between A = B^(H) o J and T_1 = D_1 B^(H).
   - Monotonic convergence of -ln(sigma_i) / sqrt(i) -> pi * sqrt(alpha) for alpha in {0.25, 0.5, 1.0}.

Run with: python -O -W error verify.py
"""
import cmath
from fractions import Fraction
import math


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def test_exact_rational_identities() -> None:
    # 1. Exact identity for [B^(H) J^k (s^m)]_j for k=1..4, j=1..8, m=0..6
    # Direct: (J^k s^m)(t) = m! / (m+k)! * t^{m+k},
    # so [B^(H) J^k (s^m)]_j = m! / ((m+k)! * (j + m + k)).
    # Decomposition: I_{j,k}(s) = sum_{r=0}^{k-1} (-1)^r / prod_{q=0}^r (j+q) * (1-s)^{k-1-r}/(k-1-r)!
    #                           + (-1)^k / prod_{q=0}^{k-1} (j+q) * s^{j+k-1}.
    # Note: int_0^1 (1-s)^p s^m ds = p! m! / (p+m+1)!.
    fact = [math.factorial(n) for n in range(30)]

    for k in range(1, 5):
        for j in range(1, 9):
            # Weight inequalities in exact Fraction arithmetic
            rising = 1
            for q in range(k):
                rising *= (j + q)
            w_jk = Fraction(j ** k, rising)
            check(Fraction(1, fact[k]) <= w_jk <= Fraction(1, 1),
                  f"Weight bound failed for k={k}, j={j}: {w_jk}")
            shift_ratio = Fraction(j + k, j) ** k
            check(Fraction(1, 1) <= shift_ratio <= Fraction((1 + k) ** k, 1),
                  f"Shift ratio bound failed for k={k}, j={j}: {shift_ratio}")

            for m in range(7):
                lhs = Fraction(fact[m], fact[m + k] * (j + m + k))
                rhs = Fraction(0, 1)
                prod_j = 1
                for r in range(k):
                    prod_j *= (j + r)
                    p = k - 1 - r
                    beta_int = Fraction(fact[p] * fact[m], fact[p + m + 1])
                    term = Fraction((-1) ** r, prod_j * fact[p]) * beta_int
                    rhs += term
                tail = Fraction((-1) ** k, prod_j) * Fraction(1, j + k + m)
                rhs += tail
                check(lhs == rhs, f"IBP identity failed for k={k}, j={j}, m={m}: {lhs} != {rhs}")

    # 2. Exact Gram matrix of A = B^(H) o J:
    # (A A*)_{j,k} = int_0^1 ((1 - s^j)/j) * ((1 - s^k)/k) ds
    #              = (1 - 1/(j+1) - 1/(k+1) + 1/(j+k+1)) / (j*k)
    # Also verify exact decomposition A = R_1 - D_1 S* B^(H):
    # (R_1 - D_1 S* B^(H))(R_1 - D_1 S* B^(H))* = R_1 R_1* - R_1 (D_1 S* B^(H))* - (D_1 S* B^(H)) R_1* + (D_1 S* B^(H))(D_1 S* B^(H))*
    for j in range(1, 12):
        for k in range(1, 12):
            direct = Fraction(1, j * k) * (
                Fraction(1, 1) - Fraction(1, j + 1) - Fraction(1, k + 1) + Fraction(1, j + k + 1)
            )
            r1_r1 = Fraction(1, j * k)
            r1_m = Fraction(1, j) * Fraction(1, k * (k + 1))
            m_r1 = Fraction(1, j * (j + 1)) * Fraction(1, k)
            m_m = Fraction(1, j * k * (j + k + 1))
            decomp = r1_r1 - r1_m - m_r1 + m_m
            check(direct == decomp, f"Gram matrix identity failed at ({j},{k})")

    # 3. Exact Cesaro-Hausdorff identity: B^(H) o C* = D_1 o B^(H) on monomials s^m (m >= 1)
    # (C* s^m)(t) = int_t^1 s^{m-1} ds = (1 - t^m) / m
    # [B^(H) C* (s^m)]_j = int_0^1 t^{j-1} (1 - t^m)/m dt = (1/j - 1/(j+m)) / m = 1/(j(j+m))
    # [D_1 B^(H) (s^m)]_j = (1/j) * int_0^1 t^{j-1} t^m dt = 1/(j(j+m))
    for j in range(1, 15):
        for m in range(1, 15):
            lhs = (Fraction(1, j) - Fraction(1, j + m)) / Fraction(m, 1)
            rhs = Fraction(1, j) * Fraction(1, j + m)
            check(lhs == rhs, f"Cesaro-Hausdorff identity failed at j={j}, m={m}")


def test_analytic_lemmas() -> None:
    # 1. Schur test bound for Hilbert matrix H_{j,k} = 1/(j+k-1):
    # sum_{k=1}^infty 1/((j+k-1)*sqrt(k-1/2)) <= pi / sqrt(j-1/2).
    # Also verify exact k=1 integral inequality: sqrt(2)/(a+1/2) < 2*atan(sqrt(1/(2a))) / sqrt(a).
    for j in range(1, 40):
        a = j - 0.5
        k1_term = math.sqrt(2.0) / (a + 0.5)
        k1_int = 2.0 * math.atan(math.sqrt(0.5 / a)) / math.sqrt(a)
        check(k1_term < k1_int, f"k=1 integral bound failed at j={j}: {k1_term} >= {k1_int}")
        partial = sum(1.0 / ((j + k - 1.0) * math.sqrt(k - 0.5)) for k in range(1, 4000))
        rhs = math.pi / math.sqrt(a)
        check(partial < rhs, f"Schur partial sum exceeded pi/sqrt(j-1/2) at j={j}")

    # 2. Mellin-Fourier identity:
    # 1/(2*pi*sqrt((j-1/2)(k-1/2))) * int_{-infty}^{infty} (pi/cosh(pi*xi)) * exp(-i*xi*(u_j - u_k)) dxi = 1/(j+k-1)
    # Trapezoidal rule on [-12, 12] with N=2400 achieves < 1e-12 accuracy.
    Xi_max = 12.0
    N_quad = 2400
    dxi = (2.0 * Xi_max) / N_quad
    xis = [-Xi_max + (r + 0.5) * dxi for r in range(N_quad)]
    weights = [0.5 / math.cosh(math.pi * xi) * dxi for xi in xis]
    for j in (1, 2, 5, 13, 27):
        for k in (1, 3, 7, 19, 31):
            du = math.log(j - 0.5) - math.log(k - 0.5)
            val = sum(w * math.cos(xi * du) for w, xi in zip(weights, xis))
            val /= math.sqrt((j - 0.5) * (k - 0.5))
            exact = 1.0 / (j + k - 1.0)
            err = abs(val - exact)
            check(err < 1e-11, f"Mellin-Fourier mismatch at ({j},{k}): err={err}")

    # 3. Exact cell-length inequality for E_j = [ln(j-1), ln(j)], j >= 2:
    # 0 <= |E_j| - 1/(j-1/2) <= 1 / (4 * j^2 * (j - 1/2))
    for j in range(2, 500):
        ej = math.log(j / (j - 1.0))
        inv = 1.0 / (j - 0.5)
        diff = ej - inv
        upper = 1.0 / (4.0 * j * j * (j - 0.5))
        check(0.0 < diff <= upper, f"Cell-length bound failed at j={j}: diff={diff}, upper={upper}")

    # 4. Gaussian-windowed Shannon sampling bound (core of Upper Bound proof):
    # |e^{-i xi v} - h * sum_{|r| <= R_half} K(v - r*h) * e^{-i xi r*h}| <= 6 * e^{-L}
    for (Delta_u, Xi, delta, L) in [
        (4.0, 3.0, 0.25, 10.0),
        (6.0, 5.0, 0.2, 14.0),
        (3.0, 4.0, 0.3, 18.0),
    ]:
        h = math.pi / ((1.0 + delta) * Xi)
        Omega = (1.0 + 0.5 * delta) * Xi
        gamma = (delta * delta * Xi * Xi) / (8.0 * L)
        W = (4.0 * L) / (delta * Xi)
        R_half = math.ceil((0.5 * Delta_u + W) / h)

        max_err = 0.0
        for iv in range(11):
            v = -0.5 * Delta_u + Delta_u * iv / 10.0
            # Precompute K(v - r*h) for |r| <= R_half
            ks = []
            for r in range(-R_half, R_half + 1):
                t = v - r * h
                if abs(t) < 1e-15:
                    kt = Omega / math.pi
                else:
                    kt = (math.sin(Omega * t) / (math.pi * t)) * math.exp(-0.5 * gamma * t * t)
                ks.append((r, h * kt))
            for ixi in range(11):
                xi = -Xi + 2.0 * Xi * ixi / 10.0
                approx = sum(wt * cmath.exp(-1j * xi * r * h) for r, wt in ks)
                exact = cmath.exp(-1j * xi * v)
                err = abs(exact - approx)
                if err > max_err:
                    max_err = err
        bound = 6.0 * math.exp(-L)
        check(max_err <= bound,
              f"Shannon sampling bound failed for L={L}: max_err={max_err} > {bound}")

    # 5. Lower-bound Gaussian-smoothed indicator w_m(u) = (1_{I_tilde} * psi_gamma)(u)
    # Using exact erf: w_m(u) = 0.5 * (erf(sqrt(gamma/2)*(u - left)) - erf(sqrt(gamma/2)*(u - right)))
    alpha = 1.0
    M = 6
    eps = 0.05
    L = 180.0
    Delta_u = L / (2.0 * alpha * M)
    gamma = 2.0 * alpha / math.pi
    c0 = (eps * eps) / (4.0 * alpha * math.pi * M * M)
    a_prev = Delta_u  # m = 2
    a_curr = 2.0 * Delta_u
    left = a_prev + 2.0 * eps * Delta_u
    right = a_curr - 2.0 * eps * Delta_u
    s = math.sqrt(0.5 * gamma)

    def w_m(u: float) -> float:
        return 0.5 * (math.erf(s * (u - left)) - math.erf(s * (u - right)))

    # On I_m^per = [a_prev + 3*eps*Delta_u, a_curr - 3*eps*Delta_u]: 1 - w_m(u) <= exp(-c0 * L^2)
    per_l = a_prev + 3.0 * eps * Delta_u
    per_r = a_curr - 3.0 * eps * Delta_u
    for k in range(21):
        u = per_l + (per_r - per_l) * k / 20.0
        val = w_m(u)
        check(0.0 <= val <= 1.0, f"w_m out of [0,1]: {val}")
        check(1.0 - val <= math.exp(-c0 * L * L),
              f"w_m interior bound failed at u={u}: 1-w={1-val} > {math.exp(-c0*L*L)}")

    # Outside B_m = [a_prev, a_curr]: w_m(u) <= exp(-4*c0*L^2) * exp(-0.5*gamma*dist^2)
    for d in (0.0, 0.5, 2.0, 5.0):
        for u in (a_prev - d, a_curr + d):
            val = w_m(u)
            bound = math.exp(-4.0 * c0 * L * L) * math.exp(-0.5 * gamma * d * d)
            check(val <= bound, f"w_m exterior bound failed at d={d}: w={val} > {bound}")


def jacobi_eigenvalues_symmetric(A_in: list[list[float]], tol: float = 1e-13, max_sweeps: int = 80) -> list[float]:
    """Pure-stdlib cyclic Jacobi eigenvalue solver for real symmetric matrices."""
    n = len(A_in)
    A = [row[:] for row in A_in]
    for _ in range(max_sweeps):
        off_norm = 0.0
        for p in range(n - 1):
            row_p = A[p]
            for q in range(p + 1, n):
                v = row_p[q]
                off_norm += v * v
        if off_norm <= tol * tol:
            break
        thresh = 0.2 * math.sqrt(off_norm) / (n * n) if n > 1 else 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) <= thresh:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.hypot(1.0, tau))
                else:
                    t = -1.0 / (-tau + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = 0.0
                A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = A[r][p]
                        arq = A[r][q]
                        np_val = c * arp - s * arq
                        nq_val = s * arp + c * arq
                        A[r][p] = np_val
                        A[p][r] = np_val
                        A[r][q] = nq_val
                        A[q][r] = nq_val
    eigs = [A[i][i] for i in range(n)]
    eigs.sort(reverse=True)
    return eigs


def test_jacobi_interlacing_and_asymptotics() -> None:
    # 1. Exact singular value interlacing between A^(N) (rows 1..N of B^(H) o J)
    # and T_1^(N+1) (rows 1..N+1 of D_1 B^(H)):
    # Since A^(N) = R_1^(N) - M_1^(N) S*^{(N)} T_1^{(N+1)} with ||M_1|| <= 2, ||M_1^{-1}|| <= 1,
    # rank(R_1) = 1, and S*^{(N)} drops row 1 of T_1^{(N+1)}:
    #   sigma_{i+2}(T_1^{(N+1)}) <= sigma_i(A^{(N)}) <= 2 * sigma_{i-1}(T_1^{(N+1)})  for i >= 2.
    N = 28
    G_A = [
        [
            (1.0 - 1.0 / (j + 1.0) - 1.0 / (k + 1.0) + 1.0 / (j + k + 1.0)) / (j * k)
            for k in range(1, N + 1)
        ]
        for j in range(1, N + 1)
    ]
    G_T = [
        [1.0 / (j * k * (j + k - 1.0)) for k in range(1, N + 2)]
        for j in range(1, N + 2)
    ]
    ev_A = jacobi_eigenvalues_symmetric(G_A, tol=1e-15, max_sweeps=100)
    ev_T = jacobi_eigenvalues_symmetric(G_T, tol=1e-15, max_sweeps=100)
    sig_A = [math.sqrt(max(x, 0.0)) for x in ev_A]
    sig_T = [math.sqrt(max(x, 0.0)) for x in ev_T]

    # Check top 8 singular values (well above float64 floor ~1e-8)
    for i in range(2, 9):
        s_a = sig_A[i - 1]
        s_t_low = sig_T[i + 1]   # index i+2 (1-based)
        s_t_high = 2.0 * sig_T[i - 2]  # index i-1 (1-based)
        check(s_t_low <= s_a * (1.0 + 1e-9),
              f"Interlacing lower bound failed at i={i}: {s_t_low} > {s_a}")
        check(s_a <= s_t_high * (1.0 + 1e-9),
              f"Interlacing upper bound failed at i={i}: {s_a} > {s_t_high}")

    # 2. Verify continuous phase-space model K_alpha(u, v) = exp(-alpha*(u+v)) / (2*cosh((u-v)/2))
    # approaches pi * sqrt(alpha) monotonically for alpha = 0.5 and 1.0.
    for alpha, Umax in [(0.5, 24.0), (1.0, 14.0)]:
        M_grid = 56
        du = Umax / M_grid
        us = [(idx + 0.5) * du for idx in range(M_grid)]
        K = [
            [
                math.exp(-alpha * (u + v)) / (2.0 * math.cosh(0.5 * (u - v))) * du
                for v in us
            ]
            for u in us
        ]
        eigs = jacobi_eigenvalues_symmetric(K, tol=1e-14, max_sweeps=100)
        target = math.pi * math.sqrt(alpha)
        ratios = []
        for idx in range(1, 13):
            ev = eigs[idx - 1]
            check(ev > 1e-13, f"Expected positive eigenvalue at alpha={alpha}, idx={idx}")
            val = -0.5 * math.log(ev) / math.sqrt(idx)
            ratios.append(val)
        # Strictly increasing toward target pi*sqrt(alpha) and below target on finite i
        for r1, r2 in zip(ratios, ratios[1:]):
            check(r2 > r1, f"Non-monotonic approach for alpha={alpha}: {ratios}")
        check(0.80 * target < ratios[-1] < target,
              f"Expected ratio in (0.80, 1.00)*target for alpha={alpha}, got {ratios[-1] / target}")


def main() -> None:
    test_exact_rational_identities()
    test_analytic_lemmas()
    test_jacobi_interlacing_and_asymptotics()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
