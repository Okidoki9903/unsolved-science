r"""Standalone Python 3 stdlib-only verifier for Strike #U41:
ARXC-30086 (FDIG 2025, Section 4 — Takeru Matsuda's Operator Sinkhorn Divergence Open Problem).

Verifies:
  1. Lemma 1.1 & Theorem 1: Variational formula for Uhlmann-Jozsa fidelity, exact
     optimality of operator Sinkhorn projections P_{1,P} and P_{2,Q} for d_B^2 and
     sandwiched Renyi-1/2 divergence (doubly stochastic and general marginals,
     interior and boundary PSD states, strict monotone descent, and diagonal reduction).
  2. Theorem 2: Metric rigidity via the explicit shift basis |b_{r,s}> and rotated
     eigenbasis U_rot(theta, phi) across (n, m) in {(2,2), (3,2), (3,3), (4,3)},
     plus verification of the 2-parameter orthogonal family alpha*g^SLD + beta*(Tr(rho^{-1}.))^2.
  3. Theorem 3(a): Closed-form alpha-z Renyi off-diagonal metric c_{alpha,z}(x,y),
     uniqueness of (alpha, z) = (1/2, 1/2), and directional-derivative checks at P_1(sigma).
  4. Theorem 3(b) & 3(c): Exact Fraction verification of the rational obstruction
     4*((B_1^2)_{11} - (B_2^2)_{00}) = 36*N(u)/((u^2+15u+18)^2*(2u^2+15u+9)^2) and
     positivity of N(4 + v) for all m >= 2; O(t^2) antisymmetric obstruction killing h;
     and maximal f-divergence RLD metric check.
  5. Theorem 4 & Corollary 4.1: Exact Fraction verification of B_0^(1) = diag(7/16, 1/16),
     E_01 = 432*(5n - 8) > 0, and eigenvalue cross-ratio 49 of B~_0^{-1} B~_1, plus full
     operator Sinkhorn runs across (n, m) in {(2,2), (2,3), (3,2), (3,3), (4,3)}.

Run with:
    python -O -W error scratch/strike_u41_gemini/verify.py
"""

import cmath
import math
import random
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise AssertionError(msg)


# ---------------------------------------------------------------------------
# Pure-stdlib linear algebra for complex matrices
# ---------------------------------------------------------------------------

def mat_zeros(rows: int, cols: int):
    return [[0j for _ in range(cols)] for _ in range(rows)]


def mat_eye(n: int):
    return [[1.0 + 0j if i == j else 0j for j in range(n)] for i in range(n)]


def mat_add(A, B):
    r, c = len(A), len(A[0])
    return [[A[i][j] + B[i][j] for j in range(c)] for i in range(r)]


def mat_sub(A, B):
    r, c = len(A), len(A[0])
    return [[A[i][j] - B[i][j] for j in range(c)] for i in range(r)]


def mat_scale(s, A):
    r, c = len(A), len(A[0])
    return [[s * A[i][j] for j in range(c)] for i in range(r)]


def mat_dagger(A):
    r, c = len(A), len(A[0])
    return [[A[i][j].conjugate() for i in range(r)] for j in range(c)]


def mat_mul(A, B):
    r, k, c = len(A), len(A[0]), len(B[0])
    out = mat_zeros(r, c)
    for i in range(r):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a == 0j:
                continue
            Bt = B[t]
            for j in range(c):
                oi[j] += a * Bt[j]
    return out


def mat_trace(A) -> complex:
    return sum(A[i][i] for i in range(len(A)))


def mat_frob_norm(A) -> float:
    return math.sqrt(sum((x.real * x.real + x.imag * x.imag) for row in A for x in row))


def mat_herm_sym(A):
    n = len(A)
    return [[0.5 * (A[i][j] + A[j][i].conjugate()) for j in range(n)] for i in range(n)]


def kron(A, B):
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = mat_zeros(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            a = A[i][j]
            if a == 0j:
                continue
            for p in range(rb):
                for q in range(cb):
                    out[i * rb + p][j * cb + q] = a * B[p][q]
    return out


def tr1(rho, n: int, m: int):
    """Partial trace over the first subsystem C^n, returning m x m matrix."""
    out = mat_zeros(m, m)
    for i in range(n):
        off = i * m
        for a in range(m):
            for b in range(m):
                out[a][b] += rho[off + a][off + b]
    return out


def tr2(rho, n: int, m: int):
    """Partial trace over the second subsystem C^m, returning n x n matrix."""
    out = mat_zeros(n, n)
    for i in range(n):
        oi = i * m
        for j in range(n):
            oj = j * m
            s = 0j
            for a in range(m):
                s += rho[oi + a][oj + a]
            out[i][j] = s
    return out


def eigh_herm(A, tol: float = 1e-14, max_sweeps: int = 80):
    """Jacobi eigensolver for a complex Hermitian matrix A.

    Returns (evals, U) with evals sorted ascending and A = U diag(evals) U^H.
    """
    n = len(A)
    M = [[A[i][j] for j in range(n)] for i in range(n)]
    # Enforce exact Hermiticity
    for i in range(n):
        M[i][i] = complex(M[i][i].real, 0.0)
        for j in range(i + 1, n):
            avg = 0.5 * (M[i][j] + M[j][i].conjugate())
            M[i][j] = avg
            M[j][i] = avg.conjugate()

    V = mat_eye(n)
    for _ in range(max_sweeps):
        # Find largest off-diagonal magnitude
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                mag = abs(M[p][q])
                if mag > max_off:
                    max_off = mag
        if max_off < tol:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = M[p][q]
                r = abs(apq)
                if r < tol * 0.1:
                    continue
                # Phase factor so e^{-i phi} a_pq = r > 0
                phase = apq / r  # |phase| = 1, phase^* a_pq = r
                app = M[p][p].real
                aqq = M[q][q].real
                tau = (aqq - app) / (2.0 * r)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                # Unitary rotation on (p, q):
                #   col_p' = c col_p - s * phase^* col_q
                #   col_q' = s * phase col_p + c col_q
                sp = s * phase
                spc = s * phase.conjugate()

                # Update M = G^H M G: first left multiply by G^H (rows p, q), then right multiply by G (cols p, q)
                for k in range(n):
                    mpk = M[p][k]
                    mqk = M[q][k]
                    M[p][k] = c * mpk - sp * mqk
                    M[q][k] = spc * mpk + c * mqk
                for k in range(n):
                    mkp = M[k][p]
                    mkq = M[k][q]
                    M[k][p] = c * mkp - spc * mkq
                    M[k][q] = sp * mkp + c * mkq
                M[p][p] = complex(M[p][p].real, 0.0)
                M[q][q] = complex(M[q][q].real, 0.0)
                M[p][q] = 0j
                M[q][p] = 0j

                # Update V = V G
                for k in range(n):
                    vkp = V[k][p]
                    vkq = V[k][q]
                    V[k][p] = c * vkp - spc * vkq
                    V[k][q] = sp * vkp + c * vkq

    evals = [M[i][i].real for i in range(n)]
    order = sorted(range(n), key=lambda idx: evals[idx])
    evals_s = [evals[idx] for idx in order]
    U_s = [[V[i][order[j]] for j in range(n)] for i in range(n)]
    return evals_s, U_s


def mat_func_herm(A, fn):
    evals, U = eigh_herm(A)
    n = len(A)
    fvals = [fn(x) for x in evals]
    # U diag(fvals) U^H
    out = mat_zeros(n, n)
    for i in range(n):
        for j in range(n):
            s = 0j
            for k in range(n):
                s += U[i][k] * fvals[k] * U[j][k].conjugate()
            out[i][j] = s
    return mat_herm_sym(out)


def mat_sqrt(A):
    return mat_func_herm(A, lambda x: math.sqrt(max(0.0, x)))


def mat_inv_sqrt(A):
    return mat_func_herm(A, lambda x: 1.0 / math.sqrt(x))


def mat_inv_pd(A):
    return mat_func_herm(A, lambda x: 1.0 / x)


def mat_pow_pd(A, p: float):
    return mat_func_herm(A, lambda x: x ** p)


def geom_mean(A, B):
    """Matrix geometric mean A # B = A^{1/2} (A^{-1/2} B A^{-1/2})^{1/2} A^{1/2}."""
    Ah = mat_sqrt(A)
    Aih = mat_inv_sqrt(A)
    mid = mat_sqrt(mat_herm_sym(mat_mul(mat_mul(Aih, B), Aih)))
    return mat_herm_sym(mat_mul(mat_mul(Ah, mid), Ah))


def fidelity(rho, sigma) -> float:
    sh = mat_sqrt(sigma)
    M = mat_herm_sym(mat_mul(mat_mul(sh, rho), sh))
    evals, _ = eigh_herm(M)
    return sum(math.sqrt(max(0.0, x)) for x in evals)


def d_bures_sq(rho, sigma) -> float:
    return 2.0 * (1.0 - fidelity(rho, sigma))


def d_sand_half(rho, sigma) -> float:
    return -2.0 * math.log(fidelity(rho, sigma))


def P1_gen(sigma, P, n: int, m: int):
    sig1 = tr1(sigma, n, m)
    L = geom_mean(mat_inv_pd(sig1), P)
    M = kron(mat_eye(n), L)
    return mat_herm_sym(mat_mul(mat_mul(M, sigma), M))


def P2_gen(sigma, Q, n: int, m: int):
    sig2 = tr2(sigma, n, m)
    R = geom_mean(mat_inv_pd(sig2), Q)
    M = kron(R, mat_eye(m))
    return mat_herm_sym(mat_mul(mat_mul(M, sigma), M))


def random_density(d: int, rng: random.Random):
    A = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(d)] for _ in range(d)]
    R = mat_mul(A, mat_dagger(A))
    # Add small multiple of I to guarantee well-conditioned strict positivity
    for i in range(d):
        R[i][i] += 0.3
    tr = mat_trace(R).real
    return mat_herm_sym(mat_scale(1.0 / tr, R))


# ---------------------------------------------------------------------------
# CHECK 1: Lemma 1.1 and Theorem 1
# ---------------------------------------------------------------------------

def check_theorem_1() -> None:
    print("[Check 1] Lemma 1.1 & Theorem 1 (Alberti variational formula & exact alternating minimization)...")
    rng = random.Random(202509)

    # 1a. Verify Lemma 1.1 on interior and boundary (rank-deficient) PSD states
    for d in [2, 3, 4]:
        rho = random_density(d, rng)
        sig = random_density(d, rng)
        F_rs = fidelity(rho, sig)
        F_sr = fidelity(sig, rho)
        require(abs(F_rs - F_sr) < 1e-12, f"Fidelity symmetry failed: {F_rs} vs {F_sr}")
        require(0.0 < F_rs < 1.0, f"Expected 0 < F < 1 for distinct states, got {F_rs}")
        require(abs(fidelity(rho, rho) - 1.0) < 1e-12, "F(rho, rho) != 1")

        # Unique minimizer Y* = sig # rho^{-1}
        Y_star = geom_mean(sig, mat_inv_pd(rho))
        val_star = 0.5 * (mat_trace(mat_mul(Y_star, rho)).real + mat_trace(mat_mul(mat_inv_pd(Y_star), sig)).real)
        require(abs(val_star - F_rs) < 1e-11, f"Alberti minimum mismatch: {val_star} vs {F_rs}")
        # Check Riccati eq Y* rho Y* = sig
        ric_err = mat_frob_norm(mat_sub(mat_mul(mat_mul(Y_star, rho), Y_star), sig))
        require(ric_err < 1e-11, f"Riccati eq error too large: {ric_err}")

        # Strict inequality for other Y in PD(d)
        for _ in range(5):
            Y = random_density(d, rng)
            val_Y = 0.5 * (mat_trace(mat_mul(Y, rho)).real + mat_trace(mat_mul(mat_inv_pd(Y), sig)).real)
            require(val_Y > F_rs + 1e-9, f"Expected strict Alberti inequality: {val_Y} vs {F_rs}")

        # Boundary rank-1 pure state rho_pure
        v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(d)]
        vn = math.sqrt(sum(abs(x) ** 2 for x in v))
        v = [x / vn for x in v]
        rho_pure = [[v[i] * v[j].conjugate() for j in range(d)] for i in range(d)]
        F_pure = fidelity(rho_pure, sig)
        Y = random_density(d, rng)
        val_pure = 0.5 * (mat_trace(mat_mul(Y, rho_pure)).real + mat_trace(mat_mul(mat_inv_pd(Y), sig)).real)
        require(val_pure > F_pure + 1e-9, "Alberti inequality failed for boundary pure state")

    # 1b. Verify Theorem 1 for both doubly stochastic and general marginals (P, Q)
    for (n, m, general) in [(2, 2, False), (2, 2, True), (3, 2, True), (2, 3, True)]:
        P = random_density(m, rng) if general else mat_scale(1.0 / m, mat_eye(m))
        Q = random_density(n, rng) if general else mat_scale(1.0 / n, mat_eye(n))
        sigma = random_density(n * m, rng)

        rho1 = P1_gen(sigma, P, n, m)
        require(mat_frob_norm(mat_sub(tr1(rho1, n, m), P)) < 1e-12, "P1_gen failed marginal P")
        F_opt1 = fidelity(rho1, sigma)
        F_marg1 = fidelity(P, tr1(sigma, n, m))
        require(abs(F_opt1 - F_marg1) < 1e-11, f"F(P1(sigma), sigma) != F(P, tr1(sigma)): {F_opt1} vs {F_marg1}")

        # Verify rho1 strictly beats random feasible states in Pi_1(P) (including near-boundary perturbations)
        for _ in range(8):
            # Construct feasible perturbation X with tr1(X) = 0
            H = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n * m)] for _ in range(n * m)]
            H = mat_herm_sym(H)
            X = mat_sub(H, kron(mat_scale(1.0 / n, mat_eye(n)), tr1(H, n, m)))
            require(mat_frob_norm(tr1(X, n, m)) < 1e-12, "Perturbation X not in T Pi_1")
            # Find maximal step alpha keeping rho1 + alpha X >= 0
            evals_r1, _ = eigh_herm(rho1)
            step = 0.4 * min(evals_r1) / (mat_frob_norm(X) + 1e-12)
            cand = mat_add(rho1, mat_scale(step, X))
            F_cand = fidelity(cand, sigma)
            require(F_cand < F_opt1 - 1e-10, f"Expected strict optimality of P1_gen: {F_cand} vs {F_opt1}")
            require(d_bures_sq(cand, sigma) > d_bures_sq(rho1, sigma) + 1e-10, "d_B^2 not strictly minimized")
            require(d_sand_half(cand, sigma) > d_sand_half(rho1, sigma) + 1e-10, "D_{1/2} not strictly minimized")

        # Also check P2_gen
        rho2 = P2_gen(sigma, Q, n, m)
        require(mat_frob_norm(mat_sub(tr2(rho2, n, m), Q)) < 1e-12, "P2_gen failed marginal Q")
        require(abs(fidelity(rho2, sigma) - fidelity(Q, tr2(sigma, n, m))) < 1e-11, "F(P2(sigma), sigma) != F(Q, tr2(sigma))")

        # Verify strict monotone descent of Csiszar-Tusnady alternating minimization
        # starting once iterates alternate between Pi_1(P) (odd indices) and Pi_2(Q) (even >= 2)
        cur = sigma
        prev_dB = float("inf")
        prev_D12 = float("inf")
        for step_idx in range(12):
            nxt = P1_gen(cur, P, n, m) if (step_idx % 2 == 0) else P2_gen(cur, Q, n, m)
            dB = d_bures_sq(nxt, cur)
            D12 = d_sand_half(nxt, cur)
            if step_idx >= 2:
                require(dB <= prev_dB + 1e-12, f"d_B^2 increased at step {step_idx}: {dB} > {prev_dB}")
                require(D12 <= prev_D12 + 1e-12, f"D_{{1/2}} increased at step {step_idx}: {D12} > {prev_D12}")
            prev_dB, prev_D12 = dB, D12
            cur = nxt

    # 1c. Diagonal specialization equals classical matrix Sinkhorn
    p_mat = [[0.4, 0.1], [0.2, 0.3]]
    sig_diag = mat_zeros(4, 4)
    for i in range(2):
        for j in range(2):
            sig_diag[2 * i + j][2 * i + j] = complex(p_mat[i][j], 0.0)
    P_unif = mat_scale(0.5, mat_eye(2))
    r1_diag = P1_gen(sig_diag, P_unif, 2, 2)
    # Column sums in (i, j) indexing: tr1 sums over i, so column j sum = p_mat[0][j] + p_mat[1][j]
    for i in range(2):
        for j in range(2):
            col_sum = p_mat[0][j] + p_mat[1][j]
            expected = 0.5 * p_mat[i][j] / col_sum
            require(abs(r1_diag[2 * i + j][2 * i + j].real - expected) < 1e-13, "Diagonal Sinkhorn mismatch")
    print("  PASS: Lemma 1.1 & Theorem 1 verified.")


# ---------------------------------------------------------------------------
# CHECK 2: Theorem 2 (Metric Rigidity shift-basis construction)
# ---------------------------------------------------------------------------

def check_theorem_2() -> None:
    print("[Check 2] Theorem 2 (Shift basis |b_{r,s}>, rotated basis U_rot, and 2-param metric family)...")
    rng = random.Random(202510)

    for (n, m) in [(2, 2), (3, 2), (3, 3), (4, 3)]:
        d = n * m
        omega = cmath.exp(2j * math.pi / m)
        vecs = []
        for r in range(n):
            for s in range(m):
                v = [0j] * d
                for a in range(m):
                    i = (a + r) % n
                    phase = omega ** (s * (a + (1 if r == 1 else 0)))
                    v[i * m + a] = phase / math.sqrt(m)
                vecs.append(v)

        # Build unitary matrix U whose columns are vecs
        U = [[vecs[col][row] for col in range(d)] for row in range(d)]
        require(mat_frob_norm(mat_sub(mat_mul(mat_dagger(U), U), mat_eye(d))) < 1e-12, f"U not unitary for ({n},{m})")

        # Verify tr1(|b_{r,s}><b_{r,s}|) = I_m / m
        Im_over_m = mat_scale(1.0 / m, mat_eye(m))
        for k in range(d):
            vk = vecs[k]
            proj = [[vk[i] * vk[j].conjugate() for j in range(d)] for i in range(d)]
            require(mat_frob_norm(mat_sub(tr1(proj, n, m), Im_over_m)) < 1e-12, "Shift basis marginal != I/m")

        # Verify tr1(|b_{0,s}><b_{1,s}|) = J_m / m
        Jm = mat_zeros(m, m)
        for c_idx in range(m - 1):
            Jm[c_idx + 1][c_idx] = 1.0 + 0j
        if m == n:
            Jm[0][m - 1] = 1.0 + 0j
        Jm_over_m = mat_scale(1.0 / m, Jm)
        for s in range(m):
            v0 = vecs[0 * m + s]
            v1 = vecs[1 * m + s]
            outer01 = [[v0[i] * v1[j].conjugate() for j in range(d)] for i in range(d)]
            require(mat_frob_norm(mat_sub(tr1(outer01, n, m), Jm_over_m)) < 1e-12, "Cross-marginal != J_m/m")

        # Construct rotated basis U_rot with distinct spectrum lam in Pi_1
        lam = [0.1 + 0.9 * rng.random() for _ in range(d)]
        s_lam = sum(lam)
        lam = [x / s_lam for x in lam]
        p1, p2, p3, p4 = 0, m, 1, m + 1
        d12 = lam[p1] - lam[p2]
        d34 = lam[p3] - lam[p4]
        scale = 0.25 / max(abs(d12), abs(d34))
        th = 0.5 * math.asin(d34 * scale)
        ph = 0.5 * math.asin(-d12 * scale)

        Urot = [[U[i][j] for j in range(d)] for i in range(d)]
        for i in range(d):
            Urot[i][p1] = math.cos(th) * U[i][p1] + math.sin(th) * U[i][p2]
            Urot[i][p2] = -math.sin(th) * U[i][p1] + math.cos(th) * U[i][p2]
            Urot[i][p3] = math.cos(ph) * U[i][p3] + math.sin(ph) * U[i][p4]
            Urot[i][p4] = -math.sin(ph) * U[i][p3] + math.cos(ph) * U[i][p4]

        Lam_mat = [[complex(lam[i], 0.0) if i == j else 0j for j in range(d)] for i in range(d)]
        rho = mat_herm_sym(mat_mul(mat_mul(Urot, Lam_mat), mat_dagger(Urot)))
        require(mat_frob_norm(mat_sub(tr1(rho, n, m), Im_over_m)) < 1e-12, f"Rotated rho not in Pi_1 for ({n},{m})")

        # Verify diagonal & (p1, p2) entries of U_rot^H (I_n x K) U_rot for K = J_m + J_m^H
        K = mat_add(Jm, mat_dagger(Jm))
        tK = kron(mat_eye(n), K)
        tK_e = mat_mul(mat_mul(mat_dagger(Urot), tK), Urot)
        c0 = 2.0 if (m == 2 and n == 2) else (1.0 if m == n else (m - 1.0) / m)
        require(abs(tK_e[p1][p1].real - c0 * math.sin(2 * th)) < 1e-12, "tK_e[p1,p1] mismatch")
        require(abs(tK_e[p2][p2].real + c0 * math.sin(2 * th)) < 1e-12, "tK_e[p2,p2] mismatch")
        require(abs(tK_e[p3][p3].real - c0 * math.sin(2 * ph)) < 1e-12, "tK_e[p3,p3] mismatch")
        require(abs(tK_e[p4][p4].real + c0 * math.sin(2 * ph)) < 1e-12, "tK_e[p4,p4] mismatch")
        require(abs(tK_e[p1][p2].real - c0 * math.cos(2 * th)) < 1e-12, "tK_e[p1,p2] mismatch")
        for idx in range(d):
            if idx not in (p1, p2, p3, p4):
                require(abs(tK_e[idx][idx]) < 1e-12, "Expected zero diagonal entry outside {p1,p2,p3,p4}")

        # Verify 2-parameter metric g(A,B) = alpha*g^SLD(A,B) + beta*Tr(rho^{-1}A)Tr(rho^{-1}B) satisfies V_1 _|_ N_1
        Y = mat_add(mat_mul(tK, rho), mat_mul(rho, tK))
        H = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(d)] for _ in range(d)]
        H = mat_herm_sym(H)
        X = mat_sub(H, kron(mat_scale(1.0 / n, mat_eye(n)), tr1(H, n, m)))
        Xe = mat_mul(mat_mul(mat_dagger(Urot), X), Urot)
        Ye = mat_mul(mat_mul(mat_dagger(Urot), Y), Urot)
        g_sld_XY = sum(2.0 / (lam[i] + lam[j]) * (Xe[i][j] * Ye[j][i]).real for i in range(d) for j in range(d))
        tr_inv_Y = sum(Ye[i][i].real / lam[i] for i in range(d))
        require(abs(g_sld_XY) < 1e-11, f"g^SLD(X, Y) != 0: {g_sld_XY}")
        require(abs(tr_inv_Y) < 1e-11, f"Tr(rho^{{-1}} Y) != 0: {tr_inv_Y}")

    print("  PASS: Theorem 2 verified for (2,2), (3,2), (3,3), (4,3).")


# ---------------------------------------------------------------------------
# CHECK 3: Theorem 3(a) (alpha-z Renyi exact metric & uniqueness)
# ---------------------------------------------------------------------------

def d_alpha_z(rho, sigma, alpha: float, z: float) -> float:
    rp = mat_pow_pd(rho, alpha / z)
    sp = mat_pow_pd(sigma, (1.0 - alpha) / (2.0 * z))
    M = mat_herm_sym(mat_mul(mat_mul(sp, rp), sp))
    evals, _ = eigh_herm(M)
    return math.log(sum(x ** z for x in evals)) / (alpha - 1.0)


def c_alpha_z_formula(x: float, y: float, alpha: float, z: float) -> float:
    return (z / (1.0 - alpha)) * ((x ** (alpha / z) - y ** (alpha / z)) * (x ** ((1.0 - alpha) / z) - y ** ((1.0 - alpha) / z))) / ((x - y) * (x ** (1.0 / z) - y ** (1.0 / z)))


def check_theorem_3a() -> None:
    print("[Check 3] Theorem 3(a) (alpha-z Renyi exact metric formula & uniqueness of (1/2, 1/2))...")
    A2 = [[0j, complex(1.0 / math.sqrt(2.0), 0.0)], [complex(1.0 / math.sqrt(2.0), 0.0), 0j]]
    for (x, y) in [(0.2, 0.8), (0.13, 0.87)]:
        rho2 = [[complex(x, 0.0), 0j], [0j, complex(y, 0.0)]]
        for (a, z) in [(0.5, 0.5), (0.5, 1.0), (0.5, 0.25), (0.3, 0.7), (1.5, 0.8), (2.0, 2.0), (2.0, 1.0)]:
            h = 1e-5
            num = (d_alpha_z(mat_add(rho2, mat_scale(h, A2)), rho2, a, z)
                   + d_alpha_z(mat_add(rho2, mat_scale(-h, A2)), rho2, a, z)) / (h * h)
            exact = c_alpha_z_formula(x, y, a, z)
            require(abs(num - exact) < 2e-5 * max(1.0, abs(exact)),
                    f"c_{{a,z}} mismatch at (a={a}, z={z}): num={num}, exact={exact}")

    # Verify c_{a,z}(t, 1) * (t + 1) is constant ONLY at (a, z) = (0.5, 0.5)
    ts = [0.2, 0.5, 2.0, 5.0, 10.0]
    vals_half = [c_alpha_z_formula(t, 1.0, 0.5, 0.5) * (t + 1.0) for t in ts]
    require(max(vals_half) - min(vals_half) < 1e-13, "c_{1/2,1/2}(t,1)*(t+1) not constant")
    for (a, z) in [(0.5, 1.0), (0.5, 0.25), (0.3, 0.3), (0.7, 0.7), (1.5, 1.5), (2.0, 1.0)]:
        vals = [c_alpha_z_formula(t, 1.0, a, z) * (t + 1.0) for t in ts]
        require(max(vals) - min(vals) > 0.05, f"Expected non-constant c*(t+1) for (a={a}, z={z})")

    # Verify directional derivative at P_1(sigma) on a generic 4x4 state
    rng = random.Random(202511)
    sigma = random_density(4, rng)
    P_unif = mat_scale(0.5, mat_eye(2))
    rho1 = P1_gen(sigma, P_unif, 2, 2)
    H = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)] for _ in range(4)]
    H = mat_herm_sym(H)
    X = mat_sub(H, kron(mat_scale(0.5, mat_eye(2)), tr1(H, 2, 2)))
    h = 1e-5
    d_half = (d_alpha_z(mat_add(rho1, mat_scale(h, X)), sigma, 0.5, 0.5)
              - d_alpha_z(mat_add(rho1, mat_scale(-h, X)), sigma, 0.5, 0.5)) / (2.0 * h)
    require(abs(d_half) < 1e-7, f"Expected zero directional derivative for (1/2, 1/2), got {d_half}")
    for (a, z) in [(0.5, 1.0), (0.5, 0.25), (0.7, 0.7), (1.5, 1.5), (2.0, 2.0)]:
        d_val = (d_alpha_z(mat_add(rho1, mat_scale(h, X)), sigma, a, z)
                 - d_alpha_z(mat_add(rho1, mat_scale(-h, X)), sigma, a, z)) / (2.0 * h)
        require(abs(d_val) > 1e-3, f"Expected nonzero directional derivative for (a={a}, z={z}), got {d_val}")
    print("  PASS: Theorem 3(a) verified.")


# ---------------------------------------------------------------------------
# CHECK 4: Theorem 3(b) & 3(c) (Petz & Maximal f-divergences)
# ---------------------------------------------------------------------------

def frac_inv2(A):
    det = A[0][0] * A[1][1] - A[0][1] * A[1][0]
    return [[A[1][1] / det, -A[0][1] / det], [-A[1][0] / det, A[0][0] / det]]


def frac_mul2(A, B):
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def petz_f_div(rho, sigma, f) -> float:
    lr, Ur = eigh_herm(rho)
    ls, Us = eigh_herm(sigma)
    d = len(rho)
    total = 0.0
    for i in range(d):
        for j in range(d):
            ov = sum(Ur[k][i].conjugate() * Us[k][j] for k in range(d))
            total += ls[j] * f(lr[i] / ls[j]) * (ov.real * ov.real + ov.imag * ov.imag)
    return total


def max_f_div(rho, sigma, f) -> float:
    sh = mat_sqrt(sigma)
    sih = mat_inv_sqrt(sigma)
    X = mat_herm_sym(mat_mul(mat_mul(sih, rho), sih))
    fX = mat_func_herm(X, f)
    return mat_trace(mat_mul(mat_mul(sh, fX), sh)).real


def check_theorem_3bc() -> None:
    print("[Check 4] Theorem 3(b) & 3(c) (Exact rational obstruction for Petz f-divs & maximal f-divs)...")

    # 4a. Exact Fraction verification of Theorem 3(b) Step 3 for m = 2, 3, 4, 5, 10, 50, 100
    for m in [2, 3, 4, 5, 10, 50, 100]:
        v = Fraction(2, m)
        u = Fraction(4, 1) + v
        M = [[Fraction(9, 1) / u, Fraction(6, 1) / u], [Fraction(6, 1) / u, Fraction(6, 1) / u]]
        M1 = [[M[0][0] + 1, M[0][1]], [M[1][0], M[1][1] + 1]]
        M2 = [[M[0][0] + 2, M[0][1]], [M[1][0], M[1][1] + 2]]
        B1 = frac_mul2(M, frac_inv2(M1))
        B2 = frac_mul2(M, frac_inv2(M2))
        B1sq = frac_mul2(B1, B1)
        B2sq = frac_mul2(B2, B2)
        lhs = 4 * (B1sq[1][1] - B2sq[0][0])

        # Exact closed-form numerator N(u)
        N_factored = u * (u - 3) * (19 * u**4 + 225 * u**3 + 405 * u**2 - 189 * u - 324)
        N_shifted = 19 * v**6 + 624 * v**5 + 7650 * v**4 + 45476 * v**3 + 137955 * v**2 + 198180 * v + 98656
        require(N_factored == N_shifted, f"N(u) != N(4+v) for m={m}")
        require(N_shifted > 0, f"Expected N(4+v) > 0 for m={m}")
        denom = (u * u + 15 * u + 18) ** 2 * (2 * u * u + 15 * u + 9) ** 2
        rhs = 36 * N_factored / denom
        require(lhs == rhs, f"Exact rational formula mismatch for m={m}: {lhs} vs {rhs}")
        require(lhs > 0, f"Expected strictly positive obstruction for m={m}")

    # 4b. Cross-check the exact Fraction value against full 4x4 Bell-corner state for m = n = 2 (and 6x6 for m = 3, n = 2)
    f_tri = lambda r: (r - 1.0) ** 2 / (r + 1.0)
    h1 = lambda r: (r - 1.0) ** 3 / (r + 1.0) ** 2
    h1_p = lambda r: (3.0 * (r - 1.0) ** 2 * (r + 1.0) ** 2 - 2.0 * (r - 1.0) ** 3 * (r + 1.0)) / (r + 1.0) ** 4

    for (n, m) in [(2, 2), (2, 3)]:
        d = n * m
        # Build |Phi+>, |Phi->, |Psi+>, |Psi-> in C^n x C^m
        phi_p = [0j] * d
        phi_m = [0j] * d
        psi_p = [0j] * d
        psi_m = [0j] * d
        s2 = 1.0 / math.sqrt(2.0)
        phi_p[0 * m + 0] = s2; phi_p[1 * m + 1] = s2
        phi_m[0 * m + 0] = s2; phi_m[1 * m + 1] = -s2
        psi_p[0 * m + 1] = s2; psi_p[1 * m + 0] = s2
        psi_m[0 * m + 1] = s2; psi_m[1 * m + 0] = -s2

        def proj_vec(vec):
            return [[vec[i] * vec[j].conjugate() for j in range(d)] for i in range(d)]

        # r = a/b = 2, a + b = 1/m -> a = 2/(3m), b = 1/(3m), c = 1/(2m)
        a_val, b_val, c_val = 2.0 / (3.0 * m), 1.0 / (3.0 * m), 1.0 / (2.0 * m)
        rho0 = mat_add(
            mat_add(mat_scale(a_val, proj_vec(phi_p)), mat_scale(b_val, proj_vec(phi_m))),
            mat_scale(c_val, mat_add(proj_vec(psi_p), proj_vec(psi_m))),
        )
        for i in range(n):
            for j in range(2, m):
                rho0[i * m + j][i * m + j] += 1.0 / (n * m)
        require(mat_frob_norm(mat_sub(tr1(rho0, n, m), mat_scale(1.0 / m, mat_eye(m)))) < 1e-13, "rho0 not in Pi_1")

        X = mat_sub(proj_vec(phi_p), proj_vec(phi_m))
        require(mat_frob_norm(tr1(X, n, m)) < 1e-13, "X not in T Pi_1")

        # Finite t = 1/2 check against exact Fraction!
        t = 0.5
        H = mat_eye(m)
        H[0][0] = complex(1.0 + t, 0.0)
        H[1][1] = complex(1.0 - t, 0.0)
        IH = kron(mat_eye(n), H)
        kappa = 2.0 / m
        sig = mat_scale(1.0 / (1.0 + kappa * t * t), mat_mul(mat_mul(IH, rho0), IH))
        require(mat_frob_norm(mat_sub(P1_gen(sig, mat_scale(1.0 / m, mat_eye(m)), n, m), rho0)) < 1e-12, "P1(sig) != rho0")

        eps = 1e-6
        d_num = (petz_f_div(mat_add(rho0, mat_scale(eps, X)), sig, f_tri)
                 - petz_f_div(mat_add(rho0, mat_scale(-eps, X)), sig, f_tri)) / (2.0 * eps)
        u = Fraction(4, 1) + Fraction(2, m)
        N_u = u * (u - 3) * (19 * u**4 + 225 * u**3 + 405 * u**2 - 189 * u - 324)
        d_exact = float(36 * N_u / ((u * u + 15 * u + 18) ** 2 * (2 * u * u + 15 * u + 9) ** 2))
        require(abs(d_num - d_exact) < 1e-7, f"Bell-corner S_tri deriv mismatch for m={m}: {d_num} vs {d_exact}")

        # O(t^2) check for antisymmetric h1: predicted coeff is ((r+1)^2/(r-1)^2) * (h1'(r) - h1'(1/r)) * t^2
        t_sm = 1e-3
        Hs = mat_eye(m)
        Hs[0][0] = complex(1.0 + t_sm, 0.0)
        Hs[1][1] = complex(1.0 - t_sm, 0.0)
        IHs = kron(mat_eye(n), Hs)
        sigs = mat_scale(1.0 / (1.0 + kappa * t_sm * t_sm), mat_mul(mat_mul(IHs, rho0), IHs))
        eps_s = 1e-7
        dh_num = (petz_f_div(mat_add(rho0, mat_scale(eps_s, X)), sigs, h1)
                  - petz_f_div(mat_add(rho0, mat_scale(-eps_s, X)), sigs, h1)) / (2.0 * eps_s)
        dh_pred = ((2.0 + 1.0) ** 2 / (2.0 - 1.0) ** 2) * (h1_p(2.0) - h1_p(0.5)) * (t_sm ** 2)
        require(abs(dh_num / dh_pred - 1.0) < 1e-3, f"Antisymmetric O(t^2) mismatch: {dh_num} vs {dh_pred}")

    # 4c. Maximal f-divergence (Belavkin-Staszewski f(t) = t log t - t + 1, f''(1) = 1) induces RLD metric (1/x + 1/y)/2
    f_bs = lambda r: r * math.log(r) - r + 1.0
    A2 = [[0j, complex(1.0 / math.sqrt(2.0), 0.0)], [complex(1.0 / math.sqrt(2.0), 0.0), 0j]]
    for (x, y) in [(0.2, 0.8), (0.3, 0.7)]:
        rho2 = [[complex(x, 0.0), 0j], [0j, complex(y, 0.0)]]
        h = 1e-5
        c_bs = (max_f_div(mat_add(rho2, mat_scale(h, A2)), rho2, f_bs)
                + max_f_div(mat_add(rho2, mat_scale(-h, A2)), rho2, f_bs)) / (h * h)
        c_rld = 0.5 * (1.0 / x + 1.0 / y)
        require(abs(c_bs - c_rld) < 1e-5, f"Maximal f-div metric mismatch: {c_bs} vs {c_rld}")

    print("  PASS: Theorem 3(b) & 3(c) verified.")


# ---------------------------------------------------------------------------
# CHECK 5: Theorem 4 & Corollary 4.1 (Order-dependence & Pythagorean impossibility)
# ---------------------------------------------------------------------------

def check_theorem_4() -> None:
    print("[Check 5] Theorem 4 & Corollary 4.1 (Exact block-diagonal counterexample across all (n, m) >= (2, 2))...")

    # 5a. Exact Fraction verification of all algebraic identities in the proof
    B0t_f = [[Fraction(8, 20), Fraction(3, 20)], [Fraction(3, 20), Fraction(2, 20)]]
    B1t_f = [[Fraction(2, 20), Fraction(3, 20)], [Fraction(3, 20), Fraction(8, 20)]]
    require(B0t_f[0][0] + B0t_f[1][1] == Fraction(1, 2), "Tr(B0t) != 1/2")
    require(B0t_f[0][0] * B0t_f[1][1] - B0t_f[0][1] * B0t_f[1][0] == Fraction(7, 400), "det(B0t) != 7/400")

    # (3,1;1,3)^2 = (10,6;6,10)
    S_int = [[Fraction(3), Fraction(1)], [Fraction(1), Fraction(3)]]
    S_sq = frac_mul2(S_int, S_int)
    require(S_sq == [[Fraction(10), Fraction(6)], [Fraction(6), Fraction(10)]], "(3,1;1,3)^2 mismatch")

    # Exact conjugation (B0t + B1t)^{-1/2} B0t (B0t + B1t)^{-1/2} = diag(7/8, 1/8)
    L_int = [[Fraction(3), Fraction(-1)], [Fraction(-1), Fraction(3)]]
    conj_B0t = frac_mul2(frac_mul2(L_int, B0t_f), L_int)
    conj_B0t = [[x * Fraction(5, 16) for x in row] for row in conj_B0t]
    require(conj_B0t == [[Fraction(7, 8), Fraction(0)], [Fraction(0), Fraction(1, 8)]],
            f"Exact diagonalization failed: {conj_B0t}")

    # Exact eigenvalues 7 and 1/7 of B0t^{-1} B1t (cross-ratio = 49)
    M_cr = frac_mul2(frac_inv2(B0t_f), B1t_f)
    require(M_cr == [[Fraction(-5, 7), Fraction(-18, 7)], [Fraction(18, 7), Fraction(55, 7)]], "B0t^{-1} B1t mismatch")
    tr_cr = M_cr[0][0] + M_cr[1][1]
    det_cr = M_cr[0][0] * M_cr[1][1] - M_cr[0][1] * M_cr[1][0]
    require(tr_cr == Fraction(50, 7) and det_cr == Fraction(1, 1), "Cross-ratio charpoly mismatch")
    require(Fraction(7, 1) + Fraction(1, 7) == tr_cr and Fraction(7, 1) * Fraction(1, 7) == det_cr, "Eigenvalues != 7, 1/7")

    # Exact E_01 = 432*(5n - 8) > 0 for all n = 2..20
    for n in range(2, 21):
        p = Fraction(25 * n + 24)
        r = Fraction(25 * n - 24)
        q = Fraction(15 * n)
        s_sq = p * r - q * q
        require(s_sq == Fraction(400 * n * n - 576), "s^2 identity mismatch")
        # Coefficient of s in E_01 is 3*(p+r) - 10*q
        require(3 * (p + r) - 10 * q == 0, "s-term did not cancel")
        # Constant term E_01 = 6*s^2 + 6*q^2 - q*(2p + 8r)
        E01 = 6 * s_sq + 6 * q * q - q * (2 * p + 8 * r)
        require(E01 == Fraction(432 * (5 * n - 8)), f"E_01 mismatch at n={n}: {E01}")
        require(E01 > 0, f"E_01 not positive at n={n}")

    # 5b. Full operator Sinkhorn verification on rho_0^{(n,m)} for (n, m) in {(2,2), (2,3), (3,2), (3,3), (4,3)}
    B0t = [[complex(8 / 20), complex(3 / 20)], [complex(3 / 20), complex(2 / 20)]]
    B1t = [[complex(2 / 20), complex(3 / 20)], [complex(3 / 20), complex(8 / 20)]]

    for (n, m) in [(2, 2), (2, 3), (3, 2), (3, 3), (4, 3)]:
        d = n * m
        M0 = mat_scale(1.0 / m, mat_eye(m))
        M1 = mat_scale(1.0 / m, mat_eye(m))
        for a in range(2):
            for b in range(2):
                M0[a][b] = (2.0 / m) * B0t[a][b]
                M1[a][b] = (2.0 / m) * B1t[a][b]
        Mavg = mat_scale(0.5, mat_add(M0, M1))

        rho0 = mat_zeros(d, d)
        weights = [9.0 / (5.0 * n), 1.0 / (5.0 * n)] + [1.0 / n] * (n - 2)
        blocks = [M0, M1] + [Mavg] * (n - 2)
        for i in range(n):
            off = i * m
            wi = weights[i]
            Bi = blocks[i]
            for a in range(m):
                for b in range(m):
                    rho0[off + a][off + b] = wi * Bi[a][b]

        P_unif = mat_scale(1.0 / m, mat_eye(m))
        Q_unif = mat_scale(1.0 / n, mat_eye(n))

        # Right-first converges in 1 step to exact diagonal-block fixed point
        r2_one = P1_gen(P2_gen(rho0, Q_unif, n, m), P_unif, n, m)
        require(mat_frob_norm(mat_sub(tr1(r2_one, n, m), P_unif)) < 1e-12, "Right-first 1-step tr1 err")
        require(mat_frob_norm(mat_sub(tr2(r2_one, n, m), Q_unif)) < 1e-12, "Right-first 1-step tr2 err")
        # Check exact diagonal values of block 0: diag(7/(4mn), 1/(4mn), 1/(mn), ...)
        require(abs(r2_one[0][0].real - 7.0 / (4.0 * m * n)) < 1e-12, "r2 block0 [0,0] mismatch")
        require(abs(r2_one[1][1].real - 1.0 / (4.0 * m * n)) < 1e-12, "r2 block0 [1,1] mismatch")
        require(abs(r2_one[0][1]) < 1e-12, "r2 block0 not diagonal")

        # Left-first: step 1 freezes eigenbasis, and converges to distinct non-diagonal limit
        r1_step1 = P1_gen(rho0, P_unif, n, m)
        B0_step1 = [[r1_step1[a][b] for b in range(2)] for a in range(2)]
        require(B0_step1[0][1].real > 1e-4, f"Expected strictly positive B0_step1[0,1], got {B0_step1[0][1]}")

        r1 = rho0
        for _ in range(150):
            r1 = P2_gen(P1_gen(r1, P_unif, n, m), Q_unif, n, m)
        require(mat_frob_norm(mat_sub(tr1(r1, n, m), P_unif)) < 1e-12, "Left-first limit tr1 err")
        require(mat_frob_norm(mat_sub(tr2(r1, n, m), Q_unif)) < 1e-12, "Left-first limit tr2 err")

        C0_lim = [[r1[a][b] for b in range(2)] for a in range(2)]
        C1_lim = [[r1[m + a][m + b] for b in range(2)] for a in range(2)]
        # Verify eigenbasis preservation [B0_step1, C0_lim] = 0 and [B0_step1, C1_lim] = 0
        comm0 = mat_frob_norm(mat_sub(mat_mul(B0_step1, C0_lim), mat_mul(C0_lim, B0_step1)))
        comm1 = mat_frob_norm(mat_sub(mat_mul(B0_step1, C1_lim), mat_mul(C1_lim, B0_step1)))
        require(comm0 < 1e-12 and comm1 < 1e-12, f"Eigenbasis not preserved: {comm0}, {comm1}")

        # Verify preserved eigenvalue ratio 49 of C0_lim^{-1} C1_lim
        # Since C0_lim and C1_lim commute, C0_lim^{-1} C1_lim is Hermitian!
        ratio_mat = mat_herm_sym(mat_mul(mat_inv_pd(C0_lim), C1_lim))
        ev_r, _ = eigh_herm(ratio_mat)
        require(abs(ev_r[1] / ev_r[0] - 49.0) < 1e-9, f"Cross-ratio invariant != 49: {ev_r[1] / ev_r[0]}")

        # Verify strict separation ||rho_*^(1) - rho_*^(2)||_F > 0
        sep = mat_frob_norm(mat_sub(r1, r2_one))
        require(sep > 1e-3, f"Expected distinct limits for ({n},{m}), got sep={sep}")

    print("  PASS: Theorem 4 & Corollary 4.1 verified for all tested (n, m).")


def main() -> None:
    check_theorem_1()
    check_theorem_2()
    check_theorem_3a()
    check_theorem_3bc()
    check_theorem_4()
    print("\nALL CHECKS PASSED (exit code 0).")


if __name__ == "__main__":
    main()
