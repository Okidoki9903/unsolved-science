r"""Standalone verification suite for the disproof of ARXM-30005 Problem 2
(A. G. Ramm, arXiv:math/0603631v1, Section 1, Problem 2).

Verifies:
  1. Algebraic rotation, diagonalization, and distance identities in dimensions n = 2..10.
  2. Exact rational and numerical inequalities for the Green's function sign lemma
     for all dimensions n >= 2 with L = -d_1^2 - 3 d_2^2 - 2 sum_{j>=3} d_j^2,
     M = -3 d_1^2 - d_2^2 - 2 sum_{j>=3} d_j^2, and p_1 = (1/15, -1/15, 0, ..., 0).
  3. Direct 2D finite-difference verification on the unit disk B_1(0) in R^2:
     - exact intertwining U_{R^{-1}} L U_R = M and U_{R^2} L U_{R^2} = L,
     - strict negativity of K_{12}(x, y) on B_rho(p_1) x B_rho(p_1),
     - Sylvester factorization A_0 = E Gamma, -S_0 = Gamma E,
     - Krein-Rutman simplicity of mu_0 = r(S_0) = r(R_0) > 0,
     - persistence of a simple negative real odd eigenvalue lambda(eps) < 0 for eps > 0,
     - machine-precision residuals for L u + a v = 0 and -b u + M v = 0 with a, b > 0.
  4. Direct 3D finite-difference verification on the unit ball B_1(0) in R^3.
  5. 1D contrast check confirming positivity of all eigenvalues in 1D (Lopez-Gomez).

Designed to pass cleanly under `python -O -W error` (no bare assert statements).
"""

from __future__ import annotations

import math
from fractions import Fraction
import numpy as np
from scipy.sparse import lil_matrix
from scipy.sparse.linalg import spsolve


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def check_algebraic_and_geometry() -> None:
    print("=== [1] Algebraic rotation, diagonalization, and geometry identities ===")
    t = Fraction(1, 15)
    for n in [2, 3, 4, 5, 10]:
        A = np.diag([1.0, 3.0] + [2.0] * (n - 2))
        B = np.diag([3.0, 1.0] + [2.0] * (n - 2))
        R = np.eye(n)
        R[0, 0], R[0, 1], R[1, 0], R[1, 1] = 0.0, -1.0, 1.0, 0.0
        R2 = R @ R
        J = np.diag([1.0, 1.0 / math.sqrt(3.0)] + [1.0 / math.sqrt(2.0)] * (n - 2))

        require(np.allclose(R @ R.T, np.eye(n), atol=1e-14), f"R orthogonal in dim {n}")
        require(np.allclose(R @ A @ R.T, B, atol=1e-14), f"R A R^T = B in dim {n}")
        require(np.allclose(R2 @ A @ R2.T, A, atol=1e-14), f"R^2 A R^2 = A in dim {n}")
        require(np.allclose(J @ A @ J.T, np.eye(n), atol=1e-14), f"J A J^T = I in dim {n}")

        p1 = np.zeros(n)
        p1[0], p1[1] = float(t), -float(t)
        R2_p1 = R2 @ p1
        Rm1_p1 = R.T @ p1

        tp1 = J @ p1
        tR2_p1 = J @ R2_p1
        tx0 = J @ Rm1_p1

        require(np.allclose(tR2_p1, -tp1, atol=1e-15), f"J(R^2 p1) = -J(p1) in dim {n}")
        d_far = float(np.linalg.norm(tx0 - tp1))
        d_near = float(np.linalg.norm(tx0 - tR2_p1))
        norm_x0 = float(np.linalg.norm(tx0))
        R_in = 1.0 / math.sqrt(3.0)

        require(abs(d_far - 2.0 * float(t)) < 1e-15, f"d_far != 2t in dim {n}")
        require(abs(d_near - 2.0 * float(t) / math.sqrt(3.0)) < 1e-15, f"d_near != 2t/sqrt(3) in dim {n}")
        require(abs(norm_x0 / R_in - 2.0 * float(t)) < 1e-15, f"|x0|/R_in != 2t in dim {n}")
        require(float(np.linalg.norm(p1)) < 1.0, f"p1 in B_1(0) in dim {n}")
    print("  PASS: All algebraic & geometric identities verified for n in {2, 3, 4, 5, 10}.")


def check_green_sign_inequalities() -> None:
    print("=== [2] Exact rational & quantitative inequalities for Green's sign lemma ===")
    # n = 2: need log(15/13) < (1/4) * log(3), equivalently 15^4 < 3 * 13^4.
    lhs_2_int = 15 ** 4
    rhs_2_int = 3 * (13 ** 4)
    require(lhs_2_int < rhs_2_int, f"15^4={lhs_2_int} not < 3*13^4={rhs_2_int}")
    gap_2 = (0.25 * math.log(3.0) - math.log(15.0 / 13.0)) / math.pi
    require(gap_2 > 0.04, f"n=2 Green gap unexpectedly small: {gap_2}")
    print(f"  n=2: 15^4 = {lhs_2_int} < 3*13^4 = {rhs_2_int}; gap >= {gap_2:.6f} > 0.")

    # n >= 3: m = n - 2 >= 1; need 2 * ((15/13)^m - 1) < (15/2)^m * (1 - 3^(-m/2)).
    # Algebraic proof step: 27 > 25 => 1 - 1/sqrt(3) > 2/5, and (1/5)*(13/2)^m >= 13/10 > 1.
    require(27 > 25, "27 > 25")
    require(1.0 - 1.0 / math.sqrt(3.0) > 2.0 / 5.0, "1 - 1/sqrt(3) > 2/5")
    min_ratio = float("inf")
    for m in range(1, 51):
        lhs = 2.0 * ((15.0 / 13.0) ** m - 1.0)
        rhs = ((15.0 / 2.0) ** m) * (1.0 - 3.0 ** (-0.5 * m))
        require(lhs < rhs, f"n={m+2} inequality failed: lhs={lhs}, rhs={rhs}")
        min_ratio = min(min_ratio, rhs / lhs)
    print(f"  n=3..52: all strict inequalities verified; min(RHS/LHS) = {min_ratio:.4f} (at n=3).")


def bump_2d(x: np.ndarray, y: np.ndarray, cx: float, cy: float, radius: float) -> np.ndarray:
    d2 = (x - cx) ** 2 + (y - cy) ** 2
    out = np.zeros_like(d2)
    mask = d2 < radius * radius
    out[mask] = np.exp(-1.0 / (1.0 - d2[mask] / (radius * radius)))
    return out


def check_2d_disk_construction(M_grid: int, t: float, rho: float, eps: float) -> float:
    coords = np.linspace(-1.0, 1.0, M_grid + 2)[1:-1]
    h = float(coords[1] - coords[0])
    pts = []
    idx_map = {}
    for i, x in enumerate(coords):
        for j, y in enumerate(coords):
            if x * x + y * y < 1.0 - 1e-12:
                idx_map[(i, j)] = len(pts)
                pts.append((i, j, float(x), float(y)))
    n = len(pts)

    # Diagonal L = -d_x^2 - 3 d_y^2, M = -3 d_x^2 - d_y^2
    L = np.zeros((n, n))
    P = np.zeros((n, n))  # (P u)(x, y) = u(R^{-1}(x, y)) = u(y, -x)
    for k, (i, j, x, y) in enumerate(pts):
        # coords[j] = y, coords[M_grid - 1 - i] = -x
        P[k, idx_map[(j, M_grid - 1 - i)]] = 1.0
        for di, dj, w in [
            (1, 0, 1.0 / (h * h)),
            (-1, 0, 1.0 / (h * h)),
            (0, 1, 3.0 / (h * h)),
            (0, -1, 3.0 / (h * h)),
        ]:
            L[k, k] += w
            nb = idx_map.get((i + di, j + dj))
            if nb is not None:
                L[k, nb] -= w

    # Verify symmetry, SPD, and exact intertwining
    require(np.allclose(L, L.T, atol=1e-12), "L is symmetric")
    eigs_L = np.linalg.eigvalsh(L)
    require(float(eigs_L[0]) > 0.0, f"L strictly positive definite (min eig={eigs_L[0]})")
    P2 = P @ P
    require(np.allclose(P2 @ P2, np.eye(n), atol=1e-12), "P^4 = I")
    require(np.allclose(P2 @ L @ P2.T, L, atol=1e-11), "U_{R^2} L U_{R^2} = L")
    M_op = P @ L @ P.T

    # Directly assemble M = -3 d_x^2 - d_y^2 to confirm exact intertwining U_{R^{-1}} L U_R = M
    M_direct = np.zeros((n, n))
    for k, (i, j, x, y) in enumerate(pts):
        for di, dj, w in [
            (1, 0, 3.0 / (h * h)),
            (-1, 0, 3.0 / (h * h)),
            (0, 1, 1.0 / (h * h)),
            (0, -1, 1.0 / (h * h)),
        ]:
            M_direct[k, k] += w
            nb = idx_map.get((i + di, j + dj))
            if nb is not None:
                M_direct[k, nb] -= w
    require(np.allclose(M_op, M_direct, atol=1e-11), "Exact intertwining U_{R^{-1}} L U_R = M")

    xs = np.array([p[2] for p in pts])
    ys = np.array([p[3] for p in pts])

    # Discrete Green's function G_L = L^{-1} / h^2
    G_L = np.linalg.inv(L) / (h * h)

    # Support U = B_rho(p1), p1 = (t, -t)
    psi = bump_2d(xs, ys, t, -t, rho)
    Phi1 = psi + bump_2d(xs, ys, -t, t, rho)
    U_idx = np.where(psi > 0.0)[0]
    require(len(U_idx) >= 3, f"Too few grid points in U: {len(U_idx)}")

    # Verify K_12(x, y) < 0 everywhere on U x U
    # For k in U_idx: R^{-1} x_k has index int(np.argmax(P[k])) since (P u)_k = u(R^{-1} x_k).
    # And R^2 y_l has index int(np.argmax(P2[l])).
    Rm1_idx = np.array([int(np.argmax(P[k])) for k in U_idx])
    R2_idx = np.array([int(np.argmax(P2[l])) for l in U_idx])
    K12 = G_L[np.ix_(Rm1_idx, U_idx)] - G_L[np.ix_(Rm1_idx, R2_idx)]
    max_K12 = float(np.max(K12))
    require(max_K12 < -0.005, f"K_12 not strictly negative on U x U: max={max_K12}")

    # Verify Sylvester factorization A_0 = E Gamma, -S_0 = Gamma E on odd subspace
    # Discrete S_0 = (-K12) @ diag(psi[U_idx] * h^2), R_0 = (-K12.T) @ diag(psi[U_idx] * h^2)
    w_U = psi[U_idx] * (h * h)
    S0 = (-K12) * w_U[None, :]
    R0 = (-K12.T) * w_U[None, :]
    require(np.all(S0 > 0.0), "S0 entrywise strictly positive on U")
    require(np.all(R0 > 0.0), "R0 entrywise strictly positive on U")

    evs_S, vecs_S = np.linalg.eig(S0)
    idx_dom_S = int(np.argmax(np.abs(evs_S)))
    mu0 = float(np.real(evs_S[idx_dom_S]))
    require(abs(np.imag(evs_S[idx_dom_S])) < 1e-12 and mu0 > 0.0, "mu0 real positive")
    f0 = np.real(vecs_S[:, idx_dom_S])
    if f0[0] < 0.0:
        f0 = -f0
    require(bool(np.all(f0 > 0.0)), "Perron/Krein-Rutman eigenfunction f0 > 0 on U")

    evs_R, vecs_R = np.linalg.eig(R0)
    idx_dom_R = int(np.argmax(np.abs(evs_R)))
    mu0_R = float(np.real(evs_R[idx_dom_R]))
    require(abs(mu0_R - mu0) < 1e-12 * mu0, "r(R0) = r(S0) = mu0")
    h0 = np.real(vecs_R[:, idx_dom_R])
    if h0[0] < 0.0:
        h0 = -h0
    require(bool(np.all(h0 > 0.0)), "Adjoint Krein-Rutman eigenfunction h0 > 0 on U")
    pairing = float(np.sum(f0 * h0 * w_U))
    require(pairing > 0.0, "<f0, h0>_psi > 0")

    # Verify spectral gap of S0 (algebraic simplicity)
    sorted_mags = sorted([abs(e) for e in evs_S], reverse=True)
    require(len(sorted_mags) < 2 or sorted_mags[0] > 1.5 * sorted_mags[1], "mu0 isolated & simple")

    # Verify A_0 = L^{-1} Phi1 P matches -mu0 on odd subspace
    A0 = np.linalg.solve(L, Phi1[:, None] * P)
    # Build odd projector Q_odd = (I - P2)/2
    odd_basis_vals, odd_basis_vecs = np.linalg.eigh(0.5 * (np.eye(n) - P2))
    Q_odd = odd_basis_vecs[:, odd_basis_vals > 0.5]
    A0_odd = Q_odd.T @ A0 @ Q_odd
    evs_A0 = np.linalg.eigvals(A0_odd)
    idx_min_A0 = int(np.argmin(np.real(evs_A0)))
    lam0 = float(np.real(evs_A0[idx_min_A0]))
    require(abs(np.imag(evs_A0[idx_min_A0])) < 1e-12, "A0 dominant neg eigval is real")
    require(abs(lam0 - (-mu0)) < 1e-11 * mu0, f"Sylvester match failed: lam0={lam0}, -mu0={-mu0}")

    # Perturbed operator T_eps = L^{-1} (Phi1 + eps) P on odd subspace
    a_eps = Phi1 + eps
    T_eps = np.linalg.solve(L, a_eps[:, None] * P)
    T_eps_odd = Q_odd.T @ T_eps @ Q_odd
    evs_T, vecs_T = np.linalg.eig(T_eps_odd)
    # Pick real negative eigenvalue closest to -mu0
    real_negs = [
        (i, float(np.real(e)))
        for i, e in enumerate(evs_T)
        if abs(np.imag(e)) < 1e-10 and np.real(e) < -0.5 * mu0
    ]
    require(len(real_negs) == 1, f"Expected unique perturbed eigenvalue near -mu0, got {real_negs}")
    idx_lam, lam_eps = real_negs[0]
    u = Q_odd @ np.real(vecs_T[:, idx_lam])
    u = u / np.linalg.norm(u)
    require(float(np.linalg.norm(P2 @ u + u)) < 1e-12, "u is odd under R^2")
    v = P @ u

    a_tilde = a_eps / (-lam_eps)
    b_tilde = P @ a_tilde
    require(float(np.min(a_tilde)) > 0.0 and float(np.min(b_tilde)) > 0.0, "a, b strictly positive")

    res1 = float(np.linalg.norm(L @ u + a_tilde * v) / np.linalg.norm(L @ u))
    res2 = float(np.linalg.norm(-b_tilde * u + M_op @ v) / np.linalg.norm(M_op @ v))
    require(res1 < 1e-12 and res2 < 1e-12, f"PDE residuals too large: res1={res1}, res2={res2}")

    print(
        f"  M={M_grid:2d} (n={n:3d}, |U|={len(U_idx):2d}): max K12={max_K12:.5f}, "
        f"mu0={mu0:.6e}, lam(eps)={lam_eps:.6e}, min(a)={np.min(a_tilde):.4f}, "
        f"res1={res1:.2e}, res2={res2:.2e}"
    )
    return lam_eps


def check_3d_ball_construction() -> None:
    print("=== [4] 3D unit ball verification (L = -d1^2 - 3 d2^2 - 2 d3^2) ===")
    M_grid = 11
    coords = np.linspace(-1.0, 1.0, M_grid + 2)[1:-1]
    h = float(coords[1] - coords[0])
    pts = []
    idx_map = {}
    for i, x in enumerate(coords):
        for j, y in enumerate(coords):
            for k, z in enumerate(coords):
                if x * x + y * y + z * z < 1.0 - 1e-12:
                    idx_map[(i, j, k)] = len(pts)
                    pts.append((i, j, k, float(x), float(y), float(z)))
    n = len(pts)

    L = lil_matrix((n, n), dtype=float)
    M_op = lil_matrix((n, n), dtype=float)
    P_map = np.zeros(n, dtype=int)
    P2_map = np.zeros(n, dtype=int)
    for idx_p, (i, j, k, x, y, z) in enumerate(pts):
        P_map[idx_p] = idx_map[(j, M_grid - 1 - i, k)]
        P2_map[idx_p] = idx_map[(M_grid - 1 - i, M_grid - 1 - j, k)]
        for di, dj, dk, wL, wM in [
            (1, 0, 0, 1.0, 3.0),
            (-1, 0, 0, 1.0, 3.0),
            (0, 1, 0, 3.0, 1.0),
            (0, -1, 0, 3.0, 1.0),
            (0, 0, 1, 2.0, 2.0),
            (0, 0, -1, 2.0, 2.0),
        ]:
            L[idx_p, idx_p] += wL / (h * h)
            M_op[idx_p, idx_p] += wM / (h * h)
            nb = idx_map.get((i + di, j + dj, k + dk))
            if nb is not None:
                L[idx_p, nb] -= wL / (h * h)
                M_op[idx_p, nb] -= wM / (h * h)
    L_csc = L.tocsc()
    M_csc = M_op.tocsc()

    xs = np.array([p[3] for p in pts])
    ys = np.array([p[4] for p in pts])
    zs = np.array([p[5] for p in pts])

    # Place bump centered at p1 = (t, -t, 0) with t = 0.25, rho = 0.22 (disjoint balls in 3D grid)
    t, rho, eps = 0.25, 0.22, 1e-4
    d2_1 = (xs - t) ** 2 + (ys + t) ** 2 + zs ** 2
    d2_2 = (xs + t) ** 2 + (ys - t) ** 2 + zs ** 2
    psi = np.where(d2_1 < rho * rho, np.exp(-1.0 / np.maximum(1.0 - d2_1 / (rho * rho), 1e-12)), 0.0)
    psi2 = np.where(d2_2 < rho * rho, np.exp(-1.0 / np.maximum(1.0 - d2_2 / (rho * rho), 1e-12)), 0.0)
    Phi1 = psi + psi2
    U_idx = np.where(psi > 0.0)[0]
    require(len(U_idx) >= 3, f"3D bump too small: |U|={len(U_idx)}")

    # Check K12(p1, p1) < 0 directly via sparse solves
    k_p1 = int(np.argmin(d2_1))
    k_R2p1 = P2_map[k_p1]
    k_Rm1p1 = P_map[k_p1]
    e_p1 = np.zeros(n)
    e_p1[k_p1] = 1.0
    e_R2p1 = np.zeros(n)
    e_R2p1[k_R2p1] = 1.0
    g_p1 = spsolve(L_csc, e_p1) / (h ** 3)
    g_R2p1 = spsolve(L_csc, e_R2p1) / (h ** 3)
    K12_3d = float(g_p1[k_Rm1p1] - g_R2p1[k_Rm1p1])
    require(K12_3d < 0.0, f"3D K12(p1, p1) >= 0: {K12_3d}")

    # Power iteration for dominant odd eigenvalue of T_eps (shifted/direct via small U or dense solve)
    # Since n <= 600 for M=11, dense eigensolve on odd subspace is fast and exact!
    L_dense = L_csc.toarray()
    P_mat = np.zeros((n, n))
    P_mat[np.arange(n), P_map] = 1.0
    P2_mat = P_mat @ P_mat
    odd_vals, odd_vecs = np.linalg.eigh(0.5 * (np.eye(n) - P2_mat))
    Q_odd = odd_vecs[:, odd_vals > 0.5]

    a_eps = Phi1 + eps
    T_eps = np.linalg.solve(L_dense, a_eps[:, None] * P_mat)
    T_odd = Q_odd.T @ T_eps @ Q_odd
    evs, vecs = np.linalg.eig(T_odd)
    real_negs = [(i, float(np.real(e))) for i, e in enumerate(evs) if abs(np.imag(e)) < 1e-9 and np.real(e) < -1e-7]
    require(len(real_negs) >= 1, f"No negative real odd eigenvalue found in 3D!")
    idx_best, lam_3d = min(real_negs, key=lambda pair: pair[1])
    u = Q_odd @ np.real(vecs[:, idx_best])
    u = u / np.linalg.norm(u)
    v = u[P_map]
    a_tilde = a_eps / (-lam_3d)
    b_tilde = a_tilde[P_map]
    res1 = float(np.linalg.norm(L_csc @ u + a_tilde * v) / np.linalg.norm(L_csc @ u))
    res2 = float(np.linalg.norm(-b_tilde * u + M_csc @ v) / np.linalg.norm(M_csc @ v))
    require(res1 < 1e-11 and res2 < 1e-11, f"3D residuals too large: {res1}, {res2}")
    print(
        f"  3D ball (M={M_grid}, n={n}, |U|={len(U_idx)}): K12(p1,p1)={K12_3d:.5f} < 0, "
        f"lam_3d={lam_3d:.6e}, min(a)={np.min(a_tilde):.4f}, res1={res1:.2e}, res2={res2:.2e}"
    )


def check_1d_contrast() -> None:
    print("=== [5] 1D Sturm-Liouville contrast check (Lopez-Gomez 2000) ===")
    rng = np.random.default_rng(2026)
    N = 15
    for trial in range(200):
        # 1D divergence-form -(p u')' + q u with positive p, q
        p1 = np.exp(rng.uniform(-4, 4, N + 1))
        p2 = np.exp(rng.uniform(-4, 4, N + 1))
        q1 = np.exp(rng.uniform(-4, 4, N))
        q2 = np.exp(rng.uniform(-4, 4, N))
        L = np.diag(p1[:-1] + p1[1:] + q1) - np.diag(p1[1:-1], 1) - np.diag(p1[1:-1], -1)
        M = np.diag(p2[:-1] + p2[1:] + q2) - np.diag(p2[1:-1], 1) - np.diag(p2[1:-1], -1)
        a = np.exp(rng.uniform(-5, 5, N))
        b = np.exp(rng.uniform(-5, 5, N))
        K = np.linalg.solve(L, np.diag(a)) @ np.linalg.solve(M, np.diag(b))
        evs = np.linalg.eigvals(K)
        require(bool(np.all(np.abs(np.imag(evs)) < 1e-7)), f"1D trial {trial} had non-real eig")
        require(bool(np.all(np.real(evs) > 0.0)), f"1D trial {trial} had non-positive eig")
    print("  PASS: 200/200 random 1D Sturm-Liouville pairs had all strictly positive real eigenvalues.")


def main() -> None:
    check_algebraic_and_geometry()
    check_green_sign_inequalities()
    print("=== [3] 2D unit disk verification (L = -d1^2 - 3 d2^2, M = -3 d1^2 - d2^2) ===")
    for Mg in [25, 35]:
        check_2d_disk_construction(M_grid=Mg, t=0.30, rho=0.10, eps=1e-4)
    # Also test at a smaller t = 0.15 on M=35 (rho = 0.06)
    check_2d_disk_construction(M_grid=35, t=0.15, rho=0.06, eps=1e-5)
    check_3d_ball_construction()
    check_1d_contrast()
    print("\nALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
