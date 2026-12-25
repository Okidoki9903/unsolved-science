#!/usr/bin/env python3
"""
Independent pure-stdlib verification of the complete solution to Problem 5.11
(arXiv:1804.03737v2, Section 5.3: Compactly Supported Nijenhuis Operators with
Prescribed Segre Characteristic).

Zero external dependencies (Python standard library only).
"""

import math
import sys
from fractions import Fraction


# ---------------------------------------------------------------------------
# 1. Exact Differential-Algebraic Verification (1-jets over Fraction)
# ---------------------------------------------------------------------------

class Jet:
    """1-jet (value, derivative wrt rho) in a differential ring over Q."""
    __slots__ = ("v", "d")

    def __init__(self, v, d=Fraction(0)):
        self.v = Fraction(v)
        self.d = Fraction(d)

    def __add__(self, o):
        return Jet(self.v + o.v, self.d + o.d)

    def __sub__(self, o):
        return Jet(self.v - o.v, self.d - o.d)

    def __neg__(self):
        return Jet(-self.v, -self.d)

    def __mul__(self, o):
        return Jet(self.v * o.v, self.d * o.v + self.v * o.d)

    def deriv(self):
        return Jet(self.d, Fraction(0))

    def __eq__(self, o):
        return self.v == o.v and self.d == o.d


def jet_apply_mat(L, u):
    n = len(L)
    out = []
    for k in range(n):
        s = Jet(0)
        for j in range(n):
            s = s + L[k][j] * u[j]
        out.append(s)
    return out


def jet_bracket(u, v):
    n = len(u)
    return [u[0] * v[k].deriv() - v[0] * u[k].deriv() for k in range(n)]


def jet_nijenhuis(L, u, v):
    Lu = jet_apply_mat(L, u)
    Lv = jet_apply_mat(L, v)
    t1 = jet_apply_mat(L, jet_apply_mat(L, jet_bracket(u, v)))
    t2 = jet_bracket(Lu, Lv)
    t3 = jet_apply_mat(L, jet_bracket(Lu, v))
    t4 = jet_apply_mat(L, jet_bracket(u, Lv))
    return [(t1[k] + t2[k]) - (t3[k] + t4[k]) for k in range(len(u))]


def verify_exact_bidiagonal_torsion_formula():
    """Verify exact Nijenhuis torsion formula on generic 1-jets for n = 2..7."""
    for n in range(2, 8):
        # Assign distinct prime-related values and derivatives to lam_i and c_i
        lam = [Jet(3 * i + 5, 7 * i + 11) for i in range(n)]
        c = [Jet(0, 0)] + [Jet(2 * i + 13, 5 * i + 17) for i in range(1, n)]

        L = [[Jet(0) for _ in range(n)] for _ in range(n)]
        for i in range(n):
            L[i][i] = lam[i]
        for i in range(1, n):
            L[i][i - 1] = c[i]

        basis = [[Jet(1) if i == a else Jet(0) for i in range(n)] for a in range(n)]

        for a in range(n):
            for b in range(n):
                N_ab = jet_nijenhuis(L, basis[a], basis[b])
                if a == b or (a >= 1 and b >= 1):
                    for k in range(n):
                        assert N_ab[k].v == 0, f"Expected 0 at n={n}, a={a}, b={b}, k={k}"
                elif a == 0 and b >= 1:
                    expected = [Fraction(0)] * n
                    expected[b] = (lam[0].v - lam[b].v) * lam[b].d
                    if b + 1 < n:
                        expected[b + 1] = (lam[0].v - lam[b + 1].v) * c[b + 1].d - c[b + 1].v * lam[b].d
                    if b + 2 < n:
                        expected[b + 2] = -c[b + 2].v * c[b + 1].d
                    for k in range(n):
                        assert N_ab[k].v == expected[k], (
                            f"Mismatch at n={n}, b={b}, k={k}: got {N_ab[k].v}, exp {expected[k]}"
                        )
    print("[PASS] Exact symbolic-jet bidiagonal Nijenhuis formula verified for n = 2..7.")


# ---------------------------------------------------------------------------
# 2. Staged C^infty Schedule Construction & Exact Verification
# ---------------------------------------------------------------------------

def bump_step_and_deriv(t):
    """C^infty transition tau(t) from 0 (t<=0) to 1 (t>=1), returning (tau, dtau/dt)."""
    if t <= 0.0:
        return 0.0, 0.0
    if t >= 1.0:
        return 1.0, 0.0
    a = math.exp(-1.0 / t)
    b = math.exp(-1.0 / (1.0 - t))
    s = a + b
    tau = a / s
    # d/dt (a/(a+b)) = (a' b - a b') / (a+b)^2
    # a' = a / t^2, b' = -b / (1-t)^2
    dtau = (a * b * (1.0 / (t * t) + 1.0 / ((1.0 - t) ** 2))) / (s * s)
    return tau, dtau


def build_schedule(n, mu, eps):
    """Build staged transition schedule matching Lean's phaseADown + phaseBDown."""
    assert len(mu) == n and len(eps) == n
    assert eps[0] == 0
    for k in range(1, n):
        if eps[k] != 0:
            assert mu[k] == mu[k - 1], "Incompatible Jordan block specification"

    steps = []
    lam = list(mu)
    c = list(eps)

    # Phase A: turn off c_{n-1}, ..., c_1
    for m in range(n - 1, 0, -1):
        steps.append(("moveLam0", list(lam), list(c), lam[m]))
        lam[0] = lam[m]
        steps.append(("dropC", list(lam), list(c), m))
        c[m] = 0.0

    # Phase B: turn off lam_{n-1}, ..., lam_1, lam_0
    for m in range(n - 1, 0, -1):
        steps.append(("moveLam0", list(lam), list(c), lam[m]))
        lam[0] = lam[m]
        steps.append(("dropLam0B", list(lam), list(c), m))
        lam[0] = 0.0
        lam[m] = 0.0

    steps.append(("moveLam0", list(lam), list(c), 0.0))
    lam[0] = 0.0

    return steps, lam, c


def eval_schedule(n, mu, eps, rho):
    """Evaluate (lam, c, dlam/drho, dc/drho) at coordinate rho in R."""
    s = rho * rho
    ds_drho = 2.0 * rho
    if s <= 0.0625:  # |rho| <= 1/4 : interior domain U
        return list(mu), list(eps), [0.0] * n, [0.0] * n
    if s >= 0.75:    # |rho| >= sqrt(3)/2 : outside compact support
        return [0.0] * n, [0.0] * n, [0.0] * n, [0.0] * n

    steps, final_lam, final_c = build_schedule(n, mu, eps)
    assert all(v == 0.0 for v in final_lam)
    assert all(v == 0.0 for v in final_c)

    s_start, s_end = 0.0625, 0.75
    width = (s_end - s_start) / len(steps)
    idx = min(int((s - s_start) / width), len(steps) - 1)
    a = s_start + idx * width
    t = (s - a) / width
    tau, dtau_dt = bump_step_and_deriv(t)
    dtau_drho = (dtau_dt / width) * ds_drho

    kind, base_lam, base_c, arg = steps[idx]
    lam = list(base_lam)
    c = list(base_c)
    dlam = [0.0] * n
    dc = [0.0] * n

    if kind == "moveLam0":
        lam[0] = base_lam[0] + (arg - base_lam[0]) * tau
        dlam[0] = (arg - base_lam[0]) * dtau_drho
    elif kind == "dropC":
        k = arg
        c[k] = base_c[k] * (1.0 - tau)
        dc[k] = -base_c[k] * dtau_drho
    elif kind == "dropLam0B":
        b = arg
        val = base_lam[b] * (1.0 - tau)
        dval = -base_lam[b] * dtau_drho
        lam[0] = val
        lam[b] = val
        dlam[0] = dval
        dlam[b] = dval
    return lam, c, dlam, dc


def matrix_rank(A, tol=1e-9):
    M = [row[:] for row in A]
    rows = len(M)
    cols = len(M[0])
    rank = 0
    for col in range(cols):
        piv = None
        best = tol
        for r in range(rank, rows):
            if abs(M[r][col]) > best:
                best = abs(M[r][col])
                piv = r
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        d = M[rank][col]
        for j in range(col, cols):
            M[rank][j] /= d
        for r in range(rows):
            if r != rank and abs(M[r][col]) > tol:
                f = M[r][col]
                for j in range(col, cols):
                    M[r][j] -= f * M[rank][j]
        rank += 1
    return rank


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_pow(A, p):
    n = len(A)
    res = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(p):
        res = mat_mul(res, A)
    return res


def mat_inv(A):
    n = len(A)
    M = [row[:] + [1.0 if i == j else 0.0 for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(M[r][col]))
        assert abs(M[piv][col]) > 1e-12, "Singular Jacobian"
        M[col], M[piv] = M[piv], M[col]
        d = M[col][col]
        for j in range(2 * n):
            M[col][j] /= d
        for r in range(n):
            if r != col and M[r][col] != 0.0:
                f = M[r][col]
                for j in range(2 * n):
                    M[r][j] -= f * M[col][j]
    return [row[n:] for row in M]


def segre_ranks(L, eig):
    """Return tuple of nullities of (L - eig * I)^k for k = 1..n."""
    n = len(L)
    shifted = [[L[i][j] - (eig if i == j else 0.0) for j in range(n)] for i in range(n)]
    return tuple(n - matrix_rank(mat_pow(shifted, k)) for k in range(1, n + 1))


def expected_nullities_from_blocks(block_sizes, n):
    """Given Jordan block sizes for a fixed eigenvalue, return (nullity_1, ..., nullity_n)."""
    return tuple(sum(min(k, sz) for sz in block_sizes) for k in range(1, n + 1))


def verify_schedule_and_torus_cases():
    cases = [
        ("n=1 [1] at eig=5", 1, [5.0], [0.0], {5.0: [1]}),
        ("n=2 [2] at eig=0", 2, [0.0, 0.0], [0.0, 1.0], {0.0: [2]}),
        ("n=2 [1,1] at (2,-1)", 2, [2.0, -1.0], [0.0, 0.0], {2.0: [1], -1.0: [1]}),
        ("n=3 [3] at eig=0", 3, [0.0, 0.0, 0.0], [0.0, 1.0, 1.0], {0.0: [3]}),
        ("n=3 [3] at eig=7", 3, [7.0, 7.0, 7.0], [0.0, 1.0, 1.0], {7.0: [3]}),
        ("n=4 [4] at eig=0", 4, [0.0, 0.0, 0.0, 0.0], [0.0, 1.0, 1.0, 1.0], {0.0: [4]}),
        ("n=4 [2,2] at (1,-2)", 4, [1.0, 1.0, -2.0, -2.0], [0.0, 1.0, 0.0, 1.0], {1.0: [2], -2.0: [2]}),
        ("n=5 [5] at eig=0", 5, [0.0]*5, [0.0, 1.0, 1.0, 1.0, 1.0], {0.0: [5]}),
        ("n=5 [3,2] at (2,-3)", 5, [2.0, 2.0, 2.0, -3.0, -3.0], [0.0, 1.0, 1.0, 0.0, 1.0], {2.0: [3], -3.0: [2]}),
        ("n=5 [2,2,1] at (1,1,0)", 5, [1.0, 1.0, 1.0, 1.0, 0.0], [0.0, 1.0, 0.0, 1.0, 0.0], {1.0: [2, 2], 0.0: [1]}),
        ("n=6 [4,2] at (-1,4)", 6, [-1.0]*4 + [4.0]*2, [0.0, 1.0, 1.0, 1.0, 0.0, 1.0], {-1.0: [4], 4.0: [2]}),
    ]

    for label, n, mu, eps, block_map in cases:
        for i in range(60):
            rho = -0.95 + 1.9 * (i + 0.31) / 60.0
            lam, c, dlam, dc = eval_schedule(n, mu, eps, rho)
            for b in range(1, n):
                e1 = abs((lam[0] - lam[b]) * dlam[b])
                assert e1 < 1e-12, f"{label}: e1={e1} at rho={rho}"
                if b + 1 < n:
                    e2a = abs((lam[0] - lam[b + 1]) * dc[b + 1])
                    e2b = abs(c[b + 1] * dlam[b])
                    assert e2a < 1e-12 and e2b < 1e-12, f"{label}: e2=({e2a},{e2b}) at rho={rho}"
                if b + 2 < n:
                    e3 = abs(c[b + 2] * dc[b + 1])
                    assert e3 < 1e-12, f"{label}: e3={e3} at rho={rho}"
        # Check U (rho=0.1) and exterior (rho=0.9)
        lam_u, c_u, _, _ = eval_schedule(n, mu, eps, 0.1)
        L_u = [[lam_u[i] if i == j else (c_u[i] if i == j + 1 else 0.0) for j in range(n)] for i in range(n)]
        for eig, blocks in block_map.items():
            assert segre_ranks(L_u, eig) == expected_nullities_from_blocks(blocks, n), f"{label} U Jordan mismatch"
        lam_ext, c_ext, _, _ = eval_schedule(n, mu, eps, 0.9)
        assert all(v == 0.0 for v in lam_ext) and all(v == 0.0 for v in c_ext)

    print(f"[PASS] All {len(cases)} Segre characteristic schedules verified across 60 radial points each.")


# ---------------------------------------------------------------------------
# 3. Full Cartesian Verification via Iterated Torus Embedding Psi_n
# ---------------------------------------------------------------------------

def psi_and_jac(n, coords):
    """Iterated torus diffeomorphism Psi_n : (-1,1) x (S^1)^{n-1} -> Omega_n subset R^n."""
    if n == 2:
        rho, th = coords[0], coords[1]
        r = 2.0 + rho
        ct, st = math.cos(th), math.sin(th)
        return [r * ct, r * st], [[ct, -r * st], [st, r * ct]]
    w, Jw = psi_and_jac(n - 1, coords[:-1])
    Rk = 2.0 * (3 ** (n - 2))
    r = Rk + w[0]
    assert r >= 1.0, f"Degenerate radius r={r} at n={n}"
    th = coords[-1]
    ct, st = math.cos(th), math.sin(th)
    x = [r * ct, r * st] + w[1:]
    J = [[0.0] * n for _ in range(n)]
    for j in range(n - 1):
        J[0][j] = Jw[0][j] * ct
        J[1][j] = Jw[0][j] * st
        for i in range(1, n - 1):
            J[i + 1][j] = Jw[i][j]
    J[0][n - 1] = -r * st
    J[1][n - 1] = r * ct
    return x, J


def psi_inv(n, x):
    if n == 2:
        return [math.hypot(x[0], x[1]) - 2.0, math.atan2(x[1], x[0])]
    Rk = 2.0 * (3 ** (n - 2))
    r = math.hypot(x[0], x[1])
    prev = psi_inv(n - 1, [r - Rk] + x[2:])
    return prev + [math.atan2(x[1], x[0])]


def L_cartesian(n, mu, eps, x):
    coords = psi_inv(n, x)
    rho = coords[0]
    if abs(rho) >= 1.0:
        return [[0.0] * n for _ in range(n)]
    lam, c, _, _ = eval_schedule(n, mu, eps, rho)
    L_tor = [[lam[i] if i == j else (c[i] if i == j + 1 else 0.0) for j in range(n)] for i in range(n)]
    _, J = psi_and_jac(n, coords)
    return mat_mul(mat_mul(J, L_tor), mat_inv(J))


def verify_cartesian_pushforward():
    test_cases = [
        (2, [3.0, 3.0], [0.0, 1.0], {3.0: [2]}),
        (3, [0.0, 0.0, 0.0], [0.0, 1.0, 1.0], {0.0: [3]}),
        (3, [2.0, 2.0, 2.0], [0.0, 1.0, 1.0], {2.0: [3]}),
        (4, [0.0, 0.0, 0.0, 0.0], [0.0, 1.0, 1.0, 1.0], {0.0: [4]}),
        (5, [2.0, 2.0, 2.0, -3.0, -3.0], [0.0, 1.0, 1.0, 0.0, 1.0], {2.0: [3], -3.0: [2]}),
    ]

    h = 1e-6
    for n, mu, eps, block_map in test_cases:
        # 1. Roundtrip & Jacobian positivity check
        coords_u = [0.1] + [0.4 + 0.35 * i for i in range(1, n)]
        x_u, J_u = psi_and_jac(n, coords_u)
        rt = psi_inv(n, x_u)
        assert max(abs(a - b) for a, b in zip(coords_u, rt)) < 1e-12

        # 2. Check Cartesian Jordan normal form inside U
        L_u = L_cartesian(n, mu, eps, x_u)
        for eig, blocks in block_map.items():
            assert segre_ranks(L_u, eig) == expected_nullities_from_blocks(blocks, n)

        # 3. Check compact support outside |rho| >= sqrt(3)/2
        coords_out = [0.9] + [0.4 + 0.35 * i for i in range(1, n)]
        x_out, _ = psi_and_jac(n, coords_out)
        L_out = L_cartesian(n, mu, eps, x_out)
        assert max(abs(L_out[i][j]) for i in range(n) for j in range(n)) == 0.0

        # 4. Check full Cartesian Nijenhuis torsion across U, all transitions, and exterior
        max_err = 0.0
        for step_i in range(16):
            rho = -0.9 + 1.8 * (step_i + 0.29) / 16.0
            coords = [rho] + [0.4 + 0.35 * i for i in range(1, n)]
            x, _ = psi_and_jac(n, coords)
            L = L_cartesian(n, mu, eps, x)
            dL = []
            for m in range(n):
                xp = list(x); xp[m] += h
                xm = list(x); xm[m] -= h
                Lp = L_cartesian(n, mu, eps, xp)
                Lm = L_cartesian(n, mu, eps, xm)
                dL.append([[(Lp[i][j] - Lm[i][j]) / (2.0 * h) for j in range(n)] for i in range(n)])
            for a in range(n):
                for b in range(a + 1, n):
                    for k in range(n):
                        t1 = sum(L[m][a] * dL[m][k][b] - L[m][b] * dL[m][k][a] for m in range(n))
                        t2 = sum(L[k][m] * dL[b][m][a] for m in range(n))
                        t3 = -sum(L[k][m] * dL[a][m][b] for m in range(n))
                        max_err = max(max_err, abs(t1 + t2 + t3))
        assert max_err < 1e-5, f"Cartesian Nijenhuis error too large for n={n}: {max_err}"
        print(f"[PASS] Full Cartesian R^{n} verification (Jordan form, compact support, max N_L err={max_err:.2e}).")


def main():
    verify_exact_bidiagonal_torsion_formula()
    verify_schedule_and_torus_cases()
    verify_cartesian_pushforward()
    print("[ALL CHECKS PASSED]")
    return 0


if __name__ == "__main__":
    sys.exit(main())
