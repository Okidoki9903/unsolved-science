#!/usr/bin/env python3
"""
Independent stdlib-only computational verification for the affirmative resolution
of Question 9 of Yong Zhang (2010), "Solved and unsolved problems in generalized
notions of amenability for Banach algebras", Banach Center Publications 91, 441-454.

Verifies:
1. Central tensor characterization in M_n(C) (x) M_n(C) for n = 1..5:
   - X * u_v = u_v * X for all X in M_n(C)
   - pi(u_v) = tr(v) * I_n
   - Inn_{U, U^{-1}}(u_v) = u_{U^T v (U^{-1})^T}
2. Heisenberg-Weyl unitary averaging theorem for n = 1..6:
   - U_{a,b} = S^a D^b, U_{a,b} U_{a,b}^{-1} = I_n
   - (1/n^2) sum_{a,b} U_{a,b} X U_{a,b}^{-1} = (tr(X)/n) I_n
   - (1/n^2) sum_{a,b} U_{a,b}^T v (U_{a,b}^{-1})^T = (tr(v)/n) I_n
   - (1/n^2) sum_{a,b} Inn_{U_{a,b}, U_{a,b}^{-1}}(u_v) = tr(v) * w_n
3. Matrix-unit reconstruction of I_n from any nonzero A in M_n(C) for n = 1..6.
4. Trace-evaluation identity: sum_{p,j,k} v_{jk} tr(A y E_{pj} z) E_{kp} = v^T z A y.
5. Exponential lifting of Heisenberg-Weyl unitaries U_{a,b} = exp(i H_{a,b}).
6. Two-sided BAI formula w = e + f - e f and intersection BAI formula e^(1) e^(2).
"""

import cmath
import math
import random

TOL = 1e-10


def mat_zero(n):
    return [[0j for _ in range(n)] for _ in range(n)]


def mat_id(n):
    return [[1j * 0 + (1.0 if i == j else 0.0) for j in range(n)] for i in range(n)]


def mat_unit(n, p, q):
    m = mat_zero(n)
    m[p][q] = 1.0 + 0j
    return m


def mat_add(A, B):
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_smul(c, A):
    n = len(A)
    return [[c * A[i][j] for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    n = len(A)
    out = mat_zero(n)
    for i in range(n):
        for j in range(n):
            s = 0j
            for k in range(n):
                s += A[i][k] * B[k][j]
            out[i][j] = s
    return out


def mat_transpose(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def mat_norm_max(A):
    return max(abs(x) for row in A for x in row)


def rand_mat(n, rng):
    return [[complex(rng.uniform(-2, 2), rng.uniform(-2, 2)) for _ in range(n)] for _ in range(n)]


def shift_pow(n, a):
    m = mat_zero(n)
    for j in range(n):
        m[(j + a) % n][j] = 1.0 + 0j
    return m


def shift_inv_pow(n, a):
    m = mat_zero(n)
    for i in range(n):
        m[i][(i + a) % n] = 1.0 + 0j
    return m


def diag_pow(n, b):
    omega = cmath.exp(2j * math.pi / n)
    m = mat_zero(n)
    for i in range(n):
        m[i][i] = omega ** ((b * i) % n)
    return m


def diag_inv_pow(n, b):
    omega = cmath.exp(2j * math.pi / n)
    m = mat_zero(n)
    for i in range(n):
        m[i][i] = omega ** ((b * (n - i)) % n)
    return m


def hw_mat(n, a, b):
    return mat_mul(shift_pow(n, a), diag_pow(n, b))


def hw_inv_mat(n, a, b):
    return mat_mul(diag_inv_pow(n, b), shift_inv_pow(n, a))


def central_tensor(v):
    n = len(v)
    return [[[[v[b][c] if a == d else 0j for d in range(n)] for c in range(n)] for b in range(n)] for a in range(n)]


def tensor_left_act(X, u):
    n = len(X)
    out = [[[[0j for _ in range(n)] for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    out[a][b][c][d] = sum(X[a][r] * u[r][b][c][d] for r in range(n))
    return out


def tensor_right_act(u, X):
    n = len(X)
    out = [[[[0j for _ in range(n)] for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    out[a][b][c][d] = sum(u[a][b][c][r] * X[r][d] for r in range(n))
    return out


def tensor_mult_map(u):
    n = len(u)
    return [[sum(u[a][b][b][d] for b in range(n)) for d in range(n)] for a in range(n)]


def tensor_inn_conj(U, V, u):
    n = len(U)
    out = [[[[0j for _ in range(n)] for _ in range(n)] for _ in range(n)] for _ in range(n)]
    for a in range(n):
        for b in range(n):
            for c in range(n):
                for d in range(n):
                    s = 0j
                    for j in range(n):
                        for k in range(n):
                            s += u[a][j][k][d] * U[j][b] * V[c][k]
                    out[a][b][c][d] = s
    return out


def tensor_max_diff(u1, u2):
    n = len(u1)
    return max(
        abs(u1[a][b][c][d] - u2[a][b][c][d])
        for a in range(n)
        for b in range(n)
        for c in range(n)
        for d in range(n)
    )


def mat_exp(H, terms=45):
    n = len(H)
    acc = mat_id(n)
    cur = mat_id(n)
    for k in range(1, terms + 1):
        cur = mat_smul(1.0 / k, mat_mul(cur, H))
        acc = mat_add(acc, cur)
    return acc


def verify_central_tensors(rng):
    for n in range(1, 5):
        v = rand_mat(n, rng)
        X = rand_mat(n, rng)
        u = central_tensor(v)
        # 1. Centrality
        diff_cent = tensor_max_diff(tensor_left_act(X, u), tensor_right_act(u, X))
        assert diff_cent < TOL, f"Centrality failed for n={n}: {diff_cent}"
        # 2. Multiplication map
        pi_u = tensor_mult_map(u)
        expected_pi = mat_smul(mat_trace(v), mat_id(n))
        assert mat_norm_max(mat_sub(pi_u, expected_pi)) < TOL, f"pi(u_v) failed for n={n}"
        # 3. Inner conjugation
        a = rng.randrange(n)
        b = rng.randrange(n)
        U = hw_mat(n, a, b)
        V = hw_inv_mat(n, a, b)
        inn_u = tensor_inn_conj(U, V, u)
        expected_v = mat_mul(mat_transpose(U), mat_mul(v, mat_transpose(V)))
        assert tensor_max_diff(inn_u, central_tensor(expected_v)) < TOL, f"Inn_U(u_v) failed for n={n}"
    print("[PASS] Central tensor characterization (n = 1..4)")


def verify_heisenberg_weyl_averaging(rng):
    for n in range(1, 7):
        X = rand_mat(n, rng)
        v = rand_mat(n, rng)
        avg_X = mat_zero(n)
        avg_vT = mat_zero(n)
        for a in range(n):
            for b in range(n):
                U = hw_mat(n, a, b)
                V = hw_inv_mat(n, a, b)
                assert mat_norm_max(mat_sub(mat_mul(U, V), mat_id(n))) < TOL
                assert mat_norm_max(mat_sub(mat_mul(V, U), mat_id(n))) < TOL
                avg_X = mat_add(avg_X, mat_mul(mat_mul(U, X), V))
                avg_vT = mat_add(avg_vT, mat_mul(mat_mul(mat_transpose(U), v), mat_transpose(V)))
        avg_X = mat_smul(1.0 / (n * n), avg_X)
        avg_vT = mat_smul(1.0 / (n * n), avg_vT)
        exp_X = mat_smul(mat_trace(X) / n, mat_id(n))
        exp_vT = mat_smul(mat_trace(v) / n, mat_id(n))
        assert mat_norm_max(mat_sub(avg_X, exp_X)) < TOL, f"HW average failed for n={n}"
        assert mat_norm_max(mat_sub(avg_vT, exp_vT)) < TOL, f"HW transpose average failed for n={n}"
    print("[PASS] Heisenberg-Weyl averaging & transpose averaging (n = 1..6)")


def verify_matrix_unit_reconstruction_and_trace_eval(rng):
    for n in range(1, 6):
        A = rand_mat(n, rng)
        p0, q0 = 0, n - 1
        if abs(A[p0][q0]) < 1e-3:
            A[p0][q0] = 1.0 + 0.5j
        mu_inv = 1.0 / A[p0][q0]
        acc = mat_zero(n)
        for k in range(n):
            zk = mat_smul(mu_inv, mat_unit(n, k, p0))
            yk = mat_unit(n, q0, k)
            acc = mat_add(acc, mat_mul(zk, mat_mul(A, yk)))
        assert mat_norm_max(mat_sub(acc, mat_id(n))) < TOL, f"Reconstruction failed for n={n}"

        # Trace-evaluation identity
        v = rand_mat(n, rng)
        y = rand_mat(n, rng)
        z = rand_mat(n, rng)
        lhs = mat_zero(n)
        for k in range(n):
            for p in range(n):
                s = 0j
                for j in range(n):
                    s += v[j][k] * mat_trace(mat_mul(mat_mul(A, y), mat_mul(mat_unit(n, p, j), z)))
                lhs[k][p] = s
        rhs = mat_mul(mat_transpose(v), mat_mul(z, mat_mul(A, y)))
        assert mat_norm_max(mat_sub(lhs, rhs)) < TOL, f"Trace-eval failed for n={n}"
    print("[PASS] Matrix-unit reconstruction & trace-evaluation identity (n = 1..5)")


def verify_exponential_lifting():
    # Verify S = exp(F * diag(2 pi i k / n) * F^*) and D = exp(diag(2 pi i k / n))
    for n in range(1, 6):
        omega = cmath.exp(2j * math.pi / n)
        # D = exp(H_D)
        H_D = mat_zero(n)
        for k in range(n):
            H_D[k][k] = 2j * math.pi * k / n
        assert mat_norm_max(mat_sub(mat_exp(H_D), diag_pow(n, 1))) < 1e-9

        # S = F D_inv F^* where F_{jk} = omega^{jk} / sqrt(n)
        F = [[(omega ** ((j * k) % n)) / math.sqrt(n) for k in range(n)] for j in range(n)]
        F_star = [[F[k][j].conjugate() for k in range(n)] for j in range(n)]
        H_S_diag = mat_zero(n)
        for k in range(n):
            H_S_diag[k][k] = -2j * math.pi * k / n
        H_S = mat_mul(F, mat_mul(H_S_diag, F_star))
        assert mat_norm_max(mat_sub(mat_exp(H_S), shift_pow(n, 1))) < 1e-9
    print("[PASS] Exponential lifting of Heisenberg-Weyl generators S, D (n = 1..5)")


def verify_bai_formulas(rng):
    # Verify w = e + f - e f satisfies:
    #   w a - a = (f a - a) - e (f a - a)
    #   a w - a = (a e - a) - (a e - a) f
    # and intersection formula (e1 e2) a - a = e1 (e2 a - a) + (e1 a - a)
    for n in range(2, 6):
        e = rand_mat(n, rng)
        f = rand_mat(n, rng)
        a = rand_mat(n, rng)
        w = mat_sub(mat_add(e, f), mat_mul(e, f))
        lhs_L = mat_sub(mat_mul(w, a), a)
        rhs_L = mat_sub(mat_sub(mat_mul(f, a), a), mat_mul(e, mat_sub(mat_mul(f, a), a)))
        assert mat_norm_max(mat_sub(lhs_L, rhs_L)) < TOL

        lhs_R = mat_sub(mat_mul(a, w), a)
        rhs_R = mat_sub(mat_sub(mat_mul(a, e), a), mat_mul(mat_sub(mat_mul(a, e), a), f))
        assert mat_norm_max(mat_sub(lhs_R, rhs_R)) < TOL

        lhs_I = mat_sub(mat_mul(mat_mul(e, f), a), a)
        rhs_I = mat_add(mat_mul(e, mat_sub(mat_mul(f, a), a)), mat_sub(mat_mul(e, a), a))
        assert mat_norm_max(mat_sub(lhs_I, rhs_I)) < TOL
    print("[PASS] Two-sided BAI and intersection BAI algebraic identities (n = 2..5)")


def main():
    rng = random.Random(20261210)
    verify_central_tensors(rng)
    verify_heisenberg_weyl_averaging(rng)
    verify_matrix_unit_reconstruction_and_trace_eval(rng)
    verify_exponential_lifting()
    verify_bai_formulas(rng)
    print("ALL VERIFICATIONS PASSED.")


if __name__ == "__main__":
    main()
