#!/usr/bin/env python3
"""
Independent reproducible verification for FORM-20433 / Ruskai (2007) Problem 23.
Verifies the qutrit Stinespring isometry V : C^3 -> C^3 (x) C^3 with a = 3/4, b = 1/3:
  V|0> = |00>
  V|1> = sqrt(1-a)|10> + sqrt(a)|01> = (1/2)|10> + (sqrt(3)/2)|01>
  V|2> = sqrt(1-b)|20> + sqrt(b)|02> = sqrt(2/3)|20> + (1/sqrt(3))|02>

Uses only Python's standard library (math, cmath).
"""

import cmath
import math
from fractions import Fraction


def mat_mul(A, B):
    m, k1 = len(A), len(A[0])
    k2, n = len(B), len(B[0])
    assert k1 == k2
    return [
        [sum(A[i][r] * B[r][j] for r in range(k1)) for j in range(n)]
        for i in range(m)
    ]


def mat_dag(A):
    m, n = len(A), len(A[0])
    return [[A[j][i].conjugate() for j in range(m)] for i in range(n)]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def max_abs_diff(A, B):
    return max(abs(A[i][j] - B[i][j]) for i in range(len(A)) for j in range(len(A[0])))


def partial_trace_B(rho_AB, dA=3, dB=3):
    out = [[0j for _ in range(dA)] for _ in range(dA)]
    for i in range(dA):
        for j in range(dA):
            out[i][j] = sum(rho_AB[3 * i + b][3 * j + b] for b in range(dB))
    return out


def partial_trace_A(rho_AB, dA=3, dB=3):
    out = [[0j for _ in range(dB)] for _ in range(dB)]
    for b1 in range(dB):
        for b2 in range(dB):
            out[b1][b2] = sum(rho_AB[3 * a + b1][3 * a + b2] for a in range(dA))
    return out


def kraus_apply(Ks, rho):
    d = len(rho)
    out = [[0j for _ in range(d)] for _ in range(d)]
    for K in Ks:
        out = mat_add(out, mat_mul(mat_mul(K, rho), mat_dag(K)))
    return out


def comp_channel(Ks, rho):
    k = len(Ks)
    out = [[0j for _ in range(k)] for _ in range(k)]
    for i in range(k):
        for j in range(k):
            prod = mat_mul(mat_mul(Ks[i], rho), mat_dag(Ks[j]))
            out[i][j] = sum(prod[r][r] for r in range(len(prod)))
    return out


def basis_matrix(r, c, d=3):
    E = [[0j for _ in range(d)] for _ in range(d)]
    E[r][c] = 1.0 + 0j
    return E


def main():
    a = 3.0 / 4.0
    b = 1.0 / 3.0
    s1a = math.sqrt(1.0 - a)  # 1/2
    sa = math.sqrt(a)         # sqrt(3)/2
    s1b = math.sqrt(1.0 - b)  # sqrt(2/3)
    sb = math.sqrt(b)         # 1/sqrt(3)

    # Stinespring isometry V : C^3 -> C^9 (row = 3*a_idx + b_idx, col = k)
    V = [[0j for _ in range(3)] for _ in range(9)]
    V[0][0] = 1.0 + 0j  # |00>
    V[3][1] = s1a       # |10>
    V[1][1] = sa        # |01>
    V[6][2] = s1b       # |20>
    V[2][2] = sb        # |02>

    # 1. Isometry check: V^dagger V = I_3
    VdV = mat_mul(mat_dag(V), V)
    I3 = [[1.0 + 0j if i == j else 0j for j in range(3)] for i in range(3)]
    print(f"[1] Isometry ||V^dag V - I_3||_max = {max_abs_diff(VdV, I3):.3e}")
    assert max_abs_diff(VdV, I3) < 1e-15

    # 2. Kraus operators derived from V
    # M_j[i][k] = V[3*i + j][k]
    M_from_V = [[[V[3 * i + j][k] for k in range(3)] for i in range(3)] for j in range(3)]
    # N_i[j][k] = V[3*i + j][k]
    N_from_V = [[[V[3 * i + j][k] for k in range(3)] for j in range(3)] for i in range(3)]

    M_explicit = [
        [[1.0 + 0j, 0j, 0j], [0j, 0.5 + 0j, 0j], [0j, 0j, s1b + 0j]],
        [[0j, sa + 0j, 0j], [0j, 0j, 0j], [0j, 0j, 0j]],
        [[0j, 0j, sb + 0j], [0j, 0j, 0j], [0j, 0j, 0j]],
    ]
    N_explicit = [
        [[1.0 + 0j, 0j, 0j], [0j, sa + 0j, 0j], [0j, 0j, sb + 0j]],
        [[0j, 0.5 + 0j, 0j], [0j, 0j, 0j], [0j, 0j, 0j]],
        [[0j, 0j, s1b + 0j], [0j, 0j, 0j], [0j, 0j, 0j]],
    ]
    assert max(max_abs_diff(M_from_V[j], M_explicit[j]) for j in range(3)) < 1e-15
    assert max(max_abs_diff(N_from_V[i], N_explicit[i]) for i in range(3)) < 1e-15
    print("[2] Kraus matrices M_j, N_i match V_iso exactly.")

    # 3. CPTP completeness: sum M_j^dag M_j = I_3, sum N_i^dag N_i = I_3
    sum_MdM = [[0j for _ in range(3)] for _ in range(3)]
    sum_NdN = [[0j for _ in range(3)] for _ in range(3)]
    for j in range(3):
        sum_MdM = mat_add(sum_MdM, mat_mul(mat_dag(M_explicit[j]), M_explicit[j]))
        sum_NdN = mat_add(sum_NdN, mat_mul(mat_dag(N_explicit[j]), N_explicit[j]))
    print(f"[3] Completeness ||sum M_j^dag M_j - I||_max = {max_abs_diff(sum_MdM, I3):.3e}")
    print(f"    Completeness ||sum N_i^dag N_i - I||_max = {max_abs_diff(sum_NdN, I3):.3e}")
    assert max_abs_diff(sum_MdM, I3) < 1e-15
    assert max_abs_diff(sum_NdN, I3) < 1e-15

    # 4. Partial-trace & complementary identities on all 9 basis operators E_{rs}
    max_ptB = 0.0
    max_ptA = 0.0
    max_compM = 0.0
    max_compN = 0.0
    for r in range(3):
        for c in range(3):
            E = basis_matrix(r, c)
            rho_AB = mat_mul(mat_mul(V, E), mat_dag(V))
            M_E = kraus_apply(M_explicit, E)
            N_E = kraus_apply(N_explicit, E)
            max_ptB = max(max_ptB, max_abs_diff(M_E, partial_trace_B(rho_AB)))
            max_ptA = max(max_ptA, max_abs_diff(N_E, partial_trace_A(rho_AB)))
            max_compM = max(max_compM, max_abs_diff(comp_channel(M_explicit, E), N_E))
            max_compN = max(max_compN, max_abs_diff(comp_channel(N_explicit, E), M_E))
    print(f"[4] Partial trace B vs M_kraus max diff = {max_ptB:.3e}")
    print(f"    Partial trace A vs N_kraus max diff = {max_ptA:.3e}")
    print(f"    Complementary M^C vs N max diff     = {max_compM:.3e}")
    print(f"    Complementary N^C vs M max diff     = {max_compN:.3e}")
    assert max(max_ptB, max_ptA, max_compM, max_compN) < 1e-15

    # 5. Choi vectors & exact Choi rank 3
    def vec(A):
        return [A[i][j] for i in range(3) for j in range(3)]

    def dot(u, v):
        return sum(u[k].conjugate() * v[k] for k in range(len(u)))

    m_vecs = [vec(M_explicit[j]) for j in range(3)]
    n_vecs = [vec(N_explicit[i]) for i in range(3)]
    for i in range(3):
        for j in range(3):
            if i != j:
                assert abs(dot(m_vecs[i], m_vecs[j])) < 1e-15
                assert abs(dot(n_vecs[i], n_vecs[j])) < 1e-15

    m_norms = [dot(m_vecs[j], m_vecs[j]).real for j in range(3)]
    n_norms = [dot(n_vecs[i], n_vecs[i]).real for i in range(3)]
    expected_m = [Fraction(23, 12), Fraction(3, 4), Fraction(1, 3)]
    expected_n = [Fraction(25, 12), Fraction(1, 4), Fraction(2, 3)]
    for j in range(3):
        assert abs(m_norms[j] - float(expected_m[j])) < 1e-14
        assert abs(n_norms[j] - float(expected_n[j])) < 1e-14
    print(f"[5] Choi(M) nonzero eigenvalues: {[str(x) for x in expected_m]} (rank = 3)")
    print(f"    Choi(N) nonzero eigenvalues: {[str(x) for x in expected_n]} (rank = 3)")

    # 6. Distinctness & non-degradability witnesses (exact Fraction arithmetic)
    # For M: D(E_00) = E_00, and (3/4) D(E_00) + (1/4) D(E_11) = (1/4) E_00 + (3/4) E_11
    # => D(E_11)_{0,0} = (1/4 - 3/4) / (1/4) = -2 < 0
    d_E11_00 = (Fraction(1, 4) - Fraction(3, 4)) / Fraction(1, 4)
    # For N: D'(E_00) = E_00, and (2/3) D'(E_00) + (1/3) D'(E_22) = (1/3) E_00 + (2/3) E_22
    # => D'(E_22)_{0,0} = (1/3 - 2/3) / (1/3) = -1 < 0
    dp_E22_00 = (Fraction(1, 3) - Fraction(2, 3)) / Fraction(1, 3)
    assert d_E11_00 == -2 and dp_E22_00 == -1
    print(f"[6] Non-degradability witnesses: D(E_11)_{{0,0}} = {d_E11_00}, D'(E_22)_{{0,0}} = {dp_E22_00}")
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
