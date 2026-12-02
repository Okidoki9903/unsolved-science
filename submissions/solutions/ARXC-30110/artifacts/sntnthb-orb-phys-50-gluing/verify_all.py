#!/usr/bin/env python3
r"""
Independent pure-stdlib adversarial verification suite for ORB-PHYS-50:
Finite non-perturbative non-Abelian gluing variety and DES classification.

Zero third-party dependencies (Python standard library only).
"""

import cmath
import math
import random
from itertools import permutations, product


# ---------------------------------------------------------------------------
# Pure-stdlib Finite Group Builder & Exact Verification Engine
# ---------------------------------------------------------------------------

def build_perm_group(name, perms, mat_fn, irreps):
    elems = list(perms)
    n = len(elems)
    idx = {g: i for i, g in enumerate(elems)}
    assert idx[tuple(range(len(elems[0])))] == 0, "Identity must be index 0"

    def mul_raw(a, b):
        return tuple(a[b[i]] for i in range(len(a)))

    def inv_raw(a):
        res = [0] * len(a)
        for i, v in enumerate(a):
            res[v] = i
        return tuple(res)

    mul = [[idx[mul_raw(a, b)] for b in elems] for a in elems]
    inv = [idx[inv_raw(a)] for a in elems]
    conj = [[mul[g][mul[x][inv[g]]] for x in range(n)] for g in range(n)]

    # Verify group axioms
    for a in range(n):
        assert mul[0][a] == a and mul[a][0] == a
        assert mul[a][inv[a]] == 0 and mul[inv[a]][a] == 0
        for b in range(n):
            for c in range(n):
                assert mul[mul[a][b]][c] == mul[a][mul[b][c]]

    char_tbl = []
    for rep_fn in irreps:
        chars = []
        for g in elems:
            M = rep_fn(g)
            tr = sum(M[i][i] for i in range(len(M)))
            chars.append(round(tr.real, 6) + 1j * round(tr.imag, 6))
        char_tbl.append(chars)

    mats = [mat_fn(g) for g in elems]
    return {
        "name": name,
        "n": n,
        "elems": elems,
        "idx": idx,
        "mul": mul,
        "inv": inv,
        "conj": conj,
        "mats": mats,
        "char_tbl": char_tbl,
    }


def make_Sn(k):
    elems = sorted(permutations(range(k)))  # starts with (0, 1, ..., k-1)
    def perm_mat(g):
        return [[1.0 if g[j] == i else 0.0 for j in range(k)] for i in range(k)]
    def sgn_mat(g):
        invs = sum(1 for i in range(k) for j in range(i + 1, k) if g[i] > g[j])
        return [[(-1.0) ** invs]]
    return build_perm_group(f"S_{k}", elems, perm_mat, [perm_mat, sgn_mat])


def make_An(k):
    def is_even(p):
        return sum(1 for i in range(k) for j in range(i + 1, k) if p[i] > p[j]) % 2 == 0
    elems = sorted(p for p in permutations(range(k)) if is_even(p))
    def perm_mat(g):
        return [[1.0 if g[j] == i else 0.0 for j in range(k)] for i in range(k)]
    return build_perm_group(f"A_{k}", elems, perm_mat, [perm_mat])


def make_Q8_as_group():
    # Regular representation of Q_8 as permutations on 8 elements so we reuse engine uniformly,
    # PLUS faithful 2D SU(2) matrix rep.
    q_elems = [(1, 0), (-1, 0), (1, 1), (-1, 1), (1, 2), (-1, 2), (1, 3), (-1, 3)]
    table = {
        (0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3),
        (1, 0): (1, 1), (1, 1): (-1, 0), (1, 2): (1, 3), (1, 3): (-1, 2),
        (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
        (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0),
    }
    def qmul(a, b):
        s, idx = table[(a[1], b[1])]
        return (a[0] * b[0] * s, idx)
    qidx = {g: i for i, g in enumerate(q_elems)}
    perms = [tuple(qidx[qmul(g, x)] for x in q_elems) for g in q_elems]
    def su2_mat(p):
        g = q_elems[p[0]]
        s, idx = g
        if idx == 0:
            m = [[1, 0], [0, 1]]
        elif idx == 1:
            m = [[1j, 0], [0, -1j]]
        elif idx == 2:
            m = [[0, 1], [-1, 0]]
        else:
            m = [[0, 1j], [1j, 0]]
        return [[s * c for c in row] for row in m]
    return build_perm_group("Q_8", perms, su2_mat, [su2_mat])


def make_D4_as_group():
    # Dihedral group D_4 acting on vertices 0..3 of a square
    elems = sorted({
        (0, 1, 2, 3), (1, 2, 3, 0), (2, 3, 0, 1), (3, 0, 1, 2),
        (0, 3, 2, 1), (1, 0, 3, 2), (2, 1, 0, 3), (3, 2, 1, 0),
    })
    def mat4(g):
        return [[1.0 if g[j] == i else 0.0 for j in range(4)] for i in range(4)]
    return build_perm_group("D_4", elems, mat4, [mat4])


def mat_mul(A, B):
    n, m, k = len(A), len(B[0]), len(B)
    return [[sum(A[i][p] * B[p][j] for p in range(k)) for j in range(m)] for i in range(n)]


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def verify_gluing_system_non_surjective():
    """
    Adversarially test the general non-surjective restriction theorem:
      G_S = S_4 (order 24),
      im(rho_+) = A_4 (order 12, index 2),
      im(rho_-) = V_4 (order 4, subset of A_4),
      so G_S^+ * G_S^- = A_4 != S_4!
    Verify brute-force global orbits match |Z_+^S \\ (K_S ∩ G_S^+ G_S^-) / Z_-^S|.
    """
    S4 = make_Sn(4)
    mul, inv, conj = S4["mul"], S4["inv"], S4["conj"]
    def is_even(p):
        return sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0
    GP = [i for i, p in enumerate(S4["elems"]) if is_even(p)]  # A_4
    GM = [i for i, p in enumerate(S4["elems"]) if mul[i][i] == 0 and is_even(p)]  # V_4
    assert len(GP) == 12 and len(GM) == 4

    # Boundary field B_S = [] (K_S = S_4), bulk H_+ = [(0,1)(2,3)] in A_4? Wait:
    # Take H_+ = [(1,2,0,3)] (3-cycle in A_4 -> Z_+ in GP is Z_3 = {e, (012), (021)})
    # Take H_- = [(1,0,3,2)] (in V_4 -> Z_- in GM is V_4 itself since V_4 is abelian!)
    H_p = (S4["idx"][(1, 2, 0, 3)],)
    H_m = (S4["idx"][(1, 0, 3, 2)],)

    # Valid global states (U_p, H_p', U_m, H_m') reachable from (0, H_p, 0, H_m)
    # via (gSp, gbp) in GP x GP and (gSm, gbm) in GM x GM:
    states = set()
    for gSp in GP:
        for gbp in GP:
            Up = mul[gSp][inv[gbp]]
            Hp1 = tuple(conj[gbp][x] for x in H_p)
            for gSm in GM:
                for gbm in GM:
                    Um = mul[gSm][inv[gbm]]
                    Hm1 = tuple(conj[gbm][x] for x in H_m)
                    states.add((Up, Hp1, Um, Hm1))

    # Global gauge group G_glob = { (gS, gbp, gbm) | gS in GP ∩ GM = V_4, gbp in GP, gbm in GM }
    G_S_inter = sorted(set(GP) & set(GM))
    unvisited = set(states)
    orbits = []
    while unvisited:
        seed = next(iter(unvisited))
        Up0, Hp0, Um0, Hm0 = seed
        orb = set()
        for gS in G_S_inter:
            for gbp in GP:
                Up1 = mul[gS][mul[Up0][inv[gbp]]]
                Hp1 = tuple(conj[gbp][x] for x in Hp0)
                for gbm in GM:
                    Um1 = mul[gS][mul[Um0][inv[gbm]]]
                    Hm1 = tuple(conj[gbm][x] for x in Hm0)
                    orb.add((Up1, Hp1, Um1, Hm1))
        orbits.append(orb)
        unvisited -= orb

    # Theoretical formula:
    # K_S = S_4; K_S_real = K_S ∩ (GP^-1 * GM) = A_4 (12 elements, NOT 24!)
    K_S_real = {mul[inv[gp]][gm] for gp in GP for gm in GM}
    assert len(K_S_real) == 12
    Z_p = [z for z in GP if tuple(conj[z][x] for x in H_p) == H_p]
    Z_m = [z for z in GM if tuple(conj[z][x] for x in H_m) == H_m]
    rem = set(K_S_real)
    dcs = []
    while rem:
        k = next(iter(rem))
        dc = {mul[zp][mul[k][zm]] for zp in Z_p for zm in Z_m}
        dcs.append(dc)
        rem -= dc
    assert len(orbits) == len(dcs), f"Mismatch: {len(orbits)} vs {len(dcs)}"
    print(f"[PASS] Non-surjective restriction (GP=A4, GM=V4 <= GS=S4): |orbits|={len(orbits)} == |Z+\\(K_S ∩ G+G-)/Z-|={len(dcs)} (|K_S^real|=12 < |K_S|=24)")


def verify_double_coset_theorem(G, label, H_p_idx, psi_p, H_m_idx, psi_m, B_S_idx, psi_S):
    n, mul, inv, conj, mats = G["n"], G["mul"], G["inv"], G["conj"], G["mats"]
    dim = len(mats[0])

    def act_vec(g, v):
        if v is None:
            return None
        return tuple(round(c.real, 7) + 1j * round(c.imag, 7) for c in mat_vec(mats[g], v))

    Bs_act = [tuple(conj[g][x] for x in B_S_idx) for g in range(n)]
    psiS_act = [act_vec(g, psi_S) for g in range(n)]

    valid = set()
    for gSp in range(n):
        for gSm in range(n):
            if Bs_act[gSp] == Bs_act[gSm] and psiS_act[gSp] == psiS_act[gSm]:
                for gbp in range(n):
                    Up = mul[gSp][inv[gbp]]
                    Hp1 = tuple(conj[gbp][x] for x in H_p_idx)
                    pp1 = act_vec(gbp, psi_p)
                    for gbm in range(n):
                        Um = mul[gSm][inv[gbm]]
                        Hm1 = tuple(conj[gbm][x] for x in H_m_idx)
                        pm1 = act_vec(gbm, psi_m)
                        valid.add((Up, Hp1, pp1, Um, Hm1, pm1, Bs_act[gSp], psiS_act[gSp]))

    unvisited = set(valid)
    orbits = []
    while unvisited:
        seed = next(iter(unvisited))
        Up0, Hp0, pp0, Um0, Hm0, pm0, Bs0, ps0 = seed
        orb = set()
        for gS in range(n):
            Bs1 = tuple(conj[gS][x] for x in Bs0)
            ps1 = act_vec(gS, ps0)
            for gbp in range(n):
                Up1 = mul[gS][mul[Up0][inv[gbp]]]
                Hp1 = tuple(conj[gbp][x] for x in Hp0)
                pp1 = act_vec(gbp, pp0)
                for gbm in range(n):
                    Um1 = mul[gS][mul[Um0][inv[gbm]]]
                    Hm1 = tuple(conj[gbm][x] for x in Hm0)
                    pm1 = act_vec(gbm, pm0)
                    orb.add((Up1, Hp1, pp1, Um1, Hm1, pm1, Bs1, ps1))
        orbits.append(orb)
        unvisited -= orb

    K_S = [k for k in range(n) if Bs_act[k] == B_S_idx and psiS_act[k] == psi_S]
    Z_p = [z for z in K_S if tuple(conj[z][x] for x in H_p_idx) == H_p_idx and act_vec(z, psi_p) == psi_p]
    Z_m = [z for z in K_S if tuple(conj[z][x] for x in H_m_idx) == H_m_idx and act_vec(z, psi_m) == psi_m]

    rem = set(K_S)
    dcs = []
    while rem:
        k = next(iter(rem))
        dc = {mul[zp][mul[k][zm]] for zp in Z_p for zm in Z_m}
        dcs.append(dc)
        rem -= dc

    # Verify Boundary-Stabilizer Triviality Criterion: k gives trivial gluing iff k in Z_p * Z_m
    ZpZm = {mul[zp][zm] for zp in Z_p for zm in Z_m}
    dc_of_id = next(dc for dc in dcs if 0 in dc)
    assert dc_of_id == ZpZm, "Trivial double coset != Z_p * Z_m!"

    assert len(orbits) == len(dcs), f"{label}: |orbits|={len(orbits)} != |DC|={len(dcs)}"
    sizes = sorted(len(dc) for dc in dcs)
    print(f"[PASS] {label}: |orbits|={len(orbits)}, |K_S|={len(K_S)}, |Z+|={len(Z_p)}, |Z-|={len(Z_m)}, dc_sizes={sizes}")
    return sizes


def verify_lie_group_and_jet_cases():
    # 1. SU(2) Pure YM with U(1)_z bulk stabilizers -> double coset sizes & Wilson loop separation
    def su2(theta, nx, ny, nz):
        c, s = math.cos(theta / 2.0), math.sin(theta / 2.0)
        return [[c - 1j * s * nz, -s * ny - 1j * s * nx],
                [s * ny - 1j * s * nx, c + 1j * s * nz]]

    def inv_u(U):
        return [[U[j][i].conjugate() for j in range(len(U))] for i in range(len(U))]

    rng = random.Random(2026)
    hp = su2(0.9, 0.0, 0.0, 1.0)
    hm = su2(1.4, 0.0, 0.0, 1.0)
    # Test 50 random double-coset transformations (z_+ k z_-) preserve Tr(h_+ k h_- k^-1)
    for _ in range(50):
        beta = rng.uniform(0, math.pi)
        k = su2(beta, 0.0, 1.0, 0.0)
        zp = su2(rng.uniform(0, 4 * math.pi), 0.0, 0.0, 1.0)
        zm = su2(rng.uniform(0, 4 * math.pi), 0.0, 0.0, 1.0)
        k2 = mat_mul(zp, mat_mul(k, zm))
        w1 = sum(mat_mul(hp, mat_mul(k, mat_mul(hm, inv_u(k))))[i][i] for i in range(2)).real
        w2 = sum(mat_mul(hp, mat_mul(k2, mat_mul(hm, inv_u(k2))))[i][i] for i in range(2)).real
        assert abs(w1 - w2) < 1e-10
        # Also verify exact analytic formula: 2 cos(a/2)cos(b/2) - 2 sin(a/2)sin(b/2) cos(beta)
        exact = 2.0 * math.cos(0.45) * math.cos(0.7) - 2.0 * math.sin(0.45) * math.sin(0.7) * math.cos(beta)
        assert abs(w1 - exact) < 1e-10
    print("[PASS] SU(2) U(1)_z\\SU(2)/U(1)_z double-coset invariance & exact Wilson loop formula (50 random trials)")

    # 2. SU(2) Pure YM with irreducible bulks -> Ad(SU(2)) = SO(3), center {-I, +I} collapses!
    hp_x = su2(1.1, 1.0, 0.0, 0.0)
    hp_y = su2(1.3, 0.0, 1.0, 0.0)
    hm_x = su2(0.7, 1.0, 0.0, 0.0)
    for _ in range(30):
        k = su2(rng.uniform(0, 2 * math.pi), rng.uniform(-1, 1), rng.uniform(-1, 1), rng.uniform(-1, 1))
        k_neg = [[-c for c in row] for row in k]
        w_pos = sum(mat_mul(hp_x, mat_mul(k, mat_mul(hm_x, inv_u(k))))[i][i] for i in range(2))
        w_neg = sum(mat_mul(hp_x, mat_mul(k_neg, mat_mul(hm_x, inv_u(k_neg))))[i][i] for i in range(2))
        assert abs(w_pos - w_neg) < 1e-12
    print("[PASS] SU(2) center collapse k ~ -k in pure YM (I = SU(2)/Z_2 = SO(3))")

    # 3. Normal-jet sensitivity check on S:
    #    Suppose psi(n, x) = n * chi(x) satisfies psi|_S = 0 at order 0,
    #    while d_n psi|_S = chi(x) != 0! Under g(n, x) = k * exp(n * xi):
    #    (g . psi)(n) = k * (1 + n * xi + ...) * (n * chi) = n * (k * chi) + O(n^2)
    #    So C^1 matching at S forces k * chi = chi (even though psi(0) = 0)!
    #    In SU(2) fundamental rep, chi = (1, 0)^T forces k = I!
    chi = [1.0 + 0j, 0.0j]
    n_eps = 1e-6
    psi_at_n = [n_eps * c for c in chi]
    k_nontriv = su2(0.5, 0.0, 1.0, 0.0)
    diff_dpsi = [(mat_vec(k_nontriv, psi_at_n)[i] - psi_at_n[i]) / n_eps for i in range(2)]
    assert math.sqrt(sum(abs(z) ** 2 for z in diff_dpsi)) > 0.1
    print("[PASS] Boundary normal-jet obstruction: psi|_S=0 with d_n psi|_S != 0 forces k in Stab(d_n psi|_S)")


def main():
    S3 = make_Sn(3)
    Q8 = make_Q8_as_group()
    D4 = make_D4_as_group()
    A4 = make_An(4)

    s3_s = S3["idx"][(1, 0, 2)]
    s3_sr = S3["idx"][(2, 1, 0)]
    s3_r = S3["idx"][(1, 2, 0)]

    # S_3 checks including unequal double-coset strata (2, 4)
    verify_double_coset_theorem(S3, "S3 pure YM irred (I=S3)", (s3_s, s3_sr), None, (s3_s, s3_sr), None, (), None)
    sizes_24 = verify_double_coset_theorem(S3, "S3 Z_2\\S3/Z_2 unequal strata", (s3_s,), None, (s3_s,), None, (), None)
    assert sizes_24 == [2, 4], f"Expected [2, 4], got {sizes_24}"
    verify_double_coset_theorem(S3, "S3 Z_2*Z_3 = S3 collapse", (s3_s,), None, (s3_r,), None, (), None)
    verify_double_coset_theorem(S3, "S3 nonvanishing boundary matter psi=(1,0,0) -> |I|=2", (s3_s, s3_sr), (1.0, 0.0, 0.0), (s3_s, s3_sr), (1.0, 0.0, 0.0), (), (1.0, 0.0, 0.0))

    # Q_8, D_4, A_4
    verify_double_coset_theorem(Q8, "Q8 pure YM irred (I=Q8/Z2=V4)", (2, 4), None, (2, 4), None, (), None)
    verify_double_coset_theorem(Q8, "Q8 YM+matter A=0 psi|_S=0 (I=Q8)", (), (1.0, 0.0), (), (0.0, 1.0), (), None)
    d4_r = D4["idx"][(1, 2, 3, 0)]
    d4_s = D4["idx"][(0, 3, 2, 1)]
    verify_double_coset_theorem(D4, "D4 pure YM irred (I=D4/Z2)", (d4_r, d4_s), None, (d4_r, d4_s), None, (), None)
    a4_1 = A4["idx"][(1, 2, 0, 3)]
    a4_2 = A4["idx"][(1, 0, 3, 2)]
    verify_double_coset_theorem(A4, "A4 pure YM irred (I=A4)", (a4_1, a4_2), None, (a4_1, a4_2), None, (), None)

    verify_gluing_system_non_surjective()
    verify_lie_group_and_jet_cases()
    print("\nALL INDEPENDENT ADVERSARIAL VERIFICATION CHECKS PASSED!")


if __name__ == "__main__":
    main()
