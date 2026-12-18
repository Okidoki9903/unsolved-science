#!/usr/bin/env python3
"""
Exact verification suite for Conjecture 5 (c:so) of FORM-20857:
Semisimple derivation algebras of finite-dimensional evolution algebras.

Pure Python standard library only (exact arithmetic via fractions.Fraction).
"""

from fractions import Fraction
from pathlib import Path
import random
import re
import sys


ZERO = Fraction(0)
ONE = Fraction(1)
TWO = Fraction(2)


def mat_mul(A, B):
    n = len(A)
    m = len(B[0]) if B else 0
    k = len(B)
    return [
        [sum(A[i][t] * B[t][j] for t in range(k)) for j in range(m)]
        for i in range(n)
    ]


def mat_sub(A, B):
    n = len(A)
    m = len(A[0]) if A else 0
    return [[A[i][j] - B[i][j] for j in range(m)] for i in range(n)]


def mat_bracket(A, B):
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def mat_trace(A):
    return sum((A[i][i] for i in range(len(A))), ZERO)


def rref_rank_and_nullspace(rows, ncols):
    """Exact RREF over Q returning (rank, pivot_cols, nullspace_basis)."""
    M = [list(r) for r in rows]
    nrows = len(M)
    pivots = []
    r = 0
    for c in range(ncols):
        if r >= nrows:
            break
        piv = None
        for i in range(r, nrows):
            if M[i][c] != ZERO:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv_p = ONE / M[r][c]
        M[r] = [v * inv_p for v in M[r]]
        for i in range(nrows):
            if i != r and M[i][c] != ZERO:
                factor = M[i][c]
                M[i] = [M[i][j] - factor * M[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1

    pivot_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        vec = [ZERO] * ncols
        vec[fc] = ONE
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -M[row_idx][fc]
        basis.append(vec)
    return len(pivots), pivots, basis


def solve_in_basis(basis_vecs, target_vec):
    """Express target_vec in basis_vecs (list of linearly independent vectors)."""
    if not basis_vecs:
        assert all(v == ZERO for v in target_vec)
        return []
    dim = len(basis_vecs)
    ambient = len(target_vec)
    rows = [[basis_vecs[j][i] for j in range(dim)] + [target_vec[i]] for i in range(ambient)]
    rank, pivots, _ = rref_rank_and_nullspace(rows, dim + 1)
    # Build RREF directly to read off solution
    M = [list(r) for r in rows]
    r = 0
    piv_cols = []
    for c in range(dim):
        if r >= ambient:
            break
        piv = next((i for i in range(r, ambient) if M[i][c] != ZERO), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv_p = ONE / M[r][c]
        M[r] = [v * inv_p for v in M[r]]
        for i in range(ambient):
            if i != r and M[i][c] != ZERO:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(dim + 1)]
        piv_cols.append(c)
        r += 1
    assert len(piv_cols) == dim
    for i in range(dim, ambient):
        assert M[i][dim] == ZERO
    return [M[idx][dim] for idx in range(dim)]


def derivation_basis(omega):
    """
    Compute exact basis of Der(A) for an evolution algebra with structure matrix omega,
    where e_i * e_i = sum_m omega[i][m] e_m and e_i * e_j = 0 (i != j).
    Matrix convention: D(e_j) = sum_i D[i][j] e_i.
    """
    n = len(omega)
    eqs = []
    # Off-diagonal: D(e_i * e_k) = D(0) = 0 => e_i * D(e_k) + e_k * D(e_i) = 0
    # Wait: D(e_k)[i] * e_i^2 + D(e_i)[k] * e_k^2 = 0
    for i in range(n):
        for k in range(i + 1, n):
            for m in range(n):
                row = [ZERO] * (n * n)
                # Unknowns: D[r][c] at index r * n + c
                row[i * n + k] += omega[i][m]
                row[k * n + i] += omega[k][m]
                if any(v != ZERO for v in row):
                    eqs.append(row)
    # Diagonal: D(e_i^2) = 2 e_i * D(e_i) = 2 D[i][i] e_i^2
    # LHS: sum_r omega[i][r] D(e_r) = sum_{r, m} omega[i][r] D[m][r] e_m
    for i in range(n):
        for m in range(n):
            row = [ZERO] * (n * n)
            for r in range(n):
                row[m * n + r] += omega[i][r]
            row[i * n + i] -= TWO * omega[i][m]
            if any(v != ZERO for v in row):
                eqs.append(row)
    _, _, null_vecs = rref_rank_and_nullspace(eqs, n * n)
    mats = [
        [[vec[r * n + c] for c in range(n)] for r in range(n)]
        for vec in null_vecs
    ]
    # Sanity check every derivation equation
    for D in mats:
        for i in range(n):
            for k in range(i + 1, n):
                for m in range(n):
                    assert D[i][k] * omega[i][m] + D[k][i] * omega[k][m] == ZERO
            for m in range(n):
                lhs = sum(omega[i][r] * D[m][r] for r in range(n))
                rhs = TWO * D[i][i] * omega[i][m]
                assert lhs == rhs
    return mats


def lie_structure_analysis(mats):
    """
    Analyze Lie algebra spanned by matrices `mats`:
    - verify closure under Lie bracket
    - compute [L, L] dimension (is_perfect)
    - compute Killing form matrix and its rank (is_semisimple in char 0)
    """
    d = len(mats)
    if d == 0:
        return {"dim": 0, "derived_dim": 0, "killing_rank": 0, "is_semisimple": True, "is_perfect": True}

    flat_basis = [[M[i][j] for i in range(len(M)) for j in range(len(M))] for M in mats]
    ad_mats = [[[ZERO] * d for _ in range(d)] for _ in range(d)]
    bracket_vecs = []

    for a in range(d):
        for b in range(d):
            br = mat_bracket(mats[a], mats[b])
            br_flat = [br[i][j] for i in range(len(br)) for j in range(len(br))]
            coeffs = solve_in_basis(flat_basis, br_flat)
            for c in range(d):
                ad_mats[a][c][b] = coeffs[c]
            bracket_vecs.append(coeffs)

    derived_dim, _, _ = rref_rank_and_nullspace(bracket_vecs, d)

    K_mat = [[ZERO] * d for _ in range(d)]
    for a in range(d):
        for b in range(d):
            K_mat[a][b] = mat_trace(mat_mul(ad_mats[a], ad_mats[b]))

    k_rank, _, _ = rref_rank_and_nullspace(K_mat, d)
    return {
        "dim": d,
        "derived_dim": derived_dim,
        "killing_rank": k_rank,
        "is_semisimple": (k_rank == d),
        "is_perfect": (derived_dim == d),
        "K_mat": K_mat,
    }


def check_abelian_ideal_witness(mats, ideal_mats):
    """Verify `ideal_mats` spans a non-zero abelian ideal of `mats`."""
    assert len(ideal_mats) > 0
    flat_L = [[M[i][j] for i in range(len(M)) for j in range(len(M))] for M in mats]
    flat_I = [[M[i][j] for i in range(len(M)) for j in range(len(M))] for M in ideal_mats]
    rI, _, _ = rref_rank_and_nullspace(flat_I, len(flat_I[0]))
    assert rI > 0
    # Ideal property: [L, I] subset I
    for X in mats:
        for Y in ideal_mats:
            br = mat_bracket(X, Y)
            br_flat = [br[i][j] for i in range(len(br)) for j in range(len(br))]
            solve_in_basis(flat_I, br_flat)  # asserts membership in span(I)
    # Abelian property: [I, I] = 0
    for Y1 in ideal_mats:
        for Y2 in ideal_mats:
            br = mat_bracket(Y1, Y2)
            assert all(v == ZERO for row in br for v in row)
    # Also every Y in ideal_mats must lie in L
    for Y_flat in flat_I:
        solve_in_basis(flat_L, Y_flat)


def ray_block_decomposition(omega):
    """Compute ray equivalence classes, U_r, R_r, U_r^perp, and predicted so_{m_r} dimensions."""
    n = len(omega)
    nondeg = all(any(v != ZERO for v in omega[i]) for i in range(n))
    if not nondeg:
        return {"nondeg": False}

    # Partition by proportionality of omega[i]
    reps = []
    rep_of = {}
    scalar_of = {}
    for i in range(n):
        found = None
        for r in reps:
            # Check if omega[i] = c * omega[r]
            nz_idx = next(m for m in range(n) if omega[r][m] != ZERO)
            c = omega[i][nz_idx] / omega[r][nz_idx]
            if c != ZERO and all(omega[i][m] == c * omega[r][m] for m in range(n)):
                found = (r, c)
                break
        if found is None:
            reps.append(i)
            rep_of[i] = i
            scalar_of[i] = ONE
        else:
            rep_of[i] = found[0]
            scalar_of[i] = found[1]

    blocks = []
    for r in reps:
        indices = [i for i in range(n) if rep_of[i] == r]
        w_dim = len(indices)
        # U_r generators projected onto W_r
        u_vecs = [[omega[a][idx] for idx in indices] for a in reps]
        u_rank, _, _ = rref_rank_and_nullspace(u_vecs, w_dim)
        # U_r^perp w.r.t. b_r(x, y) = sum c_i x_i y_i
        perp_eqs = [[scalar_of[indices[t]] * vec[t] for t in range(w_dim)] for vec in u_vecs]
        _, _, u_perp_basis = rref_rank_and_nullspace(perp_eqs, w_dim)
        # Radical R_r = U_r cap U_r^perp: equations u_vec * b_r(u_a) = 0 restricted to span(U_r)
        # Equivalently rank of Gram matrix G_{ab} = b_r(u_a, u_b)
        gram = [
            [
                sum(scalar_of[indices[t]] * u_vecs[a][t] * u_vecs[b][t] for t in range(w_dim))
                for b in range(len(reps))
            ]
            for a in range(len(reps))
        ]
        gram_rank, _, _ = rref_rank_and_nullspace(gram, len(reps))
        rad_dim = u_rank - gram_rank
        blocks.append({
            "rep": r,
            "indices": indices,
            "w_dim": w_dim,
            "u_dim": u_rank,
            "u_perp_dim": len(u_perp_basis),
            "rad_dim": rad_dim,
        })
    return {"nondeg": True, "blocks": blocks}


def test_degenerate_cases():
    print("[1/4] Testing degenerate evolution algebras (Ann(A) != 0)...")
    # Explicit Case A: dim 3, e_0^2 = e_1, e_1^2 = 0, e_2^2 = e_1 -> A^2 + Ann = span(e_1) != A
    omega_A = [
        [ZERO, ONE, ZERO],
        [ZERO, ZERO, ZERO],
        [ZERO, ONE, ZERO],
    ]
    mats_A = derivation_basis(omega_A)
    info_A = lie_structure_analysis(mats_A)
    assert not info_A["is_semisimple"] and info_A["dim"] > 0

    # Explicit Case B: dim 3, A = A^2 + Ann(A), e_0^2 = e_0, e_1^2 = e_1, e_2^2 = 0
    omega_B = [
        [ONE, ZERO, ZERO],
        [ZERO, ONE, ZERO],
        [ZERO, ZERO, ZERO],
    ]
    mats_B = derivation_basis(omega_B)
    info_B = lie_structure_analysis(mats_B)
    # Central projection onto Ann(A) = span(e_2) is an abelian ideal!
    pi_Z = [
        [ZERO, ZERO, ZERO],
        [ZERO, ZERO, ZERO],
        [ZERO, ZERO, ONE],
    ]
    check_abelian_ideal_witness(mats_B, [pi_Z])
    assert not info_B["is_semisimple"]

    # Randomized degenerate trials across dims 2..6
    rng = random.Random(20261203)
    for trial in range(40):
        n = rng.randint(2, 6)
        zero_row = rng.randrange(n)
        omega = [
            [Fraction(rng.randint(-2, 2)) for _ in range(n)] if i != zero_row else [ZERO] * n
            for i in range(n)
        ]
        # Ensure at least one other row could also be 0 or random
        mats = derivation_basis(omega)
        info = lie_structure_analysis(mats)
        assert info["dim"] >= 1, f"Trial {trial}: expected dim Der(A) >= 1 when Ann(A) != 0"
        assert not info["is_semisimple"], f"Trial {trial}: degenerate algebra had semisimple Der(A)!"
    print("  Passed: all 42 degenerate cases have non-zero Der(A) and degenerate Killing form.")


def test_coupled_semisimple_blocks():
    print("[2/4] Testing coupled multi-block semisimple examples (so_3 + so_4, so_5)...")
    # Example 2a: dim 9, coupled 2-block algebra realizing Der(A) ~= so_3 (+) so_4 (dim 9)
    # Block 1: indices 0,1,2,3 with e_i^2 = v1 = e_0 + e_4
    # Block 2: indices 4,5,6,7,8 with e_j^2 = v2 = e_0 + 2*e_4
    # Notice v1, v2 are linearly independent and couple BOTH blocks!
    v1 = [ONE, ZERO, ZERO, ZERO, ONE, ZERO, ZERO, ZERO, ZERO]
    v2 = [ONE, ZERO, ZERO, ZERO, TWO, ZERO, ZERO, ZERO, ZERO]
    omega_3_4 = [list(v1) for _ in range(4)] + [list(v2) for _ in range(5)]

    mats = derivation_basis(omega_3_4)
    info = lie_structure_analysis(mats)
    decomp = ray_block_decomposition(omega_3_4)
    assert decomp["nondeg"]
    assert len(decomp["blocks"]) == 2
    assert [b["u_perp_dim"] for b in decomp["blocks"]] == [3, 4]
    assert all(b["rad_dim"] == 0 for b in decomp["blocks"])
    assert info["dim"] == 3 + 6  # dim so_3 + dim so_4 = 9
    assert info["is_semisimple"] and info["is_perfect"]
    assert info["killing_rank"] == 9

    # Example 2b: dim 8 realizing so_5 (dim 10), where Block 2 is 2-dim with U_2 = W_2 (so m_2 = 0 -> inactive!)
    # Block 1: indices 0..5, e_i^2 = e_0 + e_6
    # Block 2: index 6 has e_6^2 = e_6 + e_7, index 7 has e_7^2 = 2*(e_6 + e_7)? No, for U_2 = W_2 we need a 3rd block or 2 vectors in W_2:
    # Let Block 1 = 0..5 (e_i^2 = e_0 + e_6), Block 2 = {6,7} with e_6^2 = e_6, e_7^2 = e_7 (2 singleton blocks -> m = 0 each!)
    # Or Block 2 = {6,7} with e_6^2 = e_7^2 = e_6 + e_7 AND Block 3 = {8} with e_8^2 = e_0 + e_6 - e_7!
    w1 = [ONE, ZERO, ZERO, ZERO, ZERO, ZERO, ONE, ZERO, ZERO]   # block 1 (size 6): pi_W1=e0, pi_W2=e6
    w2 = [ZERO, ZERO, ZERO, ZERO, ZERO, ZERO, ONE, ONE, ZERO]   # block 2 (size 2): pi_W2=e6+e7
    w3 = [ONE, ZERO, ZERO, ZERO, ZERO, ZERO, ONE, -ONE, ZERO]  # block 3 (size 1): pi_W2=e6-e7 => U_2=W_2!
    omega_so5 = [list(w1) for _ in range(6)] + [list(w2) for _ in range(2)] + [list(w3)]
    mats_5 = derivation_basis(omega_so5)
    info_5 = lie_structure_analysis(mats_5)
    decomp_5 = ray_block_decomposition(omega_so5)
    m_list = [b["u_perp_dim"] for b in decomp_5["blocks"]]
    assert m_list == [5, 0, 1]  # dim 0 block (so_0 = 0) and dim 1 block (so_1 = 0) are both inactive!
    assert info_5["dim"] == 10  # dim so_5 = 10
    assert info_5["is_semisimple"] and info_5["is_perfect"]
    assert info_5["killing_rank"] == 10
    print("  Passed: coupled dim-9 (so_3 + so_4, dim 9) and dim-9 (so_5, dim 10, inactive blocks dropped).")


def test_obstructions():
    print("[3/4] Testing exact so_2, isotropic-U_r radical, and scalar-coupling obstructions...")
    # 3a: so_2 obstruction (dim 3, e_0^2 = e_1^2 = e_2^2 = e_0 => m_r = 2, so_2 is 1-dim abelian)
    omega_so2 = [[ONE, ZERO, ZERO] for _ in range(3)]
    mats_so2 = derivation_basis(omega_so2)
    info_so2 = lie_structure_analysis(mats_so2)
    assert info_so2["dim"] == 1 and info_so2["derived_dim"] == 0
    assert not info_so2["is_semisimple"]

    # 3b: Isotropic U_r obstruction (dim 4):
    # c_0 = 1, c_1 = -1, c_2 = 1, c_3 = 1, u = e_0 + e_1 has b_r(u, u) = 1 - 1 = 0!
    v_iso = [ONE, ONE, ZERO, ZERO]
    omega_iso = [
        list(v_iso),
        [-x for x in v_iso],
        list(v_iso),
        list(v_iso),
    ]
    mats_iso = derivation_basis(omega_iso)
    info_iso = lie_structure_analysis(mats_iso)
    decomp_iso = ray_block_decomposition(omega_iso)
    assert decomp_iso["blocks"][0]["rad_dim"] == 1
    assert info_iso["dim"] == 4  # 3-dim g_r + 1-dim lambda scaling along isotropic u!
    assert not info_iso["is_semisimple"] and not info_iso["is_perfect"]
    assert info_iso["killing_rank"] < info_iso["dim"]
    # Explicit nilpotent abelian ideal witness: rank-2 skew operators (e_0+e_1) ^ e_2 and (e_0+e_1) ^ e_3
    # Actually let's check both generate an abelian ideal!
    r0 = [ONE, ONE, ZERO, ZERO]
    c = [ONE, -ONE, ONE, ONE]
    n_basis = []
    for k_vec in ([ZERO, ZERO, ONE, ZERO], [ZERO, ZERO, ZERO, ONE]):
        T = [[(r0[i] * k_vec[j] - k_vec[i] * r0[j]) * c[j] for j in range(4)] for i in range(4)]
        n_basis.append(T)
    check_abelian_ideal_witness(mats_iso, n_basis)

    # 3c: 2-cycle non-diagonal algebra: e_0^2 = e_1, e_1^2 = e_0 -> Der(A) = 0 (empty direct sum)
    omega_cyc = [[ZERO, ONE], [ONE, ZERO]]
    mats_cyc = derivation_basis(omega_cyc)
    info_cyc = lie_structure_analysis(mats_cyc)
    assert info_cyc["dim"] == 0 and info_cyc["is_semisimple"]

    # 3d: 25 random non-degenerate evolution algebras across dims 1..5:
    # Verify Killing form non-degeneracy agrees with (every block has rad_dim == 0, u_perp_dim != 2, and [L,L]==L)
    rng = random.Random(777)
    for _ in range(25):
        n = rng.randint(1, 5)
        omega = []
        for _i in range(n):
            row = [Fraction(rng.randint(-1, 1)) for _ in range(n)]
            if all(v == ZERO for v in row):
                row[0] = ONE
            omega.append(row)
        mats_r = derivation_basis(omega)
        info_r = lie_structure_analysis(mats_r)
        decomp_r = ray_block_decomposition(omega)
        if info_r["is_semisimple"]:
            assert info_r["is_perfect"]
            assert all(b["rad_dim"] == 0 and b["u_perp_dim"] != 2 for b in decomp_r["blocks"])
            expected_dim = sum(b["u_perp_dim"] * (b["u_perp_dim"] - 1) // 2 for b in decomp_r["blocks"])
            assert info_r["dim"] == expected_dim
    print("  Passed: so_2, isotropic-U_r (2-dim abelian nilpotent ideal), 2-cycle, and 25 random trials.")


def test_hygiene():
    print("[4/4] Checking Lean formalization & deliverables hygiene...")
    base = Path(__file__).resolve().parent
    lean_file = base / "SemisimpleDerEvolution.lean"
    assert lean_file.exists(), "SemisimpleDerEvolution.lean not found"
    lean_text = lean_file.read_text(encoding="utf-8")

    # Zero banned substrings anywhere in Lean file
    banned = ["so" + "rry", "ad" + "mit", "native" + "_decide", "implemented" + "_by"]
    for word in banned:
        assert word not in lean_text, f"Banned substring '{word}' found in SemisimpleDerEvolution.lean!"
    assert not re.search(r"^axiom\s", lean_text, flags=re.MULTILINE), "Custom axiom found in Lean file!"
    assert "import " not in lean_text, "External import found in standalone Lean file!"
    assert "#print axioms conjecture5_semisimple_derivation_algebra" in lean_text
    assert "#print axioms conjecture5_from_no_abelian_ideal_and_perfect" in lean_text

    # Zero Windows user paths in deliverables
    win_drive = chr(67) + ":" + chr(92)
    win_users = "Users" + chr(92)
    for fname in ["SemisimpleDerEvolution.lean", "verify_all.py", "REPORT.md"]:
        fpath = base / fname
        if fpath.exists():
            txt = fpath.read_text(encoding="utf-8")
            assert win_drive not in txt and win_users not in txt, f"Windows user path found in {fname}"

    lines = lean_text.splitlines()
    print(f"  Passed: SemisimpleDerEvolution.lean ({len(lines)} lines) is clean, zero imports, zero banned tokens.")


def main():
    test_degenerate_cases()
    test_coupled_semisimple_blocks()
    test_obstructions()
    test_hygiene()
    print("ALL VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
