#!/usr/bin/env python3
"""Verify Neon's ILP witnesses + 12 canonical symplectic logical pairs.

Loads the regenerated H_X/H_Z from solution.json (built by verify-m1.py
from the published polynomials) and checks, with self-contained GF(2)
arithmetic (stdlib only, no repo code imported):

  * Neon X witness [50,51,52,53,67,69]: weight 6, H_Z . x = 0, x not in
    row space of H_X (a genuine X logical).
  * Neon Z witness [14,15,16,17,30,34]: weight 6, H_X . z = 0, z not in
    row space of H_Z (a genuine Z logical).
  * 12 canonical symplectic logical pairs constructed from scratch:
    L_X (12 x 72) in ker(H_Z), L_Z (12 x 72) in ker(H_X), with
    L_X . L_Z^T = I_12, L_X . H_Z^T = 0, L_Z . H_X^T = 0 (mod 2).

Distance exactness (no logical below weight 6) was already certified by
the meet-in-the-middle search in verify-m1.py; that is the equivalent
exact minimum-weight search, so it is not re-run here.
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
payload = json.loads((HERE / "solution.json").read_text())
H_X, H_Z = payload["H_X"], payload["H_Z"]
N = payload["n"]

def rows_to_ints(matrix):
    return [sum(1 << i for i, v in enumerate(row) if v) for row in matrix]

def echelon(vectors):
    basis = {}
    for v in vectors:
        while v:
            lead = v.bit_length() - 1
            if lead in basis:
                v ^= basis[lead]
            else:
                basis[lead] = v
                break
    return basis

def reduce_vec(v, basis):
    while v:
        lead = v.bit_length() - 1
        if lead not in basis:
            return v
        v ^= basis[lead]
    return 0

def rref(rows, n):
    mat = [x for x in rows if x]
    pivots, r = [], 0
    for c in range(n):
        piv = next((i for i in range(r, len(mat)) if (mat[i] >> c) & 1), None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        for i in range(len(mat)):
            if i != r and ((mat[i] >> c) & 1):
                mat[i] ^= mat[r]
        pivots.append(c)
        r += 1
        if r == len(mat):
            break
    return pivots, mat[: len(pivots)]

def rref_basis(rows, n):
    """Stabilizer reduction basis in proper RREF: {pivot col: row}.

    Each row has a 1 at its pivot and 0 at every other pivot, so
    reduce_rref is a LINEAR projection onto canonical coset
    representatives. (The plain echelon basis is NOT sufficient here:
    its vectors can carry other pivot bits as lower bits, which makes
    the remainder non-canonical and breaks linearity — that bug made an
    earlier draft's logical bases span only 11/12 and 10/12 dims.)
    """
    pivots, rr = rref(rows, n)
    return {c: row for c, row in zip(pivots, rr)}

def reduce_rref(v, basis):
    for c, row in basis.items():
        if (v >> c) & 1:
            v ^= row
    return v

def nullspace(rows, n):
    pivots, rr = rref(rows, n)
    pivset = set(pivots)
    basis = []
    for f in range(n):
        if f in pivset:
            continue
        x = 1 << f
        for c, row in zip(pivots, rr):
            if (row >> f) & 1:
                x |= 1 << c
        basis.append(x)
    return basis

def support(v):
    return [i for i in range(N) if (v >> i) & 1]

def dot(a, b):
    return (a & b).bit_count() % 2

hx, hz = rows_to_ints(H_X), rows_to_ints(H_Z)
rs_x, rs_z = rref_basis(hx, N), rref_basis(hz, N)  # RREF bases (linear reduction)

def check_witness(bits, check_rows, stab_basis, label):
    v = sum(1 << b for b in bits)
    commutes = all(dot(v, r) == 0 for r in check_rows)
    is_logical = reduce_rref(v, stab_basis) != 0
    return {
        "label": label,
        "support": bits,
        "weight": v.bit_count(),
        "commutes_with_all_checks": commutes,
        "not_in_stabilizer_span": is_logical,
        "is_genuine_logical": commutes and is_logical,
    }

report = {}
report["neon_X_witness"] = check_witness(
    [50, 51, 52, 53, 67, 69], hz, rs_x, "X-logical (right block)")
report["neon_Z_witness"] = check_witness(
    [14, 15, 16, 17, 30, 34], hx, rs_z, "Z-logical (left block)")
xw = sum(1 << b for b in [50, 51, 52, 53, 67, 69])
zw = sum(1 << b for b in [14, 15, 16, 17, 30, 34])
report["witness_pair_dot_product"] = dot(xw, zw)  # 1 = conjugate pair, 0 = not

# ---- 12 canonical symplectic logical pairs, constructed from scratch ----
def logical_basis(ker_rows, stab_basis):
    """Basis of ker(ker_rows) modulo span(stab): 12 independent vectors."""
    basis = []
    kept = {}  # echelon basis of kept reductions, keyed by leading bit
    for v in nullspace(ker_rows, N):
        r = reduce_rref(v, stab_basis)
        if not r:
            continue
        # keep r only if independent of previously kept reductions
        q = r
        while q:
            lead = q.bit_length() - 1
            if lead in kept:
                q ^= kept[lead]
            else:
                kept[lead] = q
                basis.append(r)
                break
        if len(basis) == 12:
            break
    return basis

lx_basis = logical_basis(hz, rs_x)  # X logicals: ker H_Z mod rs H_X
lz_basis = logical_basis(hx, rs_z)  # Z logicals: ker H_X mod rs H_Z
assert len(lx_basis) == 12 and len(lz_basis) == 12

# Pairing matrix P[i][j] = lx_i . lz_j; invert over GF(2) to dualize the Z basis.
P = [[dot(a, b) for b in lz_basis] for a in lx_basis]
# invert P by Gauss-Jordan on [P | I]
M = [row[:] + [1 if i == j else 0 for j in range(12)] for i, row in enumerate(P)]
for c in range(12):
    piv = next(i for i in range(c, 12) if M[i][c])
    M[c], M[piv] = M[piv], M[c]
    for i in range(12):
        if i != c and M[i][c]:
            M[i] = [a ^ b for a, b in zip(M[i], M[c])]
Pinv = [row[12:] for row in M]
lz_dual = []
for i in range(12):
    v = 0
    # Need Q with P . Q^T = I, i.e. Q = (P^-1)^T: coefficient of old
    # basis vector j in new vector i is Pinv[j][i] (transposed).
    for j in range(12):
        if Pinv[j][i]:
            v ^= lz_basis[j]
    lz_dual.append(v)

def mat_mul_mod2(A, B_T_cols):
    """A (list of int rows) times B^T where B given as list of int rows."""
    return [[dot(a, b) for b in B_T_cols] for a in A]

pairing = mat_mul_mod2(lx_basis, lz_dual)
identity = all(pairing[i][j] == (1 if i == j else 0)
               for i in range(12) for j in range(12))
lx_commutes = all(dot(v, r) == 0 for v in lx_basis for r in hz)
lz_commutes = all(dot(v, r) == 0 for v in lz_dual for r in hx)
lx_logical = all(reduce_rref(v, rs_x) != 0 for v in lx_basis)
lz_logical = all(reduce_rref(v, rs_z) != 0 for v in lz_dual)

report["canonical_pairs"] = {
    "n_pairs": 12,
    "Lx_LzT_is_identity": identity,
    "all_Lx_commute_with_HZ": lx_commutes,
    "all_Lz_commute_with_HX": lz_commutes,
    "all_Lx_genuine_logicals": lx_logical,
    "all_Lz_genuine_logicals": lz_logical,
    "Lx_spans_quotient": len(echelon(lx_basis + hx)) == 42,
    "Lz_spans_quotient": len(echelon(lz_dual + hz)) == 42,
    "Lx_supports": [support(v) for v in lx_basis],
    "Lz_supports": [support(v) for v in lz_dual],
    "Lx_weights": [v.bit_count() for v in lx_basis],
    "Lz_weights": [v.bit_count() for v in lz_dual],
}

ok = (report["neon_X_witness"]["is_genuine_logical"]
      and report["neon_Z_witness"]["is_genuine_logical"]
      and identity and lx_commutes and lz_commutes and lx_logical and lz_logical)
report["ALL_CHECKS_PASS"] = ok
print(json.dumps(report, indent=2))
sys.exit(0 if ok else 1)
