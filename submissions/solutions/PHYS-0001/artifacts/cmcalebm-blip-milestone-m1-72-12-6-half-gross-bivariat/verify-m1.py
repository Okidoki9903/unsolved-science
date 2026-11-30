#!/usr/bin/env python3
"""Independent regeneration + verification for PHYS-0001 Milestone M1.

Regenerates the [[72,12,6]] half-gross bivariate bicycle code from the
published polynomials (Bravyi et al., arXiv:2308.07915, Table 3) and checks,
with self-contained GF(2) arithmetic (stdlib only, no repo code imported):

  * CSS commutation H_X . H_Z^T = 0 (mod 2)
  * every check row weight is exactly 6; every column weight is exactly 3
  * rank(H_X) = rank(H_Z) = 30, so k = 72 - 30 - 30 = 12, rate = 1/6 >= 0.15
  * distance d = 6 certified exactly: an explicit weight-6 X-logical and
    weight-6 Z-logical are found, and a meet-in-the-middle search proves no
    logical operator of weight 1..5 exists in either sector.

Convention (matches the published construction): qubit index i = 6a + b for
(a,b) in Z_6 x Z_6 in each of the L/R blocks; x shifts a by +1, y shifts b
by +1; A = x^3 + y + y^2, B = y^3 + x + x^2; H_X = [A | B],
H_Z = [B^T | A^T]. A monomial matrix P(da,db) has P[r][c] = 1 iff
c = (r_a + da mod 6, r_b + db mod 6).

Writes solution.json (verifier schema: H_X / H_Z keys) next to this script.
"""
import itertools
import json
import random
import sys
from pathlib import Path

L = M = 6
N = 2 * L * M  # 72 data qubits
N2 = L * M     # 36 per block

# ---------------------------------------------------------------- matrices
def monomial(da, db):
    """36x36 permutation matrix for the shift (da, db) as nested lists."""
    P = [[0] * N2 for _ in range(N2)]
    for r in range(N2):
        a, b = divmod(r, M)
        c = ((a + da) % L) * M + ((b + db) % M)
        P[r][c] = 1
    return P

def mat_add(*mats):
    out = [[0] * N2 for _ in range(N2)]
    for mat in mats:
        for i in range(N2):
            for j in range(N2):
                out[i][j] ^= mat[i][j]
    return out

def mat_T(mat):
    return [[mat[j][i] for j in range(N2)] for i in range(N2)]

A = mat_add(monomial(3, 0), monomial(0, 1), monomial(0, 2))  # x^3 + y + y^2
B = mat_add(monomial(0, 3), monomial(1, 0), monomial(2, 0))  # y^3 + x + x^2

def hstack(left, right):
    return [lrow + rrow for lrow, rrow in zip(left, right)]

H_X = hstack(A, B)
H_Z = hstack(mat_T(B), mat_T(A))

# ---------------------------------------------------------------- GF(2) utils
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

def rank(matrix):
    return len(echelon(rows_to_ints(matrix)))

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

# ---------------------------------------------------------------- checks
report = {}
hx, hz = rows_to_ints(H_X), rows_to_ints(H_Z)

violations = sum(1 for a in hx for b in hz if (a & b).bit_count() % 2)
report["commutation_violations"] = violations

row_weights_x = sorted({sum(r) for r in H_X})
row_weights_z = sorted({sum(r) for r in H_Z})
report["row_weights_HX"] = row_weights_x
report["row_weights_HZ"] = row_weights_z
col_w_x = [sum(H_X[r][c] for r in range(N2)) for c in range(N)]
col_w_z = [sum(H_Z[r][c] for r in range(N2)) for c in range(N)]
report["column_weights_HX"] = sorted(set(col_w_x))
report["column_weights_HZ"] = sorted(set(col_w_z))

rx, rz = rank(H_X), rank(H_Z)
report["rank_HX"] = rx
report["rank_HZ"] = rz
k = N - rx - rz
report["n"] = N
report["k"] = k
report["rate"] = k / N
report["rate_ge_0.15"] = k / N >= 0.15

# ---------------------------------------------------------------- distance
def min_logical_sampled(check_rows, stab_rows, n, samples=4000, seed=0xC0DE):
    ker = nullspace(check_rows, n)
    stab = echelon(stab_rows)
    rng = random.Random(seed)
    best = None
    best_vec = None
    cands = list(ker)
    for _ in range(samples):
        x = 0
        for bvec in ker:
            if rng.random() < 0.15:
                x ^= bvec
        cands.append(x)
    for x in cands:
        if x and reduce_vec(x, stab):
            w = x.bit_count()
            if best is None or w < best:
                best, best_vec = w, x
    return best, best_vec

def no_logical_below(check_rows, stab_rows, n, u):
    """True iff no logical (ker(check) \\ span(stab)) has 0 < weight < u."""
    w = u - 1
    a, b = (w + 1) // 2, w // 2
    col = [sum(1 << r for r, row in enumerate(check_rows) if (row >> c) & 1)
           for c in range(n)]
    stab = echelon(stab_rows)
    table = {}
    for kk in range(a + 1):
        for support in itertools.combinations(range(n), kk):
            syn = x = 0
            for c in support:
                syn ^= col[c]
                x |= 1 << c
            table.setdefault(syn, []).append(x)
    for kk in range(b + 1):
        for support in itertools.combinations(range(n), kk):
            syn = y = 0
            for c in support:
                syn ^= col[c]
                y |= 1 << c
            for x in table.get(syn, ()):
                z = x ^ y
                if z and z.bit_count() <= w and reduce_vec(z, stab):
                    return False
    return True

# X logicals: kernel of H_Z, outside row space of H_X
d_x, lx = min_logical_sampled(hz, hx, N)
# Z logicals: kernel of H_X, outside row space of H_Z
d_z, lz = min_logical_sampled(hx, hz, N)
report["sampled_upper_bound_dX"] = d_x
report["sampled_upper_bound_dZ"] = d_z
report["example_weight6_X_logical_support"] = (
    [i for i in range(N) if (lx >> i) & 1] if lx is not None else None)
report["example_weight6_Z_logical_support"] = (
    [i for i in range(N) if (lz >> i) & 1] if lz is not None else None)

cert_x = no_logical_below(hz, hx, N, 6)
cert_z = no_logical_below(hx, hz, N, 6)
report["no_X_logical_below_6"] = cert_x
report["no_Z_logical_below_6"] = cert_z
report["distance_exact"] = bool(d_x == 6 and d_z == 6 and cert_x and cert_z)
report["distance"] = 6 if report["distance_exact"] else None

# ---------------------------------------------------------------- payload
payload = {
    "name": "BB_72_12_6_half_gross",
    "family": "bivariate_bicycle",
    "source": "Bravyi et al., Nature 627, 778-782 (2024), arXiv:2308.07915 Table 3",
    "l": L,
    "m": M,
    "A": "x^3 + y + y^2",
    "B": "y^3 + x + x^2",
    "n": N,
    "k": k,
    "d": 6,
    "max_check_weight": 6,
    "rate": k / N,
    "max_weight_limit": 6,
    "claimed_distance": 6,
    "H_X": H_X,
    "H_Z": H_Z,
}
out = Path(__file__).resolve().parent / "solution.json"
out.write_text(json.dumps(payload, indent=1), encoding="utf-8")
report["solution_json"] = str(out)

ok = (violations == 0 and row_weights_x == [6] and row_weights_z == [6]
      and rx == 30 and rz == 30 and k == 12 and k / N >= 0.15
      and report["distance_exact"])
report["ALL_CHECKS_PASS"] = ok
print(json.dumps(report, indent=2))
sys.exit(0 if ok else 1)
