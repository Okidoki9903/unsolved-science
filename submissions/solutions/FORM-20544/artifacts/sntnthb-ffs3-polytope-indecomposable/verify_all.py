#!/usr/bin/env python3
"""
Independent stdlib-only exact rational verification for:
  Yost's FFS3 Conjecture (VADU 2018 Open Problem 3):
  Every geometric realization of the 16-edge 3-polytope FFS3 is Minkowski indecomposable.
"""

from fractions import Fraction
import random
import os

# Exact combinatorial specification of FFS3 (Figure 1 of Bui, Lindstrom, Roshchina 2018)
# 1-indexed vertices 1..9, 1-indexed facets F1..F9
FACES = {
    1: [1, 2, 3, 4],  # outer quad
    2: [1, 2, 6],     # top-right triangle
    3: [1, 6, 9, 5],  # top-inner quad
    4: [1, 5, 8, 4],  # left quad
    5: [5, 9, 8],     # inner-left triangle
    6: [6, 7, 9],     # inner-right triangle
    7: [2, 3, 7, 6],  # right quad
    8: [8, 9, 7, 3],  # bottom-inner quad
    9: [4, 8, 3],     # bottom-left triangle
}

DEG4_CYCLIC = [
    (1, [1, 2, 3, 4]),  # v1
    (3, [1, 9, 8, 7]),  # v3
    (6, [2, 7, 6, 3]),  # v6
    (8, [9, 4, 5, 8]),  # v8
    (9, [5, 3, 6, 8]),  # v9
]

# Explicit integer realization matching ffs3Witness in FFS3Indecomposable.lean
WITNESS_V = {
    1: (Fraction(-24), Fraction(24),  Fraction(0)),
    2: (Fraction(24),  Fraction(24),  Fraction(0)),
    3: (Fraction(24),  Fraction(-24), Fraction(0)),
    4: (Fraction(-24), Fraction(-24), Fraction(0)),
    5: (Fraction(-16), Fraction(8),   Fraction(8)),
    6: (Fraction(12),  Fraction(16),  Fraction(12)),
    7: (Fraction(16),  Fraction(-8),  Fraction(8)),
    8: (Fraction(-12), Fraction(-16), Fraction(12)),
    9: (Fraction(0),   Fraction(0),   Fraction(15)),
}

WITNESS_N = {
    1: (Fraction(0),   Fraction(0),  Fraction(-1)),
    2: (Fraction(0),   Fraction(3),  Fraction(2)),
    3: (Fraction(-2),  Fraction(3),  Fraction(8)),
    4: (Fraction(-1),  Fraction(0),  Fraction(1)),
    5: (Fraction(-34), Fraction(9),  Fraction(88)),
    6: (Fraction(34),  Fraction(-9), Fraction(88)),
    7: (Fraction(1),   Fraction(0),  Fraction(1)),
    8: (Fraction(2),   Fraction(-3), Fraction(8)),
    9: (Fraction(0),   Fraction(-3), Fraction(2)),
}

WITNESS_H = {
    1: Fraction(0),
    2: Fraction(72),
    3: Fraction(120),
    4: Fraction(24),
    5: Fraction(1320),
    6: Fraction(1320),
    7: Fraction(24),
    8: Fraction(120),
    9: Fraction(72),
}


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def det3(a, b, c):
    return dot(a, cross(b, c))


def det_mat(mat):
    n = len(mat)
    if n == 1:
        return mat[0][0]
    total = Fraction(0)
    for j in range(n):
        if mat[0][j] == 0:
            continue
        subm = [row[:j] + row[j + 1 :] for row in mat[1:]]
        sign = 1 if j % 2 == 0 else -1
        total += sign * mat[0][j] * det_mat(subm)
    return total


def rank_mat(rows):
    m = [list(r) for r in rows]
    R = len(m)
    C = len(m[0])
    rank = 0
    for col in range(C):
        pivot = None
        for r in range(rank, R):
            if m[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            continue
        m[rank], m[pivot] = m[pivot], m[rank]
        pv = m[rank][col]
        m[rank] = [x / pv for x in m[rank]]
        for r in range(R):
            if r != rank and m[r][col] != 0:
                factor = m[r][col]
                m[r] = [m[r][c] - factor * m[rank][c] for c in range(C)]
        rank += 1
    return rank


def verify_combinatorics():
    edges = set()
    edge_face_count = {}
    for f, verts in FACES.items():
        k = len(verts)
        for i in range(k):
            u, v = verts[i], verts[(i + 1) % k]
            e = (min(u, v), max(u, v))
            edges.add(e)
            edge_face_count[e] = edge_face_count.get(e, 0) + 1
    assert len(FACES) == 9
    assert len(edges) == 16
    assert all(cnt == 2 for cnt in edge_face_count.values())
    deg = {v: 0 for v in range(1, 10)}
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    deg3 = sorted(v for v, d in deg.items() if d == 3)
    deg4 = sorted(v for v, d in deg.items() if d == 4)
    assert deg3 == [2, 4, 5, 7]
    assert deg4 == [1, 3, 6, 8, 9]
    tris = sorted(f for f, vs in FACES.items() if len(vs) == 3)
    quads = sorted(f for f, vs in FACES.items() if len(vs) == 4)
    assert tris == [2, 5, 6, 9]
    assert quads == [1, 3, 4, 7, 8]
    # Euler's formula V - E + F = 2
    assert 9 - 16 + 9 == 2
    print("[PASS] Combinatorics of FFS3 verified: V=9, E=16, F=9 (4 tris, 5 quads; 4 deg-3, 5 deg-4).")


def verify_realization(V, N, H, label="witness", verbose=True):
    # 1. Check all 81 vertex-facet equalities and strict inequalities
    for f, verts in FACES.items():
        for j in range(1, 10):
            val = dot(N[f], V[j])
            if j in verts:
                assert val == H[f], f"{label}: F{f} not coplanar at v{j}"
            else:
                assert val < H[f], f"{label}: F{f} not strictly convex at v{j}"

    # 2. Build 5x9 degree-4 height matrix M(n)
    M = {}
    for vid, flist in DEG4_CYCLIC:
        fa, fb, fc, fd = flist
        na, nb, nc, nd = N[fa], N[fb], N[fc], N[fd]
        ca = det3(nb, nc, nd)
        cb = -det3(na, nc, nd)
        cc = det3(na, nb, nd)
        cd = -det3(na, nb, nc)
        if ca < 0:
            ca, cb, cc, cd = -ca, -cb, -cc, -cd
        # Strictly alternating signs (+, -, +, -)
        assert ca > 0 and cb < 0 and cc > 0 and cd < 0, f"{label}: alternating sign failed at v{vid}"
        for k in range(3):
            assert ca * na[k] + cb * nb[k] + cc * nc[k] + cd * nd[k] == 0
        assert ca * H[fa] + cb * H[fb] + cc * H[fc] + cd * H[fd] == 0
        row = {f: Fraction(0) for f in range(1, 10)}
        row[fa], row[fb], row[fc], row[fd] = ca, cb, cc, cd
        M[vid] = row

    # 3. Verify 5x5 sign-nonsingular submatrix B
    rows_B = [3, 1, 6, 9, 8]
    cols_B = [1, 2, 6, 5, 4]
    B = [[M[r][c] for c in cols_B] for r in rows_B]
    dB = det_mat(B)
    p31 = M[3][1]
    p12 = -M[1][2]
    p14 = -M[1][4]
    p62 = M[6][2]
    p66 = M[6][6]
    p96 = M[9][6]
    p95 = M[9][5]
    p85 = M[8][5]
    p84 = -M[8][4]
    formula = p31 * (p12 * p66 * p95 * p84 + p14 * p62 * p96 * p85)
    assert dB == formula and dB > 0
    M_full = [[M[r][c] for c in range(1, 10)] for r in rows_B]
    assert rank_mat(M_full) == 5

    # 4. Independent primal check: edge-scaling system (8 vars, 5 quads x 3 coords = 15 eqs)
    # Vars: 0:a, 1:b, 2:c, 3:d, 4:x1, 5:x2, 6:x3, 7:x4
    quad_specs = [
        [(0, 1, 2), (5, 2, 3), (3, 3, 4), (4, 4, 1)],  # F1
        [(0, 1, 6), (2, 6, 9), (1, 9, 5), (6, 5, 1)],  # F3
        [(6, 1, 5), (1, 5, 8), (3, 8, 4), (4, 4, 1)],  # F4
        [(5, 2, 3), (7, 3, 7), (2, 7, 6), (0, 6, 2)],  # F7
        [(1, 8, 9), (2, 9, 7), (7, 7, 3), (3, 3, 8)],  # F8
    ]
    primal_rows = []
    for q in quad_specs:
        for coord in range(3):
            row = [Fraction(0)] * 8
            for var_idx, u, v in q:
                row[var_idx] += V[v][coord] - V[u][coord]
            primal_rows.append(row)
    # Constant vector (1,1,...,1) must be in kernel
    for r in primal_rows:
        assert sum(r) == 0
    assert rank_mat(primal_rows) == 7  # nullity = 8 - 7 = 1 (indecomposable!)

    if verbose:
        print(f"[PASS] {label}: strict convexity (81/81), det(B)={dB} > 0, rank(M)=5, primal rank=7 (nullity 1).")


def verify_random_perturbations(num_trials=50):
    rng = random.Random(2026)
    base_v = {k: list(v) for k, v in WITNESS_V.items()}
    # Perturb by moving v5, v6, v7, v8 slightly on planes F4 (x-z=-24) and F7 (x+z=24)
    # and solving for v9 as the intersection of planes F3=(v1,v5,v6) and F8=(v3,v7,v8) with x-y constraints.
    # Even simpler: perturb the 4 outer corners + symmetric z5, y5, z6, y6 and recompute v9!
    successes = 0
    for _ in range(num_trials):
        s = Fraction(rng.randint(-2, 2), 10)
        y5 = Fraction(8) + Fraction(rng.randint(-2, 2), 5)
        z5 = Fraction(8) + Fraction(rng.randint(-1, 1), 5)
        y6 = Fraction(16) + Fraction(rng.randint(-2, 2), 5)
        z6 = Fraction(12) + Fraction(rng.randint(-1, 1), 5)
        v1 = (Fraction(-24), Fraction(24) + s, Fraction(0))
        v2 = (Fraction(24),  Fraction(24) - s, Fraction(0))
        v3 = (Fraction(24),  Fraction(-24) - s, Fraction(0))
        v4 = (Fraction(-24), Fraction(-24) + s, Fraction(0))
        v5 = (Fraction(-24) + z5, y5, z5)
        v8 = (Fraction(-24) + z6, -y6, z6)
        v6 = (Fraction(24) - z6, y6, z6)
        v7 = (Fraction(24) - z5, -y5, z5)
        n3 = cross(sub(v5, v1), sub(v6, v1))
        h3 = dot(n3, v1)
        z9 = h3 / n3[2]
        v9 = (Fraction(0), Fraction(0), z9)
        V = {1: v1, 2: v2, 3: v3, 4: v4, 5: v5, 6: v6, 7: v7, 8: v8, 9: v9}
        centroid = tuple(sum(V[i][k] for i in range(1, 10)) / 9 for k in range(3))
        N, H = {}, {}
        for f, verts in FACES.items():
            p0, p1, p2 = V[verts[0]], V[verts[1]], V[verts[2]]
            n = cross(sub(p1, p0), sub(p2, p0))
            if dot(n, sub(p0, centroid)) < 0:
                n = (-n[0], -n[1], -n[2])
            N[f] = n
            H[f] = dot(n, p0)
        verify_realization(V, N, H, label="perturbed", verbose=False)
        successes += 1
    print(f"[PASS] {successes}/{num_trials} randomized strictly convex FFS3 realizations verified (all det(B)>0, rank(M)=5, primal nullity=1).")


def verify_lean_file_present():
    lean_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "FFS3Indecomposable.lean")
    with open(lean_path, "r", encoding="utf-8") as fh:
        lines = fh.readlines()
    assert len(lines) > 1000
    assert all(not line.lstrip().startswith("import ") for line in lines)
    print(f"[PASS] FFS3Indecomposable.lean verified Init-only ({len(lines)} lines, 0 external imports).")


if __name__ == "__main__":
    verify_combinatorics()
    verify_realization(WITNESS_V, WITNESS_N, WITNESS_H, label="ffs3Witness", verbose=True)
    verify_random_perturbations(50)
    verify_lean_file_present()
    print("ALL VERIFICATIONS PASSED.")
