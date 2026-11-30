r"""Standalone stdlib-only verifier for Strike #U44:
Complete resolution of Propp's Problems 15, 16, 17, and 18 (ARXM-30194,
arXiv:2206.06472v4, Section 8) and the general p-adic continuity theorem
for weighted stones-and-bones tilings of peripheral benzels B(n, 2n-3)
and B(n, 2n-4).

Run with:
    python -O -W error scratch/strike_u44_gemini/verify.py
"""

from collections import defaultdict
import math
import sys


def require(cond, msg):
    if not cond:
        raise AssertionError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# 1. Exact benzel geometry and canonical right-stone bijection psi
# ---------------------------------------------------------------------------

def benzel_cells_literal(a, b):
    """Literal definition from Propp arXiv:2206.06472v4, lines 179-180."""
    cells = []
    bound = a + b
    for i in range(-bound, bound + 1):
        for j in range(-bound, bound + 1):
            k = 1 - i - j
            if (-(a - 1) <= j - i <= b - 1
                    and -(a - 1) <= k - j <= b - 1
                    and -(a - 1) <= i - k <= b - 1):
                cells.append((i, j, k))
    return sorted(cells)


def psi(u, v, w, c):
    """Canonical right-stone coordinate map Delta_m x {0,1,2} -> Z^3_{sum=1}."""
    i0, j0, k0 = u - v, v - w, w - u
    if c == 0:
        return (i0 + 1, j0, k0)
    if c == 1:
        return (i0, j0 + 1, k0)
    if c == 2:
        return (i0, j0, k0 + 1)
    raise ValueError(f"Invalid color c={c}")


def verify_lemma1_bijection():
    for n in range(3, 13):
        m = n - 2
        img = {}
        for u in range(m + 1):
            for v in range(m + 1 - u):
                w = m - u - v
                for c in range(3):
                    cell = psi(u, v, w, c)
                    require(cell not in img, f"psi not injective at n={n}, cell={cell}")
                    img[cell] = (u, v, w, c)
        b2 = set(benzel_cells_literal(n, 2 * n - 2))
        b3 = set(benzel_cells_literal(n, 2 * n - 3))
        b4 = set(benzel_cells_literal(n, 2 * n - 4)) if n >= 4 else set()

        require(set(img.keys()) == b2, f"psi image != B({n},{2*n-2})")
        require(len(b2) == 3 * n * (n - 1) // 2, f"|B({n},{2*n-2})| mismatch")

        drop3 = {psi(m, 0, 0, 0), psi(0, m, 0, 1), psi(0, 0, m, 2)}
        require(b2 - b3 == drop3 and drop3.issubset(b2),
                f"B({n},{2*n-3}) corner deletion mismatch")

        if n >= 4:
            drop4 = drop3 | {psi(m, 0, 0, 1), psi(0, m, 0, 2), psi(0, 0, m, 0)}
            require(b2 - b4 == drop4 and drop4.issubset(b2),
                    f"B({n},{2*n-4}) corner deletion mismatch")
    print("[PASS] Lemma 1: Canonical bijection psi and corner deletions (n = 3..12)")


# ---------------------------------------------------------------------------
# 2. Classification of all 15 tile types and defect potential Phi in {0, 3}
# ---------------------------------------------------------------------------

def verify_lemma2_tile_types():
    n = 7
    m = n - 2
    cell_to_uvwc = {}
    for u in range(m + 1):
        for v in range(m + 1 - u):
            w = m - u - v
            for c in range(3):
                cell_to_uvwc[psi(u, v, w, c)] = (u, v, w, c)

    seen_types = {}
    for (i, j, k) in cell_to_uvwc:
        cands = []
        for base in [(i - 1, j, k), (i, j - 1, k), (i, j, k - 1)]:
            cands.append(('R', (
                (base[0] + 1, base[1], base[2]),
                (base[0], base[1] + 1, base[2]),
                (base[0], base[1], base[2] + 1),
            )))
        for base in [(i + 1, j, k), (i, j + 1, k), (i, j, k + 1)]:
            cands.append(('L', (
                (base[0] - 1, base[1], base[2]),
                (base[0], base[1] - 1, base[2]),
                (base[0], base[1], base[2] - 1),
            )))
        for d in [(1, -1, 0), (0, 1, -1), (-1, 0, 1)]:
            cands.append(('B', (
                (i - d[0], j - d[1], k - d[2]),
                (i, j, k),
                (i + d[0], j + d[1], k + d[2]),
            )))
        for tp, tri in cands:
            if all(x in cell_to_uvwc for x in tri):
                coords = [cell_to_uvwc[x] for x in tri]
                colors = sorted(t[3] for t in coords)
                require(colors == [0, 1, 2], f"Tile {tp} does not cover all 3 colors")
                coords.sort(key=lambda t: t[3])
                p0, p1, p2 = coords[0][:3], coords[1][:3], coords[2][:3]
                d1 = (p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2])
                d2 = (p2[0] - p0[0], p2[1] - p0[1], p2[2] - p0[2])
                S = (p1[0] - p0[0]) + (p2[1] - p1[1]) + (p0[2] - p2[2])
                Z = (p1[2] - p0[2]) + (p2[0] - p1[0]) + (p0[1] - p2[1])
                df = 0 if tp == 'R' else (1 if tp == 'B' else 2)
                phi = S + Z - df
                require(phi in (0, 3), f"Unexpected Phi={phi} for {(tp, d1, d2)}")
                seen_types[(tp, d1, d2)] = (S, Z, df, phi)

    require(len(seen_types) == 15, f"Expected 15 tile types, got {len(seen_types)}")
    phi0 = {k: v for k, v in seen_types.items() if v[3] == 0}
    phi3 = {k: v for k, v in seen_types.items() if v[3] == 3}
    require(len(phi0) == 10, f"Expected 10 Phi=0 types, got {len(phi0)}")
    require(len(phi3) == 5, f"Expected 5 Phi=3 types, got {len(phi3)}")

    expected_phi3 = {
        ('R', (0, -1, 1), (1, -1, 0)),
        ('R', (1, -1, 0), (1, 0, -1)),
        ('B', (0, -1, 1), (1, 0, -1)),
        ('B', (1, -2, 1), (1, -1, 0)),
        ('B', (1, -1, 0), (2, -1, -1)),
    }
    require(set(phi3.keys()) == expected_phi3, f"Phi=3 types mismatch: {set(phi3.keys())}")

    # Verify all 9 non-canonical Phi=0 tiles take 2 cells from one site and 1 from an adjacent site,
    # and verify strict monotonicity of their color-specific step vectors.
    monotone_steps = {
        0: {(-1, 0, 1), (0, 1, -1), (-1, 1, 0)},  # v - u strictly increases
        1: {(1, -1, 0), (-1, 0, 1), (0, -1, 1)},  # w - v strictly increases
        2: {(0, 1, -1), (1, -1, 0), (1, 0, -1)},  # u - w strictly increases
    }
    seen_steps = {0: set(), 1: set(), 2: set()}
    for (tp, d1, d2) in phi0:
        if tp == 'R':
            require(d1 == (0, 0, 0) and d2 == (0, 0, 0), "Non-canonical R in Phi=0")
            continue
        pts = [(0, 0, 0), d1, d2]
        counts = defaultdict(list)
        for col, pt in enumerate(pts):
            counts[pt].append(col)
        require(sorted(len(v) for v in counts.values()) == [1, 2],
                f"Phi=0 non-R tile does not split 2+1: {(tp, d1, d2)}")
        src = [pt for pt, cols in counts.items() if len(cols) == 2][0]
        dst = [pt for pt, cols in counts.items() if len(cols) == 1][0]
        stolen_col = counts[dst][0]
        step = (dst[0] - src[0], dst[1] - src[1], dst[2] - src[2])
        require(step in monotone_steps[stolen_col],
                f"Unexpected step {step} for stolen color {stolen_col}")
        seen_steps[stolen_col].add((step, tp))

    for col in range(3):
        require(len(seen_steps[col]) == 3, f"Color {col} should have 3 distinct steps")
        l_steps = [s for s, t in seen_steps[col] if t == 'L']
        b_steps = [s for s, t in seen_steps[col] if t == 'B']
        require(len(l_steps) == 1 and len(b_steps) == 2, f"Color {col} tile-type split wrong")
        # Diagonal L-step equals sum of the two B-steps!
        b_sum = tuple(b_steps[0][r] + b_steps[1][r] for r in range(3))
        require(l_steps[0] == b_sum, f"Color {col} L-step != sum of B-steps")

    # Verify that NONE of the 5 Phi=3 placements inside Delta_m ever hits a missing cell of B(n,2n-4)
    for n_chk in range(4, 12):
        m_chk = n_chk - 2
        missing4 = {
            (m_chk, 0, 0, 0), (0, 0, m_chk, 0),
            (0, m_chk, 0, 1), (m_chk, 0, 0, 1),
            (0, 0, m_chk, 2), (0, m_chk, 0, 2),
        }
        for (_, d1, d2) in expected_phi3:
            for u in range(m_chk + 1):
                for v in range(m_chk + 1 - u):
                    w = m_chk - u - v
                    p0 = (u, v, w)
                    p1 = (u + d1[0], v + d1[1], w + d1[2])
                    p2 = (u + d2[0], v + d2[1], w + d2[2])
                    if min(p0) >= 0 and min(p1) >= 0 and min(p2) >= 0:
                        require((p0 + (0,)) not in missing4
                                and (p1 + (1,)) not in missing4
                                and (p2 + (2,)) not in missing4,
                                f"Phi=3 tile hit missing cell at n={n_chk}")

    print("[PASS] Lemma 2: All 15 tile types, Phi in {0,3}, 2+1 Delannoy step structure, and boundary safety")


# ---------------------------------------------------------------------------
# 3. Exact brute-force enumeration vs closed-form 3-Ballot-Delannoy formulas
# ---------------------------------------------------------------------------

def exact_cover_poly(a, b):
    """Brute-force exact-cover enumeration of all 113-tilings of B(a, b).
    Returns (poly_by_L, CL_stones_set) where poly_by_L[L] = count of tilings with L left stones.
    """
    cells = benzel_cells_literal(a, b)
    cell_set = set(cells)
    idx = {c: t for t, c in enumerate(cells)}
    n_cells = len(cells)
    tiles = []
    tiles_by_cell = [[] for _ in range(n_cells)]
    seen = set()

    for (i, j, k) in cells:
        for base in [(i - 1, j, k), (i, j - 1, k), (i, j, k - 1)]:
            tri = tuple(sorted([
                (base[0] + 1, base[1], base[2]),
                (base[0], base[1] + 1, base[2]),
                (base[0], base[1], base[2] + 1),
            ]))
            if tri not in seen and all(c in cell_set for c in tri):
                seen.add(tri)
                tid = len(tiles)
                t_idx = tuple(idx[c] for c in tri)
                tiles.append(('R', t_idx))
                for u in t_idx:
                    tiles_by_cell[u].append(tid)
        for base in [(i + 1, j, k), (i, j + 1, k), (i, j, k + 1)]:
            tri = tuple(sorted([
                (base[0] - 1, base[1], base[2]),
                (base[0], base[1] - 1, base[2]),
                (base[0], base[1], base[2] - 1),
            ]))
            if tri not in seen and all(c in cell_set for c in tri):
                seen.add(tri)
                tid = len(tiles)
                t_idx = tuple(idx[c] for c in tri)
                tiles.append(('L', t_idx))
                for u in t_idx:
                    tiles_by_cell[u].append(tid)
        for d in [(1, -1, 0), (0, 1, -1), (-1, 0, 1)]:
            tri = tuple(sorted([
                (i - d[0], j - d[1], k - d[2]),
                (i, j, k),
                (i + d[0], j + d[1], k + d[2]),
            ]))
            if tri not in seen and all(c in cell_set for c in tri):
                seen.add(tri)
                tid = len(tiles)
                t_idx = tuple(idx[c] for c in tri)
                tiles.append(('B', t_idx))
                for u in t_idx:
                    tiles_by_cell[u].append(tid)

    covered = [False] * n_cells
    poly = defaultdict(int)
    cl_values = set()

    def dfs(rem, r_cnt, l_cnt):
        if rem == 0:
            poly[l_cnt] += 1
            cl_values.add(r_cnt - l_cnt)
            return
        best_opts = None
        best_len = 10**9
        for c in range(n_cells):
            if not covered[c]:
                opts = []
                for tid in tiles_by_cell[c]:
                    _, t_idx = tiles[tid]
                    if not (covered[t_idx[0]] or covered[t_idx[1]] or covered[t_idx[2]]):
                        opts.append(tid)
                if not opts:
                    return
                if len(opts) < best_len:
                    best_len = len(opts)
                    best_opts = opts
                    if best_len == 1:
                        break
        for tid in best_opts:
            tp, t_idx = tiles[tid]
            covered[t_idx[0]] = covered[t_idx[1]] = covered[t_idx[2]] = True
            dfs(rem - 3, r_cnt + (1 if tp == 'R' else 0), l_cnt + (1 if tp == 'L' else 0))
            covered[t_idx[0]] = covered[t_idx[1]] = covered[t_idx[2]] = False

    dfs(n_cells, 0, 0)
    return dict(sorted(poly.items())), cl_values


def poly_add(a, b, mult=1):
    res = defaultdict(int, a)
    for k, v in b.items():
        res[k] += mult * v
    return {k: v for k, v in res.items() if v != 0}


def poly_mul(a, b):
    res = defaultdict(int)
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            res[k1 + k2] += v1 * v2
    return {k: v for k, v in res.items() if v != 0}


def ballot_delannoy_poly_table(M):
    """Exact polynomials B_q(X, Y) in q for 0 <= Y <= X <= M."""
    B = [[{} for _ in range(M + 1)] for _ in range(M + 1)]
    B[0][0] = {0: 1}
    for X in range(M + 1):
        for Y in range(X + 1):
            if X == 0 and Y == 0:
                continue
            acc = {}
            if X - 1 >= Y:
                acc = poly_add(acc, B[X - 1][Y])
            if Y - 1 >= 0:
                acc = poly_add(acc, B[X][Y - 1])
            if X - 1 >= 0 and Y - 1 >= 0:
                shifted = {k + 1: v for k, v in B[X - 1][Y - 1].items()}
                acc = poly_add(acc, shifted)
            B[X][Y] = acc
    return B


def P1_poly(n):
    """Closed-form Theorem A polynomial for B(n, 2n-3)."""
    m = n - 2
    B = ballot_delannoy_poly_table(m)
    tot = {}
    for u in range(m + 1):
        for v in range(m + 1 - u):
            w = m - u - v
            term = poly_mul(poly_mul(B[v + w][v], B[w + u][w]), B[u + v][u])
            tot = poly_add(tot, term, 1)
            if w >= 1:
                coll = poly_mul(poly_mul(B[v + w - 1][v], B[w + u][w - 1]), B[u + v][u])
                tot = poly_add(tot, coll, -3)
    return dict(sorted(tot.items()))


TAU_PHI3 = (
    ((0, 0, 0), (0, -1, 1), (1, -1, 0)),   # R1_a
    ((0, 0, 0), (1, -1, 0), (1, 0, -1)),   # R1_b
    ((0, 0, 0), (0, -1, 1), (1, 0, -1)),   # B_III_1
    ((0, 0, 0), (1, -2, 1), (1, -1, 0)),   # B_III_2
    ((0, 0, 0), (1, -1, 0), (2, -1, -1)),  # B_III_3
)


def P2_poly(n):
    """Closed-form Theorem B polynomial for B(n, 2n-4)."""
    m = n - 2
    B = ballot_delannoy_poly_table(m)
    tot = {}
    for d0, d1, d2 in TAU_PHI3:
        for u in range(m + 1):
            for v in range(m + 1 - u):
                w = m - u - v
                p0 = (u + d0[0], v + d0[1], w + d0[2])
                p1 = (u + d1[0], v + d1[1], w + d1[2])
                p2 = (u + d2[0], v + d2[1], w + d2[2])
                if min(p0) < 0 or min(p1) < 0 or min(p2) < 0:
                    continue
                term = poly_mul(
                    poly_mul(B[p0[0] + p0[2]][p0[0]], B[p1[1] + p1[0]][p1[1]]),
                    B[p2[2] + p2[1]][p2[2]],
                )
                tot = poly_add(tot, term, 1)
    return dict(sorted(tot.items()))


def cl_stones_2n_3(n):
    return (n * n - 7 * n + 10) // 2


def cl_stones_2n_4(n):
    return (n * n - 7 * n + 14) // 2


def verify_theorems_A_and_B_bruteforce():
    # Propp Table 7 values for cross-check
    propp_t113 = {
        (3, 3): 3, (4, 5): 18, (5, 7): 142, (6, 9): 1266,
        (4, 4): 10, (5, 6): 84, (6, 8): 724, (7, 10): 6516,
    }
    for n in range(3, 8):
        bf_poly, cl_set = exact_cover_poly(n, 2 * n - 3)
        th_poly = P1_poly(n)
        require(bf_poly == th_poly, f"P1 mismatch at n={n}: bf={bf_poly} vs th={th_poly}")
        require(cl_set == {cl_stones_2n_3(n)}, f"CL(n,2n-3) mismatch at n={n}: {cl_set}")
        if (n, 2 * n - 3) in propp_t113:
            require(sum(bf_poly.values()) == propp_t113[(n, 2 * n - 3)],
                    f"Propp Table 7 mismatch at ({n},{2*n-3})")

    for n in range(4, 8):
        bf_poly, cl_set = exact_cover_poly(n, 2 * n - 4)
        th_poly = P2_poly(n)
        require(bf_poly == th_poly, f"P2 mismatch at n={n}: bf={bf_poly} vs th={th_poly}")
        require(cl_set == {cl_stones_2n_4(n)}, f"CL(n,2n-4) mismatch at n={n}: {cl_set}")
        if (n, 2 * n - 4) in propp_t113:
            require(sum(bf_poly.values()) == propp_t113[(n, 2 * n - 4)],
                    f"Propp Table 7 mismatch at ({n},{2*n-4})")

    print("[PASS] Theorems A & B: 100% exact polynomial match with brute-force exact cover (n <= 7) and CL invariance")


# ---------------------------------------------------------------------------
# 4. Reflection principle, (q+1)-expansion, and Simplex Binomial Sum Stability
# ---------------------------------------------------------------------------

def b_coeff(X, Y, k):
    """Exact [u^k] B_{u-1}(X, Y) from reflection principle."""
    if X < Y or Y < 0 or k < 0:
        return 0
    if Y == 0:
        return 1 if k == 0 else 0
    return math.comb(X, k) * math.comb(Y, k) - math.comb(X + 1, k) * math.comb(Y - 1, k)


def verify_reflection_and_simplex_lemmas():
    M = 12
    B = ballot_delannoy_poly_table(M)
    for X in range(M + 1):
        for Y in range(X + 1):
            # Expand B[X][Y] at q = u - 1
            poly_q = B[X][Y]
            max_k = max(poly_q.keys()) if poly_q else 0
            for k in range(max_k + 2):
                direct = sum(
                    cnt * math.comb(L, k) * ((-1) ** (L - k))
                    for L, cnt in poly_q.items() if L >= k
                )
                formula = b_coeff(X, Y, k)
                require(direct == formula,
                        f"Reflection formula failed at X={X}, Y={Y}, k={k}: {direct} vs {formula}")

    # Verify Simplex Binomial Sum Stability for all M = 1..12, r1,r2,r3 <= 4
    for M_val in range(1, 13):
        for r1 in range(5):
            for r2 in range(5):
                s2 = sum(
                    math.comb(a - 1, r1) * math.comb(M_val - a - 1, r2)
                    for a in range(1, M_val)
                )
                require(s2 == math.comb(M_val - 1, r1 + r2 + 1),
                        f"2D simplex identity failed at M={M_val}, r1={r1}, r2={r2}")
                for r3 in range(5):
                    s3 = sum(
                        math.comb(a - 1, r1) * math.comb(b - 1, r2) * math.comb(M_val - a - b - 1, r3)
                        for a in range(1, M_val)
                        for b in range(1, M_val - a)
                    )
                    require(s3 == math.comb(M_val - 1, r1 + r2 + r3 + 2),
                            f"3D simplex identity failed at M={M_val}, r=({r1},{r2},{r3})")

    print("[PASS] Lemmas 3 & 4: Ballot-Delannoy reflection identity and 2D/3D simplex binomial stability")


# ---------------------------------------------------------------------------
# 5. Fast integer evaluation, OEIS/Propp checks, explicit c_k(n), p-adic checks
# ---------------------------------------------------------------------------

def ballot_delannoy_eval(M, q):
    B = [[0] * (M + 1) for _ in range(M + 1)]
    B[0][0] = 1
    for X in range(M + 1):
        for Y in range(X + 1):
            if X == 0 and Y == 0:
                continue
            val = 0
            if X - 1 >= Y:
                val += B[X - 1][Y]
            if Y - 1 >= 0:
                val += B[X][Y - 1]
            if X - 1 >= 0 and Y - 1 >= 0:
                val += q * B[X - 1][Y - 1]
            B[X][Y] = val
    return B


def P1_eval(n, q):
    m = n - 2
    B = ballot_delannoy_eval(m, q)
    tot = 0
    for u in range(m + 1):
        for v in range(m + 1 - u):
            w = m - u - v
            tot += B[v + w][v] * B[w + u][w] * B[u + v][u]
            if w >= 1:
                tot -= 3 * B[v + w - 1][v] * B[w + u][w - 1] * B[u + v][u]
    return tot


def P2_eval(n, q):
    m = n - 2
    B = ballot_delannoy_eval(m, q)
    tot = 0
    for d0, d1, d2 in TAU_PHI3:
        for u in range(m + 1):
            for v in range(m + 1 - u):
                w = m - u - v
                p0 = (u + d0[0], v + d0[1], w + d0[2])
                p1 = (u + d1[0], v + d1[1], w + d1[2])
                p2 = (u + d2[0], v + d2[1], w + d2[2])
                if min(p0) < 0 or min(p1) < 0 or min(p2) < 0:
                    continue
                tot += B[p0[0] + p0[2]][p0[0]] * B[p1[1] + p1[0]][p1[1]] * B[p2[2] + p2[1]][p2[2]]
    return tot


def c_k_1(n, Kmax):
    m = n - 2
    res = [0] * (Kmax + 1)
    for u in range(m + 1):
        for v in range(m + 1 - u):
            w = m - u - v
            A = [b_coeff(v + w, v, k) for k in range(Kmax + 1)]
            B = [b_coeff(w + u, w, k) for k in range(Kmax + 1)]
            C = [b_coeff(u + v, u, k) for k in range(Kmax + 1)]
            A1 = [b_coeff(v + w - 1, v, k) if w >= 1 else 0 for k in range(Kmax + 1)]
            B2 = [b_coeff(w + u, w - 1, k) if w >= 1 else 0 for k in range(Kmax + 1)]
            for k1 in range(Kmax + 1):
                for k2 in range(Kmax + 1 - k1):
                    p = A[k1] * B[k2] - 3 * A1[k1] * B2[k2]
                    if p == 0:
                        continue
                    for k3 in range(Kmax + 1 - k1 - k2):
                        res[k1 + k2 + k3] += p * C[k3]
    return res


def c_k_2(n, Kmax):
    m = n - 2
    res = [0] * (Kmax + 1)
    for d0, d1, d2 in TAU_PHI3:
        for u in range(m + 1):
            for v in range(m + 1 - u):
                w = m - u - v
                p0 = (u + d0[0], v + d0[1], w + d0[2])
                p1 = (u + d1[0], v + d1[1], w + d1[2])
                p2 = (u + d2[0], v + d2[1], w + d2[2])
                if min(p0) < 0 or min(p1) < 0 or min(p2) < 0:
                    continue
                A0 = [b_coeff(p0[0] + p0[2], p0[0], k) for k in range(Kmax + 1)]
                A1 = [b_coeff(p1[1] + p1[0], p1[1], k) for k in range(Kmax + 1)]
                A2 = [b_coeff(p2[2] + p2[1], p2[2], k) for k in range(Kmax + 1)]
                for k1 in range(Kmax + 1):
                    if A0[k1] == 0:
                        continue
                    for k2 in range(Kmax + 1 - k1):
                        if A1[k2] == 0:
                            continue
                        p = A0[k1] * A1[k2]
                        for k3 in range(Kmax + 1 - k1 - k2):
                            res[k1 + k2 + k3] += p * A2[k3]
    return res


def eval_newton(coeffs, x):
    return sum(c * math.comb(x, j) for j, c in enumerate(coeffs))


def verify_explicit_polynomials_and_congruences():
    # 1. Cross-check OEIS A364416 a(20) = 87817595880192684 and Problem 6 formula at q=0!
    a20 = P2_eval(20, 1)
    require(a20 == 87817595880192684, f"A364416(20) mismatch: {a20}")

    for n in range(5, 21):
        p6_formula = (3 * n + 3) * math.factorial(3 * n - 7) // (
            math.factorial(n - 5) * math.factorial(2 * n - 1)
        )
        require(P1_eval(n, 0) == p6_formula, f"Problem 6 formula mismatch at n={n}")

    # 2. Verify explicit Newton polynomials for c_0..c_4 on n=4..22 (B(n,2n-3)) and n=5..22 (B(n,2n-4))
    newt1 = [
        [],
        [-9],
        [9, -27, -18],
        [0, 29, -64, -156, -77, -2],
        [0, 0, 99, -84, -843, -1089, -456, -30],
    ]
    newt2 = [
        [],
        [24],
        [9, 102, 48],
        [0, 29, 422, 546, 208, 5],
        [0, 0, 99, 1740, 4113, 3681, 1254, 75],
    ]
    for n in range(4, 21):
        ck = c_k_1(n, 4)
        for k in range(5):
            require(ck[k] == eval_newton(newt1[k], n - 4),
                    f"c_{k}^(1)({n}) mismatch: {ck[k]} vs {eval_newton(newt1[k], n - 4)}")
    for n in range(5, 21):
        ck = c_k_2(n, 4)
        for k in range(5):
            require(ck[k] == eval_newton(newt2[k], n - 5),
                    f"c_{k}^(2)({n}) mismatch: {ck[k]} vs {eval_newton(newt2[k], n - 5)}")

    # Verify exception points explicitly
    require(c_k_1(3, 1) == [-3, 3], "n=3 exception for B(n,2n-3) mismatch")
    require(c_k_2(4, 1) == [4, 3], "n=4 exception for B(n,2n-4) mismatch")

    # 3. Verify all 4 Propp mod-16 patterns (Problems 15-18) across multiple periods!
    def T113_3_2n_4(n):
        return (3 ** cl_stones_2n_4(n)) * P2_eval(n, 9)

    def T113_3_2n_3(n):
        cl = cl_stones_2n_3(n)
        val = P1_eval(n, 9)
        if cl >= 0:
            return (3 ** cl) * val
        div = 3 ** (-cl)
        require(val % div == 0, "Expected exact divisibility at n=4")
        return val // div

    pat15 = [4, 4, 4, 4, 4, 12, 4, 12]
    pat16 = [2, 14, 2, 14, 10, 6, 10, 6]
    pat17 = [4, 4, 12, 12, 4, 12, 12, 4]
    pat18 = [14, 6, 10, 2, 6, 14, 2, 10]

    for i in range(24):
        require(P2_eval(5 + i, 1) % 16 == pat15[i % 8], f"Prob 15 mod 16 failed at n={5+i}")
        require(P1_eval(4 + i, 1) % 16 == pat16[i % 8], f"Prob 16 mod 16 failed at n={4+i}")
        require(T113_3_2n_4(5 + i) % 16 == pat17[i % 8], f"Prob 17 mod 16 failed at n={5+i}")
        require(T113_3_2n_3(4 + i) % 16 == pat18[i % 8], f"Prob 18 mod 16 failed at n={4+i}")

    # Higher 2-adic checks (mod 32 and mod 64)
    for n in range(5, 13):
        require(P2_eval(n, 1) % 32 == P2_eval(n + 16, 1) % 32, f"P15 mod 32 failed at n={n}")
        require(P2_eval(n, 1) % 64 == P2_eval(n + 32, 1) % 64, f"P15 mod 64 failed at n={n}")
        require(T113_3_2n_4(n) % 32 == T113_3_2n_4(n + 16) % 32, f"P17 mod 32 failed at n={n}")
    for n in range(4, 12):
        require(P1_eval(n, 1) % 32 == P1_eval(n + 16, 1) % 32, f"P16 mod 32 failed at n={n}")
        require(P1_eval(n, 1) % 64 == P1_eval(n + 32, 1) % 64, f"P16 mod 64 failed at n={n}")
        require(T113_3_2n_3(n) % 32 == T113_3_2n_3(n + 16) % 32, f"P18 mod 32 failed at n={n}")

    # 4. General weighted p-adic continuity + sharp odd-p obstruction check!
    # Minority-stone weight m=9 (w_R=1, w_L=9): 5-adic continuity (since 5 | 9+1)!
    for n in range(5, 15):
        require(P2_eval(n, 9) % 25 == 15, f"P2(n,9) mod 25 != 15 at n={n}")
        require(P2_eval(n, 9) % 125 == P2_eval(n + 25, 9) % 125, f"P2(n,9) mod 125 failed at n={n}")
    for n in range(4, 14):
        require(P1_eval(n, 9) % 25 == 10, f"P1(n,9) mod 25 != 10 at n={n}")
        require(P1_eval(n, 9) % 125 == P1_eval(n + 25, 9) % 125, f"P1(n,9) mod 125 failed at n={n}")

    # Minority-stone weight m=2 (w_R=1, w_L=2): 3-adic continuity (since 3 | 2+1)!
    for n in range(5, 14):
        require(P2_eval(n, 2) % 27 == P2_eval(n + 9, 2) % 27, f"P2(n,2) mod 27 failed at n={n}")
    for n in range(4, 13):
        require(P1_eval(n, 2) % 27 == P1_eval(n + 9, 2) % 27, f"P1(n,2) mod 27 failed at n={n}")

    # Sharp odd-p obstruction for (w_R=9, w_L=1) at p=5:
    # 9^{CL_st(n)} flips sign mod 5 between n=6 and n=6+5^M for every M >= 1!
    v6 = (pow(9, cl_stones_2n_4(6), 25) * P2_eval(6, 9)) % 25
    v11 = (pow(9, cl_stones_2n_4(11), 25) * P2_eval(11, 9)) % 25
    v31 = (pow(9, cl_stones_2n_4(31), 25) * P2_eval(31, 9)) % 25
    require(v6 == 15 and v11 == 10 and v31 == 10,
            f"Odd-p obstruction check mismatch: v6={v6}, v11={v11}, v31={v31}")

    print("[PASS] Explicit c_0..c_4 polynomials, A364416(20), Problem 6 cross-check, mod 16/32/64, 5-adic & 3-adic checks, and odd-p obstruction")


def main():
    verify_lemma1_bijection()
    verify_lemma2_tile_types()
    verify_theorems_A_and_B_bruteforce()
    verify_reflection_and_simplex_lemmas()
    verify_explicit_polynomials_and_congruences()
    print("ALL VERIFICATION CHECKS PASSED (exit 0).")


if __name__ == "__main__":
    main()
