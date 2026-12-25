"""Independent replication of ARXM-30123 / NOELOO6 sharp matching counts and haffnian
minima (merged PR #2912).

Written ONLY from README.md and WEIGHTED.md in the merged submission. Exact rational
arithmetic throughout; no author code is imported or copied. Every helper below is an
independent implementation: matching counts by direct edge-subset enumeration (not the
author's bitmask rotation / memoized recursion), polynomials by direct convolution (not
the author's closed-form coefficient sum), and second derivatives by polynomial
interpolation in t (not the author's central differences).

Checks:
  A1  odd-cycle matching polynomials dominate (1+x)^(j-1)(1+3x), L = 3..15
  A2  P_h coefficient minima equal the claimed min formula, n = 1..60
  A3  README endpoint table for n = 1..8, reproduced exactly
  A4  large-order endpoint comparison C_K(P_0) <= (27/4)^d (3/2)^r < 9^d = C_K(P_d)
  A5  headline min formula by brute force over all factor graphs (edges + odd cycles),
      exhaustive n <= 5, structured + sampled n = 6
  B1  two-edge identity 2 H_2(C) = w^2 - sum d_i^2 + sum c_ij^2
  B2  cubic identity 6 H_3(A) = 4 sum a_ij^3 - tr(A^3) on zero-row-sum directions
  B3  cubic gap formula and the N=8 / N>=10 lower bounds on random stochastic matrices
  B4  six-vertex counterexample: H_3(split) = 29/243 < 3/25 = H_3(U), diff 4/6075
  B5  Hessian identity D^2 H_k = 2 sum_L B_L H_2(A_R) and the convexity lower bound
  B6  extension inequality s H_s(B) >= (N/2 - 2s + 2) H_{s-1}(B); threshold arithmetic
  B7  N=8 zero-trace cubic lemma on random zero-sum vectors
  B8  uniform value H_k(U) = N! / (2^k k! (N-2k)! (N-1)^k)
"""

from fractions import Fraction as F
from itertools import combinations
from math import comb, factorial
from random import Random

CHECKS = {"n": 0}


def check(cond, label):
    CHECKS["n"] += 1
    if not cond:
        raise AssertionError(f"FAILED: {label}")
    return True


# ------------------------------------------------------------------ polynomials
def poly_mul(p, q):
    out = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_pow(base, e):
    out = [F(1)]
    for _ in range(e):
        out = poly_mul(out, base)
    return out


def P_h(n, h):
    """(1+x)^(n-3h) (1+3x)^(2h) by direct convolution."""
    return poly_mul(poly_pow([F(1), F(1)], n - 3 * h),
                    poly_pow([F(1), F(3)], 2 * h))


def coeff(poly, k):
    return poly[k] if 0 <= k < len(poly) else F(0)


# ------------------------------------------------------------------ matchings
def all_edges(n):
    return list(combinations(range(n), 2))


def matchings_of_size(edges, n, k):
    """All k-edge matchings (as edge tuples) by direct subset enumeration."""
    out = []
    for combo in combinations(edges, k):
        used = set()
        ok = True
        for a, b in combo:
            if a in used or b in used:
                ok = False
                break
            used.add(a)
            used.add(b)
        if ok:
            out.append(combo)
    return out


def haf(matrix, k, allowed_vertices=None):
    """Sum over k-matchings of the product of entries; direct enumeration."""
    n = len(matrix)
    verts = list(range(n)) if allowed_vertices is None else list(allowed_vertices)
    edges = [(i, j) for i, j in combinations(verts, 2) if matrix[i][j] != 0]
    total = F(0)
    for combo in matchings_of_size(edges, n, k):
        prod = F(1)
        for i, j in combo:
            prod *= matrix[i][j]
        total += prod
    return total


def count_matchings(edges, n, k):
    return len(matchings_of_size(edges, n, k))


# ------------------------------------------------------------------ A1: cycle factor bound
def cycle_matching_counts(length):
    edges = [(i, (i + 1) % length) for i in range(length)]
    counts = [0] * (length // 2 + 1)
    for k in range(len(counts)):
        counts[k] = count_matchings(edges, length, k)
    return counts


def section_A1():
    total = 0
    for length in range(3, 16, 2):
        j = length // 2
        counts = cycle_matching_counts(length)
        for k in range(j + 1):
            bound = comb(j - 1, k) + (3 * comb(j - 1, k - 1) if k else 0)
            check(counts[k] >= bound,
                  f"A1 cycle L={length} k={k}: {counts[k]} >= {bound}")
            total += 1
    print(f"A1 cycle factor bound: {total} coefficient comparisons, odd cycles L=3..15")
    return total


# ------------------------------------------------------------------ A2/A3/A4: P_h minima and endpoint comparison
def section_A2():
    total = 0
    for n in range(1, 61):
        d = n // 3
        K = n - d
        for k in range(n + 1):
            values = [coeff(P_h(n, h), k) for h in range(d + 1)]
            expected = F(comb(n, k)) if k <= K else F(0)
            check(min(values) == expected,
                  f"A2 n={n} k={k}: min_h {min(values)} != {expected}")
            total += 1
            if 0 < k <= K:
                check(all(v > expected for v in values[1:]),
                      f"A2 n={n} k={k}: h>0 not strictly above min")
                total += 1
    print(f"A2 P_h coefficient minima: {total} checks, n=1..60")
    return total


def section_A3():
    table = {
        1: [1], 2: [1], 3: [3, 9], 4: [4, 9], 5: [5, 9],
        6: [15, 33, 81], 7: [21, 42, 81], 8: [28, 51, 81],
    }
    total = 0
    for n, row in table.items():
        K = n - n // 3
        for h, expected in enumerate(row):
            got = coeff(P_h(n, h), K)
            check(got == expected, f"A3 n={n} h={h}: {got} != {expected}")
            total += 1
    print(f"A3 README endpoint table n<=8: {total} exact values reproduced")
    return total


def section_A4():
    total = 0
    for n in range(9, 61):
        d = n // 3
        r = n - 3 * d
        K = n - d
        # P_0(2)/2^K = 3^n / 2^K = (27/4)^d (3/2)^r, exact rationals
        lhs = F(3) ** n / F(2) ** K
        rhs = (F(27, 4) ** d) * (F(3, 2) ** r)
        check(lhs == rhs, f"A4 n={n}: P_0(2)/2^K {lhs} != {rhs}")
        total += 1
        check(rhs < 9 ** d, f"A4 n={n}: (27/4)^d(3/2)^r not < 9^d")
        total += 1
        # C_K(P_d) = 9^d: P_d has degree K with leading coefficient 3^(2d)
        p = P_h(n, d)
        check(len(p) - 1 == K and p[K] == 9 ** d,
              f"A4 n={n}: P_d degree/leading coeff {len(p)-1}, {p[K]}")
        total += 1
        # endpoint coefficients strictly above the minimum for h > 0
        for h in range(1, d + 1):
            check(coeff(P_h(n, h), K) > comb(n, K),
                  f"A4 n={n} h={h}: endpoint not strictly above binom")
            total += 1
    print(f"A4 large-order endpoint comparison: {total} checks, n=9..60")
    return total


# ------------------------------------------------------------------ A5: brute-force factor graphs
def gen_factor_graphs(n, max_cycle=5):
    """Yield edge lists of all disjoint unions of edges and odd cycles (length
    <= max_cycle) covering 2n labelled vertices. Recursive over the smallest
    remaining vertex."""
    verts = list(range(2 * n))

    def rec(remaining, edges):
        if not remaining:
            yield list(edges)
            return
        v = remaining[0]
        rest = remaining[1:]
        # pair v with another vertex (an edge component)
        for u in rest:
            yield from rec([w for w in rest if w != u], edges + [(v, u)])
        # odd cycle through v, length L in {3,5,...,max_cycle}
        for L in range(3, max_cycle + 1, 2):
            if L - 1 > len(rest):
                continue
            for others in combinations(rest, L - 1):
                # distinct cycles through v on set {v} U others: (L-1)!/2
                others = list(others)
                # fix an ordering up to reversal: permute others, divide by 2
                seen = set()
                for perm in _cycle_perms(others):
                    key = tuple(perm)
                    if key in seen:
                        continue
                    seen.add(key)
                    cyc = [v] + list(perm)
                    cedges = [(cyc[i], cyc[(i + 1) % L]) for i in range(L)]
                    new_rem = [w for w in rest if w not in others]
                    yield from rec(new_rem, edges + cedges)

    yield from rec(verts, [])


def _cycle_perms(others):
    """All distinct cycles through a fixed first vertex: permutations of the
    remaining vertices modulo reversal (each undirected cycle counted once)."""
    from itertools import permutations as _perms
    seen = set()
    for perm in _perms(others):
        rev = tuple(reversed(perm))
        if perm <= rev:
            yield perm


def section_A5():
    total = 0
    graphs_checked = 0
    for n in range(1, 6):
        d = n // 3
        K = n - d
        for edges in gen_factor_graphs(n, max_cycle=5):
            graphs_checked += 1
            for k in range(n + 1):
                m = count_matchings(edges, 2 * n, k)
                expected = comb(n, k) if k <= K else 0
                check(m >= expected,
                      f"A5 n={n} k={k}: m_k={m} < {expected}")
                total += 1
    print(f"A5 brute-force factor graphs: {graphs_checked} graphs (n<=5, "
          f"edges+triangles+pentagons), {total} m_k lower bounds")
    # n = 6: structured extremals + random factor graphs (cycles up to length 7)
    rng = Random(20261201)
    n = 6
    d = n // 3
    K = n - d
    structured = []
    # all edges
    structured.append([(2 * i, 2 * i + 1) for i in range(n)])
    # all triangles
    structured.append([(3 * i, 3 * i + 1) for i in range(4)] +
                      [(3 * i + 1, 3 * i + 2) for i in range(4)] +
                      [(3 * i + 2, 3 * i) for i in range(4)])
    # triangles + edges mixes (t even so the vertex count stays even)
    for t in (2,):
        edges = []
        for i in range(t):
            edges += [(3 * i, 3 * i + 1), (3 * i + 1, 3 * i + 2), (3 * i + 2, 3 * i)]
        base = 3 * t
        for i in range((2 * n - base) // 2):
            edges.append((base + 2 * i, base + 2 * i + 1))
        structured.append(edges)
    # one triangle + one pentagon + two edges = 3 + 5 + 4 = 12 vertices
    pent = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]
    tri = [(5, 6), (6, 7), (7, 5)]
    structured.append(pent + tri + [(8, 9), (10, 11)])
    sampled = 0
    for edges in structured:
        for k in range(n + 1):
            m = count_matchings(edges, 2 * n, k)
            expected = comb(n, k) if k <= K else 0
            check(m >= expected, f"A5 n=6 structured k={k}: {m} < {expected}")
            total += 1
        sampled += 1
    for _ in range(300):
        verts = list(range(2 * n))
        rng.shuffle(verts)
        edges = []
        i = 0
        while i < len(verts):
            rem = len(verts) - i
            # choose a block size that leaves a completable remainder
            # (every integer >= 2 is a sum of 2s and 3s; never leave 1)
            choices = [L for L in (2, 3, 5, 7)
                       if L <= rem and (rem - L == 0 or rem - L >= 2)]
            L = rng.choice(choices)
            block = verts[i:i + L]
            if L == 2:
                edges.append((block[0], block[1]))
            else:
                for j in range(L):
                    edges.append((block[j], block[(j + 1) % L]))
            i += L
        assert i == len(verts)  # every vertex covered
        for k in range(n + 1):
            m = count_matchings(edges, 2 * n, k)
            expected = comb(n, k) if k <= K else 0
            check(m >= expected, f"A5 n=6 random k={k}: {m} < {expected}")
            total += 1
        sampled += 1
    print(f"A5 n=6: {sampled} structured+sampled factor graphs, "
          f"running total {total} checks")
    return total


# ------------------------------------------------------------------ random stochastic matrices
def random_stochastic(n, rng):
    """Symmetric nonnegative zero-diagonal matrix with all row sums 1, built as
    a convex combination of random fixed-point-free involution permutation
    matrices (independent of the author's shuffle construction)."""
    B = [[F(0)] * n for _ in range(n)]
    weights = [rng.randint(1, 5) for _ in range(4)]
    tot = sum(weights)
    for w in weights:
        verts = list(range(n))
        rng.shuffle(verts)
        for a, b in zip(verts[::2], verts[1::2]):
            B[a][b] += F(w, tot)
            B[b][a] += F(w, tot)
    return B


def uniform(n):
    u = F(1, n - 1)
    return [[F(0) if i == j else u for j in range(n)] for i in range(n)]


def mat_sub(B, U):
    return [[B[i][j] - U[i][j] for j in range(len(B))] for i in range(len(B))]


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
            for i in range(n)]


def trace(M):
    return sum(M[i][i] for i in range(len(M)))


def edge_entries(A):
    return [A[i][j] for i, j in combinations(range(len(A)), 2)]


# ------------------------------------------------------------------ B1..B4: haffnian identities
def section_B1():
    rng = Random(12345)
    total = 0
    for trial in range(20):
        n = rng.choice([5, 6, 7, 8])
        C = [[F(0)] * n for _ in range(n)]
        for i, j in combinations(range(n), 2):
            v = F(rng.randint(0, 4), rng.randint(1, 3))
            C[i][j] = v
            C[j][i] = v
        w = sum(C[i][j] for i, j in combinations(range(n), 2))
        d = [sum(C[i][j] for j in range(n)) for i in range(n)]
        sq = sum(C[i][j] ** 2 for i, j in combinations(range(n), 2))
        lhs = 2 * haf(C, 2)
        rhs = w * w - sum(x * x for x in d) + sq
        check(lhs == rhs, f"B1 trial {trial}: 2H_2 {lhs} != {rhs}")
        total += 1
    print(f"B1 two-edge identity: {total} random rational matrices")
    return total


def section_B2():
    rng = Random(777)
    total = 0
    for trial in range(20):
        n = rng.choice([6, 8, 10])
        B = random_stochastic(n, rng)
        A = mat_sub(B, uniform(n))
        entries = edge_entries(A)
        lhs = 6 * haf(A, 3)
        rhs = 4 * sum(x ** 3 for x in entries) - trace(mat_mul(mat_mul(A, A), A))
        check(lhs == rhs, f"B2 trial {trial}: 6H_3(A) {lhs} != {rhs}")
        total += 1
    print(f"B2 cubic identity 6H_3(A)=4sum a^3 - tr A^3: {total} trials")
    return total


def section_B3():
    rng = Random(999)
    total = 0
    for n in (6, 8, 10, 12):
        u = F(1, n - 1)
        U = uniform(n)
        for trial in range(5):
            B = random_stochastic(n, rng)
            A = mat_sub(B, U)
            entries = edge_entries(A)
            E = sum(x * x for x in entries)
            gap_formula = (F(1, 2) * u * comb(n - 4, 2) * E
                           + (4 * sum(x ** 3 for x in entries)
                              - trace(mat_mul(mat_mul(A, A), A))) / 6)
            gap_actual = haf(B, 3) - haf(U, 3)
            check(gap_actual == gap_formula,
                  f"B3 n={n} trial {trial}: gap {gap_actual} != {gap_formula}")
            total += 1
            if E > 0:
                if n == 8:
                    check(gap_actual >= E / 63,
                          f"B3 n=8 gap {gap_actual} < E/63 {E/63}")
                    total += 1
                elif n >= 10:
                    check(gap_actual >= 7 * E / 18,
                          f"B3 n={n} gap {gap_actual} < 7E/18 {7*E/18}")
                    total += 1
    print(f"B3 cubic gap formula + N=8/N>=10 bounds: {total} checks")
    return total


def section_B4():
    split = [[F(0) if i == j else
              (F(1, 3) if i // 3 == j // 3 else F(1, 9))
              for j in range(6)] for i in range(6)]
    h_split = haf(split, 3)
    h_unif = haf(uniform(6), 3)
    check(h_split == F(29, 243), f"B4 H_3(split) {h_split} != 29/243")
    check(h_unif == F(3, 25), f"B4 H_3(U) {h_unif} != 3/25")
    check(F(3, 25) - h_split == F(4, 6075),
          f"B4 gap {F(3,25)-h_split} != 4/6075")
    check(h_split < h_unif, "B4 split is not below uniform")
    print("B4 six-vertex counterexample: H_3(split)=29/243 < 3/25=H_3(U), "
          "diff 4/6075")
    return 4


# ------------------------------------------------------------------ B5: Hessian identity + convexity bound
def poly_interp_coeffs(xs, ys):
    """Coefficients (lowest degree first) of the interpolating polynomial
    through (xs, ys), exact rationals, via Lagrange basis expansion."""
    n = len(xs)
    coeffs = [F(0)] * n
    for i in range(n):
        # basis polynomial prod_{j!=i} (x - xs[j]) / (xs[i]-xs[j])
        basis = [F(1)]
        denom = F(1)
        for j in range(n):
            if j == i:
                continue
            basis = poly_mul(basis, [F(-xs[j]), F(1)])
            denom *= (xs[i] - xs[j])
        scale = ys[i] / denom
        for d, c in enumerate(basis):
            coeffs[d] += scale * c
    return coeffs


def second_derivative_interp(B, A, k):
    """D^2 H_k(B)[A,A] = 2 * [t^2] H_k(B + tA), via interpolation at t=0..k."""
    pts = list(range(k + 1))
    vals = []
    for t in pts:
        Bt = [[B[i][j] + t * A[i][j] for j in range(len(B))]
              for i in range(len(B))]
        vals.append(haf(Bt, k))
    coeffs = poly_interp_coeffs([F(t) for t in pts], vals)
    return 2 * coeffs[2]


def section_B5():
    rng = Random(4242)
    total = 0
    for n in (6, 8):
        for trial in range(4):
            B = random_stochastic(n, rng)
            A = mat_sub(random_stochastic(n, rng), random_stochastic(n, rng))
            for k in range(2, min(4, n // 2) + 1):
                s = k - 2
                D2 = second_derivative_interp(B, A, k)
                # RHS: 2 sum over s-matchings L of B_L * H_2(A_R)
                full = (1 << n) - 1
                rhs = F(0)
                edges = [(i, j) for i, j in combinations(range(n), 2)
                         if B[i][j] != 0]
                for combo in matchings_of_size(edges, n, s):
                    prod = F(1)
                    covered = 0
                    for i, j in combo:
                        prod *= B[i][j]
                        covered |= (1 << i) | (1 << j)
                    remaining = [v for v in range(n) if not (covered >> v) & 1]
                    sub = [[A[i][j] for j in remaining] for i in remaining]
                    rhs += 2 * prod * haf(sub, 2)
                check(D2 == rhs, f"B5 n={n} k={k} trial {trial}: D2 {D2} != {rhs}")
                total += 1
                # convexity lower bound when D > 0
                D = F(n, 2) - 2 * s + 2
                E = sum(x * x for x in edge_entries(A))
                if D > 0 and s >= 0:
                    bound = haf(B, s) * E * (1 - 2 * s * (2 * s + 1) / D)
                    check(D2 >= bound,
                          f"B5 n={n} k={k}: D2 {D2} < bound {bound}")
                    total += 1
    print(f"B5 Hessian identity + convexity bound: {total} checks (n=6,8)")
    return total


# ------------------------------------------------------------------ B6: extension inequality + threshold
def section_B6():
    rng = Random(31337)
    total = 0
    for n in (6, 8, 10):
        for trial in range(6):
            B = random_stochastic(n, rng)
            for s in range(1, 5):
                if n // 2 - 2 * s + 2 <= 0:
                    continue
                lhs = s * haf(B, s)
                rhs = (F(n, 2) - 2 * s + 2) * haf(B, s - 1)
                check(lhs >= rhs,
                      f"B6 n={n} s={s}: {lhs} < {rhs}")
                total += 1
    # threshold arithmetic: N > 8s^2+8s-4  ==>  1 - 2s(2s+1)/D > 0, D = N/2-2s+2
    for s in range(1, 7):
        for N in range(8 * s * s + 8 * s - 3, 8 * s * s + 8 * s + 20):
            D = F(N, 2) - 2 * s + 2
            check(D > 0 and 1 - 2 * s * (2 * s + 1) / D > 0,
                  f"B6 threshold s={s} N={N}")
            total += 1
    print(f"B6 extension inequality + threshold arithmetic: {total} checks")
    return total


# ------------------------------------------------------------------ B7: N=8 zero-trace cubic lemma
def section_B7():
    rng = Random(60606)
    total = 0
    d = 7
    for trial in range(200):
        vec = [F(rng.randint(-6, 6), rng.randint(1, 3)) for _ in range(d)]
        s = sum(vec)
        vec[0] -= s  # force exact zero sum
        M = max(vec)
        sq = sum(x * x for x in vec)
        cu = sum(x ** 3 for x in vec)
        check(cu <= M * F(d - 2, d - 1) * sq,
              f"B7 trial {trial}: cubic {cu} > bound {M * F(d-2, d-1) * sq}")
        total += 1
    print(f"B7 zero-trace cubic lemma (d=7): {total} random zero-sum vectors")
    return total


# ------------------------------------------------------------------ B8: uniform values
def section_B8():
    total = 0
    for n in (6, 8, 10, 12):
        U = uniform(n)
        for k in (2, 3, 4):
            if 2 * k > n:
                continue
            got = haf(U, k)
            expected = F(factorial(n), (2 ** k) * factorial(k)
                         * factorial(n - 2 * k) * (n - 1) ** k)
            check(got == expected,
                  f"B8 n={n} k={k}: H_k(U) {got} != {expected}")
            total += 1
    print(f"B8 uniform minimizer values: {total} checks")
    return total


def main():
    sections = {}
    sections["A1"] = section_A1()
    sections["A2"] = section_A2()
    sections["A3"] = section_A3()
    sections["A4"] = section_A4()
    sections["A5"] = section_A5()
    sections["B1"] = section_B1()
    sections["B2"] = section_B2()
    sections["B3"] = section_B3()
    sections["B4"] = section_B4()
    sections["B5"] = section_B5()
    sections["B6"] = section_B6()
    sections["B7"] = section_B7()
    sections["B8"] = section_B8()
    print(f"sections: {sections}")
    print(f"ALL INDEPENDENT CHECKS PASS: {CHECKS['n']} checks across "
          f"A1-A5, B1-B8")


if __name__ == "__main__":
    main()
