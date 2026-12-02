"""Independent replication of ARXC-30055 / NOELOO6 (PR #2902).

Written only from README.md / MINIMAX.md / SEIDEL.md in the merged submission.
No code from the author's check.py / sparse.py is imported or reused.
Exact integer / rational arithmetic throughout (own Faddeev-LeVerrier char poly,
own backtracking automorphisms, own matching enumeration, own bisection).
sympy is used ONLY to factor characteristic polynomials over QQ when counting
distinct Seidel eigenvalues.
"""
import itertools
import math
from fractions import Fraction

RESULTS = {}


def check(name, ok, detail=""):
    RESULTS[name] = (bool(ok), detail)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}: {detail}")
    if not ok:
        raise SystemExit(f"FAILED: {name}")


# ---------------------------------------------------------------- utilities
def matmul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def charpoly(A):
    """Faddeev-LeVerrier, exact integers. Returns coeffs [1, c1, ..., cn]."""
    n = len(A)
    M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    coeffs = [1]
    traces = []
    for k in range(1, n + 1):
        M = matmul(M, A)
        tr = sum(M[i][i] for i in range(n))
        traces.append(tr)
        total = sum(coeffs[j] * traces[k - 1 - j] for j in range(k))
        assert total % k == 0, "Newton identity not integral"
        coeffs.append(-total // k)
    return coeffs


def eval_poly(coeffs, x):
    v = Fraction(0)
    for c in coeffs:
        v = v * x + c
    return v


def _deriv_at(coeffs, x, k):
    """k-th derivative of the polynomial (coeffs descending) at x, exact."""
    n = len(coeffs) - 1
    total = Fraction(0)
    for i, c in enumerate(coeffs):
        d = n - i
        if d < k:
            continue
        total += c * (math.factorial(d) // math.factorial(d - k)) * x ** (d - k)
    return total


def _all_roots_below(coeffs, x):
    """True iff every (real) root of the polynomial is < x: for a real-rooted
    polynomial this is exactly that all Taylor coefficients at x are positive,
    i.e. p^{(k)}(x) > 0 for all k."""
    n = len(coeffs) - 1
    return all(_deriv_at(coeffs, x, k) > 0 for k in range(n + 1))


def largest_root_interval(coeffs, tol=Fraction(1, 2 ** 40)):
    """Largest real root of a monic real-rooted polynomial, by bisection on the
    monotone predicate 'all roots < x'."""
    lo, hi = Fraction(0), Fraction(1)
    while not _all_roots_below(coeffs, hi):
        hi *= 2
        assert hi < 10 ** 6
    assert not _all_roots_below(coeffs, lo), "largest root should exceed 0"
    while hi - lo > tol:
        mid = (lo + hi) / 2
        if _all_roots_below(coeffs, mid):
            hi = mid
        else:
            lo = mid
    return lo, hi


def spectral_radius(A):
    """True spectral radius: max(largest root, -smallest root). The smallest
    root is found as the largest root of p(-x) (normalized to monic)."""
    cp = charpoly(A)
    lo1, hi1 = largest_root_interval(cp)
    n = len(cp) - 1
    cp_neg = [c if (n - i) % 2 == 0 else -c for i, c in enumerate(cp)]
    if cp_neg[0] < 0:
        cp_neg = [-c for c in cp_neg]
    lo2, hi2 = largest_root_interval(cp_neg)
    return max(lo1, lo2), max(hi1, hi2)


def radius_lt(r1, r2):
    """Decide interval comparison; refine by re-bisecting is unnecessary here
    because callers pass tight intervals and check disjointness first."""
    return r1[1] < r2[0]


def signed_matrix(n, edges):
    A = [[0] * n for _ in range(n)]
    for u, v, s in edges:
        A[u][v] = A[v][u] = s
    return A


def unsigned_rows(n, edges):
    rows = [0] * n
    for u, v in edges:
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return rows


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def connected(rows):
    n = len(rows)
    seen = {0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in bits(rows[i]):
            if j not in seen:
                seen.add(j)
                stack.append(j)
    return len(seen) == n


def bipartite(rows):
    n = len(rows)
    color = {0: 0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in bits(rows[i]):
            if j not in color:
                color[j] = 1 - color[i]
                stack.append(j)
            elif color[j] == color[i]:
                return False
    return True


def automorphisms(rows):
    """All adjacency-preserving permutations, backtracking over degree classes."""
    n = len(rows)
    degs = [r.bit_count() for r in rows]
    order = sorted(range(n), key=lambda i: degs[i])
    image = {}
    used = set()

    def consistent(i, j):
        for u, v in image.items():
            if ((rows[i] >> u) & 1) != ((rows[j] >> v) & 1):
                return False
        return True

    def rec(k):
        if k == n:
            yield tuple(image[i] for i in range(n))
            return
        i = order[k]
        for j in range(n):
            if j in used or degs[j] != degs[i]:
                continue
            if not consistent(i, j):
                continue
            image[i] = j
            used.add(j)
            yield from rec(k + 1)
            del image[i]
            used.remove(j)

    yield from rec(0)


def spanning_tree(rows):
    n = len(rows)
    seen, tree = {0}, set()
    stack = [0]
    while stack:
        i = stack.pop()
        for j in bits(rows[i]):
            if j not in seen:
                seen.add(j)
                stack.append(j)
                tree.add((min(i, j), max(i, j)))
    return tree


def normalized_signings(rows):
    """All signings with the spanning tree all-positive (one per switching class)."""
    n = len(rows)
    tree = spanning_tree(rows)
    chords = [(i, j) for i in range(n) for j in bits(rows[i])
              if i < j and (i, j) not in tree]
    for mask in range(1 << len(chords)):
        neg = {chords[k] for k in range(len(chords)) if mask >> k & 1}
        A = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in bits(rows[i]):
                if i < j:
                    s = -1 if (i, j) in neg else 1
                    A[i][j] = A[j][i] = s
        yield A


def spectrum_symmetric(A):
    cp = charpoly(A)
    return all(cp[k] == 0 for k in range(1, len(cp), 2))


def sign_symmetric(A, rows):
    """True if some automorphism + vertex switches carry A to -A."""
    n = len(A)
    for phi in automorphisms(rows):
        # propagate switches: s_0 = 1; edge (i,j): s_j = -A[i][j]*A[phi[i]][phi[j]]*s_i
        s = {0: 1}
        stack = [0]
        ok = True
        while stack and ok:
            i = stack.pop()
            for j in range(n):
                if A[i][j] == 0:
                    continue
                val = -A[i][j] * A[phi[i]][phi[j]] * s[i]
                if j in s:
                    if s[j] != val:
                        ok = False
                        break
                else:
                    s[j] = val
                    stack.append(j)
        if ok and len(s) == n:
            return True
    return False


def is_counterexample(A, rows):
    """Symmetric spectrum but no sign symmetry."""
    return spectrum_symmetric(A) and not sign_symmetric(A, rows)


# ================================================================ A1: orders 1-5
def section_a1():
    counts = {}
    for n in range(1, 6):
        pairs = [(i, j) for j in range(n) for i in range(j)]
        total = 0
        bad = 0
        for mask in range(1 << len(pairs)):
            edges = [pairs[k] for k in range(len(pairs)) if mask >> k & 1]
            rows = unsigned_rows(n, edges)
            if not connected(rows):
                continue
            for A in normalized_signings(rows):
                total += 1
                if is_counterexample(A, rows):
                    bad += 1
        counts[n] = total
        check(f"A1-order-{n}-no-example", bad == 0,
              f"{total} labeled normalized signatures checked, {bad} counterexamples")
    check("A1-signature-counts", counts == {1: 1, 2: 1, 3: 5, 4: 78, 5: 3453},
          f"counts {counts} (author's sparse.py prints the same)")


# ================================================================ A2: orders 6,7, n+1 edges
def triangles_of(rows):
    n = len(rows)
    tris = []
    for i in range(n):
        for j in bits(rows[i]):
            if j <= i:
                continue
            common = rows[i] & rows[j]
            for k in bits(common):
                if k > j:
                    tris.append((i, j, k))
    return tris


def section_a2():
    for n in (6, 7):
        pairs = [(i, j) for j in range(n) for i in range(j)]
        tested_graphs = 0
        tested_signings = 0
        tri_survivors = 0
        bad = 0
        for combo in itertools.combinations(range(len(pairs)), n + 1):
            edges = [pairs[k] for k in combo]
            rows = unsigned_rows(n, edges)
            if not connected(rows) or bipartite(rows):
                continue
            tested_graphs += 1
            tris = triangles_of(rows)
            for A in normalized_signings(rows):
                tested_signings += 1
                # tr(A^3) = 6 * sum over triangles of sign product; must vanish
                if tris and sum(A[i][j] * A[j][k] * A[k][i] for i, j, k in tris) != 0:
                    continue
                tri_survivors += 1
                if is_counterexample(A, rows):
                    bad += 1
        check(f"A2-order-{n}-no-example", bad == 0,
              f"{tested_graphs} connected non-bipartite {n+1}-edge graphs, "
              f"{tested_signings} signings, {tri_survivors} passed triangle filter, {bad} bad")


# ================================================================ A3: order 9, core + leaves
def simple_cycles(rows):
    """All simple cycles (as frozensets of vertices) of a small graph, via DFS."""
    n = len(rows)
    cycles = set()
    for start in range(n):
        stack = [(start, [start], {start})]
        while stack:
            v, path, seen = stack.pop()
            for w in bits(rows[v]):
                if w == start and len(path) >= 3:
                    cycles.add(frozenset(path))
                elif w > start and w not in seen:
                    stack.append((w, path + [w], seen | {w}))
    return cycles


def matching_poly(rows, subset):
    """Matching counts m_j for the induced subgraph on `subset`, by brute force
    over edge subsets (independent of any DP). Returns tuple (m_0, m_1, ...)."""
    verts = list(bits(subset))
    idx = {v: k for k, v in enumerate(verts)}
    edges = []
    for a in verts:
        for b in bits(rows[a]):
            if b in idx and a < b:
                edges.append((idx[a], idx[b]))
    m = [0] * (len(verts) // 2 + 1)
    for mask in range(1 << len(edges)):
        used = 0
        ok = True
        k = 0
        for e in range(len(edges)):
            if mask >> e & 1:
                u, v = edges[e]
                if used >> u & 1 or used >> v & 1:
                    ok = False
                    break
                used |= (1 << u) | (1 << v)
                k += 1
        if ok:
            m[k] += 1
    return tuple(m)


def exchanges_cycles(rows, C, D):
    """An automorphism of rows mapping vertex set C onto D (as sets)."""
    n = len(rows)
    degs = [r.bit_count() for r in rows]
    target = [1 if i in D else 0 for i in range(n)]
    source = [1 if i in C else 0 for i in range(n)]
    order = sorted(range(n), key=lambda i: (source[i], degs[i]))
    image = {}
    used = set()

    def consistent(i, j):
        if source[i] != target[j]:
            return False
        for u, v in image.items():
            if ((rows[i] >> u) & 1) != ((rows[j] >> v) & 1):
                return False
        return True

    def rec(k):
        if k == n:
            return True
        i = order[k]
        for j in range(n):
            if j in used or degs[j] != degs[i] or not consistent(i, j):
                continue
            image[i] = j
            used.add(j)
            if rec(k + 1):
                return True
            del image[i]
            used.remove(j)
        return False

    return rec(0)


def theta_core(a, b, c):
    """Three paths of a,b,c edges between vertices 0 and 1."""
    edges = []
    nxt = 2
    for L in (a, b, c):
        path = [0] + list(range(nxt, nxt + L - 1)) + [1]
        nxt += L - 1
        edges.extend(zip(path, path[1:]))
    return edges, nxt


def section_a3():
    n = 9
    cores = []  # (edges, n_core_vertices)
    # theta cores: path lengths a,b,c >= 1
    for a in range(1, n):
        for b in range(a, n):
            for c in range(b, n):
                if a + b + c - 1 > n:
                    break
                edges, nv = theta_core(a, b, c)
                cores.append((edges, nv))
    # figure-eight: two odd cycles sharing one vertex
    for L in range(3, n + 1, 2):
        if 2 * L - 1 > n:
            break
        left = list(range(L))
        right = [0] + list(range(L, 2 * L - 1))
        edges = list(zip(left, left[1:] + left[:1])) + list(zip(right, right[1:] + right[:1]))
        cores.append((edges, 2 * L - 1))
    # dumbbell: two odd cycles joined by a path of d >= 1 edges
    for L in range(3, n + 1, 2):
        for d in range(1, n):
            if 2 * L + d - 1 > n:
                break
            left = list(range(L))
            right = list(range(L, 2 * L))
            bridge = [0] + list(range(2 * L, 2 * L + d - 1)) + [L]
            edges = (list(zip(left, left[1:] + left[:1]))
                     + list(zip(right, right[1:] + right[:1]))
                     + list(zip(bridge, bridge[1:])))
            cores.append((edges, 2 * L + d - 1))

    # attach leaves one at a time (all histories), dedup by labeled adjacency
    seen_graphs = set()
    equalities = 0
    violations = 0

    def add_leaves(rows, target):
        if len(rows) == target:
            yield rows
            return
        k = len(rows)
        for parent in range(k):
            child = list(rows)
            child[parent] |= 1 << k
            child.append(1 << parent)
            yield from add_leaves(tuple(child), target)

    for edges, nv in cores:
        rows0 = tuple(unsigned_rows(nv, edges))
        for rows in add_leaves(rows0, n):
            if rows in seen_graphs:
                continue
            seen_graphs.add(rows)
            cycles = [c for c in simple_cycles(rows) if len(c) % 2 == 1]
            full = (1 << n) - 1
            for C, D in itertools.combinations(cycles, 2):
                if len(C) != len(D):
                    continue
                mC = matching_poly(rows, full ^ sum(1 << i for i in C))
                mD = matching_poly(rows, full ^ sum(1 << i for i in D))
                if mC == mD:
                    equalities += 1
                    if not exchanges_cycles(rows, C, D):
                        violations += 1
    check("A3-order-9-exclusion", violations == 0,
          f"{len(seen_graphs)} distinct labeled graphs from {len(cores)} cores, "
          f"{equalities} matching-polynomial equalities, all admit a cycle exchange, "
          f"{violations} violations")


# ================================================================ A4: constructions
def section_a4():
    # n=6 base example (README): positive 04,05,15,23,35,45; negative 12,34
    base = signed_matrix(6, [(0, 4, 1), (0, 5, 1), (1, 5, 1), (2, 3, 1),
                              (3, 5, 1), (4, 5, 1), (1, 2, -1), (3, 4, -1)])
    check("A4-n6-charpoly", charpoly(base) == [1, 0, -8, 0, 17, 0, -9],
          f"char poly {charpoly(base)}")
    deleted = [[v for j, v in enumerate(row) if j != 2] for i, row in enumerate(base) if i != 2]
    check("A4-n6-deletion-charpoly", charpoly(deleted) == [1, 0, -6, 0, 6, 0],
          f"deletion char poly {charpoly(deleted)}")
    rows6 = unsigned_rows(6, [(0, 4), (0, 5), (1, 5), (2, 3), (3, 5), (4, 5), (1, 2), (3, 4)])
    check("A4-n6-not-sign-symmetric", not sign_symmetric(base, rows6),
          "no automorphism+switch carries the signing to its negative")
    check("A4-n6-edges", sum(r.bit_count() for r in rows6) // 2 == 8, "8 = n+2 edges")

    # pendant extensions at vertex 2: path of length 1 (n=7) and 3 (n=9)
    for h, nn in ((1, 7), (3, 9)):
        edges = [(0, 4, 1), (0, 5, 1), (1, 5, 1), (2, 3, 1), (3, 5, 1), (4, 5, 1),
                 (1, 2, -1), (3, 4, -1)]
        tail = [2] + list(range(6, 6 + h))
        edges += [(tail[i], tail[i + 1], 1) for i in range(h)]
        A = signed_matrix(nn, edges)
        rows = unsigned_rows(nn, [(u, v) for u, v, _ in edges])
        check(f"A4-extension-n{nn}-symmetric", spectrum_symmetric(A),
              f"char poly {charpoly(A)}")
        check(f"A4-extension-n{nn}-not-sign-symmetric", not sign_symmetric(A, rows),
              "no sign reversal")
        check(f"A4-extension-n{nn}-edges", sum(r.bit_count() for r in rows) // 2 == nn + 2,
              f"{nn+2} edges")

    # n=8 bow: two triangles joined by bridge ab, leaves at a and at a vertex
    # of the other triangle distinct from b
    bow = [(0, 1, 1), (1, 2, 1), (2, 0, 1), (3, 4, 1), (4, 5, 1), (5, 3, -1),
           (0, 3, 1), (0, 6, 1), (4, 7, 1)]
    A = signed_matrix(8, bow)
    rows = unsigned_rows(8, [(u, v) for u, v, _ in bow])
    check("A4-n8-symmetric", spectrum_symmetric(A), f"char poly {charpoly(A)}")
    check("A4-n8-not-sign-symmetric", not sign_symmetric(A, rows), "no sign reversal")
    check("A4-n8-edges", sum(r.bit_count() for r in rows) // 2 == 9, "9 = n+1 edges")

    # n=10 theta: paths 2,3,3 between u,v; leaves on the two length-3 arms;
    # one extra path vertex at u (h=1). README's theta edge list + tail.
    theta = [(0, 2, 1), (2, 1, 1), (0, 3, 1), (3, 4, 1), (4, 1, 1),
             (0, 5, 1), (5, 6, 1), (6, 1, 1), (3, 7, 1), (6, 8, 1), (0, 9, 1)]
    # signs: opposite on the two odd cycles; the two length-3 arms carry the
    # cycles 0-3-4-1-2-0 and 0-5-6-1-2-0; flip one arm's middle edge sign.
    theta = [(u, v, -1 if (u, v) == (5, 6) else s) for u, v, s in theta]
    A = signed_matrix(10, theta)
    rows = unsigned_rows(10, [(u, v) for u, v, _ in theta])
    check("A4-n10-symmetric", spectrum_symmetric(A), f"char poly {charpoly(A)}")
    check("A4-n10-not-sign-symmetric", not sign_symmetric(A, rows), "no sign reversal")
    check("A4-n10-edges", sum(r.bit_count() for r in rows) // 2 == 11, "11 = n+1 edges")


# ================================================================ A5: book graphs
def book_signed_matrix(m, t):
    """Book B_m: central edge (0,1) + m pages (vertex 2+i joined to 0 and 1).
    Central edge and one incidence per page are +1; remaining signs sum to t."""
    n = m + 2
    edges = [(0, 1, 1)]
    # s_i = +1 for (m+t)/2 pages, -1 for the rest
    npos = (m + t) // 2
    for i in range(m):
        edges.append((0, 2 + i, 1))
        edges.append((1, 2 + i, 1 if i < npos else -1))
    return signed_matrix(n, edges)


def book_unsigned_matrix(m):
    n = m + 2
    edges = [(0, 1)] + [(0, 2 + i) for i in range(m)] + [(1, 2 + i) for i in range(m)]
    A = [[0] * n for _ in range(n)]
    for u, v in edges:
        A[u][v] = A[v][u] = 1
    return A


def strict_target_fails(m):
    """Exact integer test of rho_sigma < 2*sqrt(rho_G - 1), with
    rho_sigma = (1+sqrt(A))/2, A = 1+4(m+|t|), |t| = m mod 2 (optimal),
    rho_G = (1+sqrt(B))/2, B = 1+8m. Returns True if the target FAILS."""
    t = m % 2
    A_ = 1 + 4 * (m + t)
    B_ = 1 + 8 * m
    # rho_sigma^2 < 4(rho_G - 1)  <=>  8*sqrt(B) - 2*sqrt(A) > 9 + A
    # square once: 64B + 4A - 32*sqrt(AB) > (9+A)^2
    L = 64 * B_ + 4 * A_ - (9 + A_) ** 2
    if L <= 0:
        return True  # inequality false -> target fails
    return not (L * L > 1024 * A_ * B_)


def section_a5():
    fails = []
    for m in range(1, 18):
        t = m % 2
        # verify the closed-form radii against my own char poly + bisection
        A = book_signed_matrix(m, t)
        lo, hi = spectral_radius(A)
        form = (1 + math.sqrt(1 + 4 * (m + t))) / 2
        assert lo <= form <= hi, f"m={m}: closed form {form} outside [{lo}, {hi}]"
        G = book_unsigned_matrix(m)
        glo, ghi = spectral_radius(G)
        gform = (1 + math.sqrt(1 + 8 * m)) / 2
        assert glo <= gform <= ghi, f"m={m}: unsigned form {gform} outside [{glo}, {ghi}]"
        if strict_target_fails(m):
            fails.append(m)
    check("A5-book-failure-set", fails == [1, 15, 17],
          f"strict target rho_sigma < 2*sqrt(rho_G - 1) fails exactly at m={fails}")
    # m >= 18 analytic range, same exact integer test
    fails_big = [m for m in range(18, 51) if strict_target_fails(m)]
    check("A5-book-fails-m>=18", fails_big == list(range(18, 51)),
          f"fails at all m=18..50: {len(fails_big)} values")
    # tree obstruction: star K1,3, any signing switches to all-positive;
    # radius is sqrt(3); the strict target u < 2*sqrt(u-1) needs u^2 < 4(u-1),
    # i.e. (u-2)^2 < 0, impossible. For u = sqrt(3): 49 >= 48 proves it.
    star = signed_matrix(4, [(0, 1, -1), (0, 2, 1), (0, 3, -1)])
    lo, hi = spectral_radius(star)
    star_pos = signed_matrix(4, [(0, 1, 1), (0, 2, 1), (0, 3, 1)])
    check("A5-tree-obstruction",
          charpoly(star) == [1, 0, -3, 0, 0] and lo * lo < 3 < hi * hi
          and charpoly(star_pos) == charpoly(star) and 49 >= 48,
          f"star radius sqrt(3) (interval [{float(lo):.6f}, {float(hi):.6f}]), "
          f"char poly {charpoly(star)}; switching-invariant; "
          f"7 >= 4*sqrt(3) (49>=48), so sqrt(3) < 2*sqrt(sqrt(3)-1) is false")


# ================================================================ A6: Seidel
def seidel_matrix(n, edges):
    A = [[0] * n for _ in range(n)]
    for u, v in edges:
        A[u][v] = A[v][u] = 1
    return [[0 if i == j else (-1 if A[i][j] else 1) for j in range(n)] for i in range(n)]


def chain_graph(sizes_s, sizes_t):
    """Chain graph: blocks X1,Y1,...,Xk,Yk; X_i joined to Y_j iff i <= j."""
    k = len(sizes_s)
    blocks = []
    for i in range(k):
        blocks.append(("X", i, sizes_s[i]))
        blocks.append(("Y", i, sizes_t[i]))
    verts = []
    for kind, i, sz in blocks:
        verts += [(kind, i)] * sz
    n = len(verts)
    edges = []
    for a in range(n):
        for b in range(a + 1, n):
            ka, ia = verts[a]
            kb, ib = verts[b]
            if ka == "X" and kb == "Y" and ia <= ib:
                edges.append((a, b))
            elif ka == "Y" and kb == "X" and ib <= ia:
                edges.append((a, b))
    return n, edges, verts


def distinct_eigenvalues(A):
    import sympy as sp
    x = sp.Symbol("x")
    cp = charpoly(A)
    poly = sum(c * x ** (len(cp) - 1 - i) for i, c in enumerate(cp))
    fac = sp.factor_list(poly, domain=sp.QQ)
    return sum(sp.Poly(f, x).degree() for f, _ in fac[1])


def section_a6():
    # order-15 chain: blocks 1,5,5,4 ; switch on X1|Y1 = first six vertices
    n, edges, verts = chain_graph([1, 5], [5, 4])
    assert n == 15
    switched = set()
    for a, b in edges:
        sa, sb = (a < 6), (b < 6)
        if sa ^ sb:
            continue  # edge removed by switching
        switched.add((a, b))
    # after switching, edges are: pairs with equal switch state
    # rebuild: edge present iff (original edge) XOR (switch states differ)
    final = set()
    for a in range(n):
        for b in range(a + 1, n):
            orig = (a, b) in edges or (b, a) in edges
            if orig ^ ((a < 6) ^ (b < 6)):
                final.add((a, b))
    rows = unsigned_rows(n, list(final))
    degs = sorted(r.bit_count() for r in rows)
    check("A6-switch-regular-10", degs == [10] * 15, f"degrees {set(degs)}")
    # parts after switching: X1|Y2, Y1, X2  -> sizes 5,5,5; complete tripartite?
    parts = [0] + [1] * 5 + [2] * 5 + [3] * 4  # original block index
    newpart = [p % 3 for p in parts]  # X1(0)|Y2(3)->0, Y1(1)->1, X2(2)->2
    ok = True
    for a in range(n):
        for b in range(a + 1, n):
            should = newpart[a] != newpart[b]
            got = (a, b) in final
            if should != got:
                ok = False
    check("A6-switch-is-K555", ok, "switched graph is K_{5,5,5}")
    S = seidel_matrix(n, list(final))
    cp = charpoly(S)
    import sympy as sp
    x = sp.Symbol("x")
    poly = sum(c * x ** (len(cp) - 1 - i) for i, c in enumerate(cp))
    fac = sp.factor_list(poly, domain=sp.QQ)
    got = sorted((str(f.as_expr()), e) for f, e in fac[1])
    check("A6-seidel-spectrum-K555",
          got == [("x + 1", 12), ("x + 6", 1), ("x - 9", 2)],
          f"Seidel char poly factors: {got} (roots -1 x12, -6 x1, 9 x2)")
    # verify the claimed eigenvalues directly
    for lam, mult in ((-6, 1), (9, 2), (-1, 12)):
        assert eval_poly(cp, Fraction(lam)) == 0, f"{lam} not a root"
    check("A6-seidel-eigenvalues", True, "eigenvalues -6 (x1), 9 (x2), -1 (x12) all roots")

    # chain-family classification: k=2 with s1+t2 = t1 = s2 -> 3 eigenvalues
    cases = [
        ([1, 5], [5, 4], 3, "k=2, 1+4=5=5 (order-15 case)"),
        ([2, 3], [3, 1], 3, "k=2, 2+1=3=3 (K333)"),
        ([1, 2], [2, 4], None, "k=2, 1+4=5 != 2 (not equal)"),
        ([1, 1, 1], [1, 1, 1], None, "k=3"),
    ]
    for s, t, expect, label in cases:
        nn, ee, _ = chain_graph(s, t)
        S = seidel_matrix(nn, ee)
        d = distinct_eigenvalues(S)
        if expect is None:
            check(f"A6-chain-{label}", d != 3, f"{d} distinct Seidel eigenvalues (not 3)")
        else:
            check(f"A6-chain-{label}", d == expect, f"{d} distinct Seidel eigenvalues")


# ================================================================ A7: minimax petals + hub
def cycle_edges(vertices, sign_product):
    """A cycle on the given vertices with the given sign product: all edges +1
    except the last edge, which carries the product."""
    edges = []
    m = len(vertices)
    for i in range(m):
        u, v = vertices[i], vertices[(i + 1) % m]
        s = sign_product if i == m - 1 else 1
        edges.append((u, v, s))
    return edges


def petal_graph(L, outer_signs):
    """Central L-cycle (product +1) with an L-cycle attached at each vertex."""
    edges = cycle_edges(list(range(L)), 1)
    nxt = L
    for v in range(L):
        petal = [v] + list(range(nxt, nxt + L - 1))
        nxt += L - 1
        edges += cycle_edges(petal, outer_signs[v])
    return nxt, edges


def section_a7():
    for L in (3, 5):
        # Petal permutations are graph automorphisms, so the spectrum depends
        # only on the NUMBER of negative outer cycles; test one rep per count.
        radii = {}
        for kneg in range(L + 1):
            outer = [-1] * kneg + [1] * (L - kneg)
            n, edges = petal_graph(L, outer)
            A = signed_matrix(n, edges)
            radii[kneg] = spectral_radius(A)
        best = min(radii.values(), key=lambda r: r[1])
        best_keys = [k for k, r in radii.items() if r[0] <= best[1] and r[1] >= best[0]]
        check(f"A7-petal-L{L}-unique-minimizer", best_keys == [L],
              f"unique minimizer (up to switching/negation) is all {L} outers negative; "
              f"radii by #negative: { {k: (str(r[0]), str(r[1])) for k, r in radii.items()} }")
        if L == 3:
            n, edges = petal_graph(3, [-1, -1, -1])
            A = signed_matrix(n, edges)
            cp = charpoly(A)
            # (1+sqrt(17))/2 is a root iff cp mod (x^2 - x - 4) == 0
            import sympy as sp
            x = sp.Symbol("x")
            poly = sum(c * x ** (len(cp) - 1 - i) for i, c in enumerate(cp))
            rem = sp.rem(poly, x ** 2 - x - 4, domain=sp.QQ)
            check("A7-petal-L3-radius-exact", rem == 0,
                  f"char poly divisible by x^2-x-4, so radius is (1+sqrt(17))/2")
    # hub bouquet: two triangles sharing one hub; paired signs must minimize
    n = 5
    c1 = cycle_edges([0, 1, 2], 1)
    c2 = cycle_edges([0, 3, 4], 1)
    base_edges = c1 + c2
    best = None
    results = {}
    for mask in range(1 << len(base_edges)):
        edges = [(u, v, -1 if mask >> k & 1 else 1) for k, (u, v, _) in enumerate(base_edges)]
        A = signed_matrix(n, edges)
        r = spectral_radius(A)
        # cycle products: product of signs around each triangle
        p1 = math.prod(s for u, v, s in edges[:3])
        p2 = math.prod(s for u, v, s in edges[3:])
        results[mask] = (r, p1, p2)
        if best is None or r[1] < best[1]:
            best = r
    minimizers = [m for m, (r, p1, p2) in results.items() if r[0] <= best[1] and r[1] >= best[0]]
    paired = all(results[m][1] == -results[m][2] for m in minimizers)
    nonpaired_min = [m for m, (r, p1, p2) in results.items()
                     if p1 == p2 and r[0] <= best[1] and r[1] >= best[0]]
    check("A7-hub-paired-optimal", paired and not nonpaired_min,
          f"min radius attained exactly by opposite-sign pairs "
          f"({len(minimizers)} minimizers among 64 signings; "
          f"all minimizers paired: {paired}; unpaired minimizers: {len(nonpaired_min)})")


if __name__ == "__main__":
    section_a1()
    section_a2()
    section_a3()
    section_a4()
    section_a5()
    section_a6()
    section_a7()
    print(f"\nALL INDEPENDENT CHECKS PASS: {len(RESULTS)} checks across A1-A7")
    import json
    json.dump({k: {"pass": v[0], "detail": v[1]} for k, v in RESULTS.items()},
              open("replication_results.json", "w"), indent=1)
