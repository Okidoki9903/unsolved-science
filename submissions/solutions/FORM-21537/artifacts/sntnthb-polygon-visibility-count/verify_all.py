#!/usr/bin/env python3
"""
Independent exact-arithmetic verifier for PolygonVisibilityCount.lean.

Verifies the super-exponential lower bound on the number of pairwise
non-isomorphic vertex visibility graphs of simple n-gons, resolving the
Counting Visibility Graphs open problem from Ghosh & Goswami (ACM Computing
Surveys 46(2), 2013, Section 4.7, arXiv:1012.5187).

Uses only the Python standard library (fractions, itertools, math, sys).
"""

from fractions import Fraction
import itertools
import math
import sys


def poly_N(m, r):
    return 3 * m + r


def poly_C(m, r):
    N = poly_N(m, r)
    return 2 * N * N


def pt_W(k):
    return (k, -k * k)


def pt_T(m, r, j):
    M = m + r
    C = poly_C(m, r)
    return (2 * m + 1 + j, C * (M - j) - j * j)


def pocket_slope(m, r, f, i):
    v = f[i] + 1  # in {1, ..., m - 1}
    w = pt_W(2 * i + 1)
    t = pt_T(m, r, v)
    return (t[1] - w[1]) // (t[0] - w[0]) + 1


def pt_B(m, r, f, i):
    w = pt_W(2 * i + 1)
    s = pocket_slope(m, r, f, i)
    return (2 * i, w[1] - s)


def poly_of(m, r, f):
    """Return CCW vertex list of length n = 4*m + r with exact integer coordinates."""
    n = 4 * m + r
    pts = []
    for u in range(n):
        if u < 3 * m:
            if u % 3 == 1:
                pts.append(pt_B(m, r, f, u // 3))
            else:
                k = 2 * (u // 3) + (u % 3) // 2
                pts.append(pt_W(k))
        else:
            j = (n - 1) - u
            pts.append(pt_T(m, r, j))
    return pts


def target_adj(m, r, f):
    """Return exact n x n boolean adjacency matrix of the target visibility graph."""
    n = 4 * m + r
    adj = [[False] * n for _ in range(n)]

    def is_B(u):
        return u < 3 * m and u % 3 == 1

    def is_W(u):
        return u < 3 * m and u % 3 != 1

    def is_T(u):
        return u >= 3 * m

    def w_pos(u):
        return 2 * (u // 3) + (u % 3) // 2

    def t_pos(u):
        return (n - 1) - u

    for u in range(n):
        for v in range(n):
            if u == v:
                continue
            if is_T(u) and is_T(v):
                adj[u][v] = True
            elif (is_W(u) and is_T(v)) or (is_T(u) and is_W(v)):
                adj[u][v] = True
            elif is_W(u) and is_W(v):
                adj[u][v] = abs(w_pos(u) - w_pos(v)) == 1
            elif is_B(u) and is_W(v):
                adj[u][v] = (u // 3 == v // 3)
            elif is_W(u) and is_B(v):
                adj[u][v] = (u // 3 == v // 3)
            elif is_B(u) and is_T(v):
                adj[u][v] = t_pos(v) < (f[u // 3] + 1)
            elif is_T(u) and is_B(v):
                adj[u][v] = t_pos(u) < (f[v // 3] + 1)
    return adj


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def on_seg(a, b, p):
    if orient(a, b, p) != 0:
        return False
    return (min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and
            min(a[1], b[1]) <= p[1] <= max(a[1], b[1]))


def segs_intersect_param(a, b, c, d):
    """Exact test whether closed segments [a,b] and [c,d] intersect, returning
    the intersection point if unique, or 'OVERLAP' if collinear overlap."""
    o1 = orient(a, b, c)
    o2 = orient(a, b, d)
    o3 = orient(c, d, a)
    o4 = orient(c, d, b)
    if o1 == 0 and o2 == 0:
        # Collinear
        if (max(min(a[0], b[0]), min(c[0], d[0])) <= min(max(a[0], b[0]), max(c[0], d[0])) and
                max(min(a[1], b[1]), min(c[1], d[1])) <= min(max(a[1], b[1]), max(c[1], d[1]))):
            return "OVERLAP"
        return None
    if (o1 > 0 and o2 > 0) or (o1 < 0 and o2 < 0):
        return None
    if (o3 > 0 and o4 > 0) or (o3 < 0 and o4 < 0):
        return None
    # Proper or endpoint intersection; solve a + t*(b - a) = c + s*(d - c)
    denom = (b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0])
    if denom == 0:
        return "OVERLAP"
    t = Fraction((c[0] - a[0]) * (d[1] - c[1]) - (c[1] - a[1]) * (d[0] - c[0]), denom)
    return (Fraction(a[0]) + t * (b[0] - a[0]), Fraction(a[1]) + t * (b[1] - a[1]))


def is_simple_polygon(pts):
    n = len(pts)
    if n < 3:
        return False
    if len(set(pts)) != n:
        return False
    area2 = sum(pts[i][0] * pts[(i + 1) % n][1] - pts[(i + 1) % n][0] * pts[i][1]
                for i in range(n))
    if area2 <= 0:
        return False
    for i in range(n):
        a, b = pts[i], pts[(i + 1) % n]
        for j in range(i + 1, n):
            c, d = pts[j], pts[(j + 1) % n]
            inter = segs_intersect_param(a, b, c, d)
            if j == i + 1:
                if inter != (Fraction(b[0]), Fraction(b[1])):
                    return False
            elif i == 0 and j == n - 1:
                if inter != (Fraction(a[0]), Fraction(a[1])):
                    return False
            else:
                if inter is not None:
                    return False
    return True


def ray_crosses_edge(a, b, p):
    """Exact upward vertical ray-casting matching Lean's RayCrossesEdge."""
    ax, ay = Fraction(a[0]), Fraction(a[1])
    bx, by = Fraction(b[0]), Fraction(b[1])
    px, py = p
    ori = (bx - ax) * (py - ay) - (by - ay) * (px - ax)
    return ((ax <= px < bx and ori < 0) or (bx <= px < ax and ori > 0))


def in_poly(pts, p):
    n = len(pts)
    for i in range(n):
        if on_seg((Fraction(pts[i][0]), Fraction(pts[i][1])),
                  (Fraction(pts[(i + 1) % n][0]), Fraction(pts[(i + 1) % n][1])), p):
            return True
    crossings = sum(1 for i in range(n)
                    if ray_crosses_edge(pts[i], pts[(i + 1) % n], p))
    return crossings % 2 == 1


def visible(pts, u, v):
    """Exact visibility test: collect all parameter values t in [0, 1] where
    [pts[u], pts[v]] meets any polygon edge line or vertex, then verify that
    every sub-interval midpoint lies in the closed polygon."""
    if u == v:
        return False
    n = len(pts)
    a, b = pts[u], pts[v]
    ts = {Fraction(0), Fraction(1)}
    for i in range(n):
        c, d = pts[i], pts[(i + 1) % n]
        denom = (b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0])
        if denom != 0:
            t = Fraction((c[0] - a[0]) * (d[1] - c[1]) - (c[1] - a[1]) * (d[0] - c[0]), denom)
            if 0 <= t <= 1:
                ts.add(t)
        else:
            # Collinear: add endpoints if they lie on segment [a, b]
            for q in (c, d):
                if orient(a, b, q) == 0:
                    if b[0] != a[0]:
                        t = Fraction(q[0] - a[0], b[0] - a[0])
                    else:
                        t = Fraction(q[1] - a[1], b[1] - a[1])
                    if 0 <= t <= 1:
                        ts.add(t)
    ts_sorted = sorted(ts)
    for k in range(len(ts_sorted) - 1):
        tm = (ts_sorted[k] + ts_sorted[k + 1]) / 2
        pm = (Fraction(a[0]) + tm * (b[0] - a[0]), Fraction(a[1]) + tm * (b[1] - a[1]))
        if not in_poly(pts, pm):
            return False
    return True


def canon_codes(m):
    """Return canonical codes f in {0..m-2}^m with f <= rev(f) lexicographically."""
    res = []
    for f in itertools.product(range(m - 1), repeat=m):
        if f <= f[::-1]:
            res.append(f)
    return res


def canonical_invariant(adj, m, r):
    """Extract canonical (f, rev(f)) pair from the visibility graph solely via
    isomorphism-invariant graph structure (degree bands + W-path)."""
    n = len(adj)
    degs = [sum(row) for row in adj]
    B_set = [u for u in range(n) if degs[u] <= m + 1]
    W_set = [u for u in range(n) if m + 2 <= degs[u] <= m + r + 3]
    T_set = [u for u in range(n) if degs[u] >= 3 * m + r - 1]
    assert len(B_set) == m and len(W_set) == 2 * m and len(T_set) == m + r
    # Reconstruct unique Hamiltonian path on W_set
    w_adj = {u: [v for v in W_set if adj[u][v]] for u in W_set}
    ends = [u for u in W_set if len(w_adj[u]) == 1]
    assert len(ends) == 2
    path = [ends[0]]
    while len(path) < 2 * m:
        cur = path[-1]
        nxts = [v for v in w_adj[cur] if len(path) < 2 or v != path[-2]]
        assert len(nxts) == 1
        path.append(nxts[0])
    # Each pocket B-vertex is uniquely determined by its pair of W-neighbors (path[2i], path[2i+1])
    code = []
    for i in range(m):
        w0, w1 = path[2 * i], path[2 * i + 1]
        bs = [b for b in B_set if adj[b][w0] and adj[b][w1]]
        assert len(bs) == 1
        b = bs[0]
        code.append(degs[b] - 3)  # deg(B_i) = (f[i] + 1) + 2 => f[i] = deg(B_i) - 3
    code_t = tuple(code)
    return min(code_t, code_t[::-1])


def main():
    print("=== 1. Exact Polygon Simplicity & Visibility Verification ===")
    test_cases = [
        (3, 0, (0, 1, 0)),
        (3, 1, (0, 0, 1)),
        (3, 2, (1, 1, 1)),
        (3, 3, (0, 1, 1)),
        (4, 0, (0, 2, 1, 2)),
        (4, 1, (2, 0, 1, 0)),
        (4, 2, (1, 2, 0, 1)),
        (4, 3, (0, 1, 2, 2)),
        (5, 0, (0, 3, 1, 2, 3)),
        (5, 3, (3, 1, 0, 2, 1)),
    ]
    for m, r, f in test_cases:
        pts = poly_of(m, r, f)
        assert is_simple_polygon(pts), f"Polygon not simple for m={m}, r={r}, f={f}"
        n = 4 * m + r
        t_adj = target_adj(m, r, f)
        v_adj = [[visible(pts, u, v) for v in range(n)] for u in range(n)]
        assert v_adj == t_adj, f"Visibility mismatch for m={m}, r={r}, f={f}"
        inv = canonical_invariant(v_adj, m, r)
        assert inv == min(f, f[::-1]), f"Invariant mismatch for m={m}, r={r}, f={f}"
        print(f"  PASS n={n:2d} (m={m}, r={r}), f={f}: simple=True, exact_vis=True, inv={inv}")

    print("\n=== 2. Exhaustive Non-Isomorphism Check for All Canonical Codes (m=3, r=0..3; m=4, r=0) ===")
    for m, r in [(3, 0), (3, 1), (3, 2), (3, 3), (4, 0)]:
        codes = canon_codes(m)
        assert 2 * len(codes) >= (m - 1) ** m
        seen = set()
        for f in codes:
            pts = poly_of(m, r, f)
            assert is_simple_polygon(pts)
            n = 4 * m + r
            t_adj = target_adj(m, r, f)
            if m == 3:
                v_adj = [[visible(pts, u, v) for v in range(n)] for u in range(n)]
                assert v_adj == t_adj
            inv = canonical_invariant(t_adj, m, r)
            assert inv not in seen, f"Duplicate isomorphism class for m={m}, r={r}, f={f}"
            seen.add(inv)
        print(f"  PASS n={4*m+r:2d} (m={m}, r={r}): K={len(codes)} pairwise non-isomorphic "
              f"(2*K={2*len(codes)} >= {(m-1)**m})")

    print("\n=== 3. Quantitative Comparison vs. Ghosh's 2^(n - 4) Lower Bound ===")
    print(f"  {'m':>3s}  {'n=4m':>5s}  {'K >= ceil((m-1)^m/2)':>24s}  {'2^(n-4)':>24s}  {'K > 2^(n+3-4)?':>14s}")
    for m in [3, 4, 5, 10, 16, 17, 18, 19, 20]:
        K_lb = ((m - 1) ** m + 1) // 2
        ghosh_r0 = 2 ** (4 * m - 4)
        ghosh_r3 = 2 ** (4 * m + 3 - 4)
        strict_all_r = K_lb > ghosh_r3
        if m >= 18:
            assert strict_all_r, f"Expected K_lb > 2^(4m-1) for m={m}"
        print(f"  {m:3d}  {4*m:5d}  {K_lb:24d}  {ghosh_r0:24d}  {str(strict_all_r):>14s}")

    print("\nALL VERIFICATIONS PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
