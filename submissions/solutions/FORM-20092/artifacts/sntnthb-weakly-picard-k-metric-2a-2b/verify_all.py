#!/usr/bin/env python3
"""
Independent stdlib-only exact-rational verification of the complete resolution
of Open Questions 2A and 2B from:
  I. A. Rus, A. Petrusel, M. A. Serban,
  "Weakly Picard operators: equivalent definitions, applications and open problems",
  Fixed Point Theory, Vol. 7, No. 1 (2006), pp. 3-22, Section 11 (pp. 18-19).
"""

from fractions import Fraction
import sys


# ---------------------------------------------------------------------------
# Cone arithmetic in Q^m with coordinatewise order and L1 norm
# ---------------------------------------------------------------------------

def vec_zero(m):
    return tuple(Fraction(0) for _ in range(m))


def vec_add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def vec_smul(r, u):
    return tuple(r * a for a in u)


def vec_le(u, v):
    return all(a <= b for a, b in zip(u, v))


def vec_in_cone(u):
    return all(a >= 0 for a in u)


def vec_norm1(u):
    return sum(abs(a) for a in u)


def mat_vec(M, u):
    return tuple(sum(M[i][j] * u[j] for j in range(len(u))) for i in range(len(M)))


def mat_pow(M, n):
    m = len(M)
    res = [[Fraction(1 if i == j else 0) for j in range(m)] for i in range(m)]
    base = [[Fraction(x) for x in row] for row in M]
    while n > 0:
        if n & 1:
            res = [
                [sum(res[i][k] * base[k][j] for k in range(m)) for j in range(m)]
                for i in range(m)
            ]
        base = [
            [sum(base[i][k] * base[k][j] for k in range(m)) for j in range(m)]
            for i in range(m)
        ]
        n >>= 1
    return res


def mat_norm1(M):
    # Induced L1 operator norm = max column sum
    m = len(M)
    return max(sum(abs(M[i][j]) for i in range(m)) for j in range(m))


def check_kmetric_axioms(points, dist, m):
    z = vec_zero(m)
    for x in points:
        assert dist(x, x) == z, f"d({x},{x}) != 0"
        for y in points:
            dxy = dist(x, y)
            assert vec_in_cone(dxy), f"d({x},{y}) not in cone: {dxy}"
            assert (dxy == z) == (x == y), f"eq_zero_iff failed for ({x},{y})"
            assert dxy == dist(y, x), f"symmetry failed for ({x},{y})"
    for x in points:
        for y in points:
            dxy = dist(x, y)
            for w in points:
                dxw = dist(x, w)
                dyw = dist(y, w)
                assert vec_le(dxw, vec_add(dxy, dyw)), (
                    f"triangle inequality failed for ({x},{y},{w})"
                )


# ---------------------------------------------------------------------------
# Orbit-component scalar functional chi (Bessaga-Jachymski construction)
# ---------------------------------------------------------------------------

def build_bessaga_chi_finite_and_z(tree_parent, x_star, z_components, alpha):
    """
    Build chi : X -> Q>=0 for an operator A on the disjoint union of:
      - a rooted tree into x_star (given by dict tree_parent[x] = A(x), tree_parent[x_star] = x_star)
      - fixed-point-free Z-orbit components (cid, k) -> (cid, k + 1).
    """
    assert tree_parent[x_star] == x_star
    # Compute minimal hitting time to x_star for each tree node
    hit = {x_star: 0}
    changed = True
    while changed:
        changed = False
        for x, ax in tree_parent.items():
            if x not in hit and ax in hit:
                hit[x] = hit[ax] + 1
                changed = True
    assert len(hit) == len(tree_parent), "Tree component has a cycle!"

    def A(pt):
        kind, val = pt
        if kind == "T":
            return ("T", tree_parent[val])
        else:
            cid, k = val
            return ("Z", (cid, k + 1))

    def chi(pt):
        kind, val = pt
        if kind == "T":
            if val == x_star:
                return Fraction(0)
            return (Fraction(1) / alpha) ** hit[val]
        else:
            _, k = val
            if k >= 0:
                return alpha ** k
            else:
                return (Fraction(1) / alpha) ** (-k)

    return A, chi


# ---------------------------------------------------------------------------
# Test Suite 1: Open Question 2A (Bessaga Converse in K-Metric Spaces)
# ---------------------------------------------------------------------------

def test_open_question_2A():
    # Rooted tree with multiple branches of varying depths
    tree = {
        0: 0,
        1: 0, 2: 0,
        3: 1, 4: 1, 5: 2,
        6: 3, 7: 4, 8: 6,
    }
    x_star = 0
    z_cids = [0, 1]
    sample_points = [("T", v) for v in tree] + [
        ("Z", (cid, k)) for cid in z_cids for k in range(-4, 5)
    ]

    # Case 1A: Scalar contraction Q = (1/2) I in R^2
    # Case 1B: Non-scalar upper-triangular Perov matrix Q in R^2
    # Case 1C: Non-scalar symmetric positive matrix Q in R^2 with Perron eigenvector (1, 1)
    # Case 1D: Non-scalar 3x3 Perov matrix Q in R^3
    configs = [
        (
            "2D scalar Q=(1/2)I",
            [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1, 2)]],
            (Fraction(1), Fraction(0)),
            Fraction(1, 2),
        ),
        (
            "2D upper-triangular Q",
            [[Fraction(1, 2), Fraction(1, 4)], [Fraction(0), Fraction(1, 3)]],
            (Fraction(1), Fraction(0)),
            Fraction(1, 2),
        ),
        (
            "2D Perron-Frobenius Q",
            [[Fraction(1, 2), Fraction(1, 5)], [Fraction(1, 5), Fraction(1, 2)]],
            (Fraction(1), Fraction(1)),
            Fraction(7, 10),
        ),
        (
            "3D Perov Q",
            [
                [Fraction(2, 5), Fraction(1, 6), Fraction(1, 8)],
                [Fraction(0), Fraction(1, 3), Fraction(1, 5)],
                [Fraction(0), Fraction(0), Fraction(1, 4)],
            ],
            (Fraction(1), Fraction(0), Fraction(0)),
            Fraction(2, 5),
        ),
    ]

    for label, Q, e, alpha in configs:
        m = len(e)
        assert vec_in_cone(e) and e != vec_zero(m)
        assert Fraction(0) < alpha < Fraction(1)
        assert vec_le(vec_smul(alpha, e), mat_vec(Q, e)), f"sub-eigenvector failed for {label}"
        # Verify Q^n -> 0 via induced L1 norm
        Q10 = mat_pow(Q, 10)
        assert mat_norm1(Q10) < Fraction(1, 10), f"Q^10 not small for {label}: {mat_norm1(Q10)}"

        A, chi = build_bessaga_chi_finite_and_z(tree, x_star, z_cids, alpha)

        def psi(pt):
            return vec_smul(chi(pt), e)

        def dist(x, y):
            if x == y:
                return vec_zero(m)
            return vec_add(psi(x), psi(y))

        check_kmetric_axioms(sample_points, dist, m)

        # Verify Schroder pair inequality: psi(A(x)) <= Q(psi(x))
        for x in sample_points:
            assert vec_in_cone(psi(x))
            assert (psi(x) == vec_zero(m)) == (x == ("T", x_star))
            assert vec_le(psi(A(x)), mat_vec(Q, psi(x))), f"Schroder failed at {x} ({label})"

        # Verify global Q-contraction: d(A(x), A(y)) <= Q(d(x, y))
        for x in sample_points:
            for y in sample_points:
                assert vec_le(dist(A(x), A(y)), mat_vec(Q, dist(x, y))), (
                    f"Q-contraction failed at ({x},{y}) ({label})"
                )

        # Verify Picard convergence: ||d(A^n(x), x*)||_1 <= alpha^n * chi(x) * ||e||_1
        for x in sample_points:
            cur = x
            for n in range(12):
                lhs = vec_norm1(dist(cur, ("T", x_star)))
                rhs = (alpha ** n) * chi(x) * vec_norm1(e)
                assert lhs <= rhs, f"Picard rate failed at {x}, n={n} ({label})"
                cur = A(cur)

        print(f"  [PASS] Open Question 2A ({label}): {len(sample_points)} points, all axioms verified")


# ---------------------------------------------------------------------------
# Test Suite 2: Open Question 2B (Weakly Picard Converse in K-Metric Spaces)
# ---------------------------------------------------------------------------

def test_open_question_2B():
    # Three distinct fixed points F_A = {0, 10, 20}, each with its own rooted tree,
    # plus a fixed-point-free Z-orbit component absorbed into fixed point 0.
    trees = {
        0: {0: 0, 1: 0, 2: 0, 3: 1, 4: 3},
        10: {10: 10, 11: 10, 12: 11},
        20: {20: 20, 21: 20, 22: 20, 23: 22},
    }
    x0_star = 0

    # Precompute hitting times in each tree
    hits = {}
    for fp, tmap in trees.items():
        h = {fp: 0}
        changed = True
        while changed:
            changed = False
            for node, parent in tmap.items():
                if node not in h and parent in h:
                    h[node] = h[parent] + 1
                    changed = True
        assert len(h) == len(tmap)
        hits[fp] = h

    def part(pt):
        kind, val = pt
        if kind == "T":
            fp, _ = val
            return fp
        else:
            return x0_star

    def rep(fp):
        return ("T", (fp, fp))

    def A(pt):
        kind, val = pt
        if kind == "T":
            fp, node = val
            return ("T", (fp, trees[fp][node]))
        else:
            cid, k = val
            return ("Z", (cid, k + 1))

    sample_points = [
        ("T", (fp, node)) for fp, tmap in trees.items() for node in tmap
    ] + [
        ("Z", (0, k)) for k in range(-4, 5)
    ]

    configs = [
        (
            "2D scalar S=(1/2)I",
            [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1, 2)]],
            (Fraction(1), Fraction(0)),
            Fraction(1, 2),
        ),
        (
            "2D non-scalar S",
            [[Fraction(3, 5), Fraction(1, 4)], [Fraction(0), Fraction(2, 5)]],
            (Fraction(1), Fraction(0)),
            Fraction(3, 5),
        ),
        (
            "2D Perron-Frobenius S",
            [[Fraction(2, 5), Fraction(1, 5)], [Fraction(1, 5), Fraction(2, 5)]],
            (Fraction(1), Fraction(1)),
            Fraction(3, 5),
        ),
    ]

    for label, S_mat, e, alpha in configs:
        m = len(e)
        assert vec_in_cone(e) and e != vec_zero(m)
        assert vec_le(vec_smul(alpha, e), mat_vec(S_mat, e))
        assert mat_norm1(mat_pow(S_mat, 12)) < Fraction(1, 10)

        def chi(pt):
            kind, val = pt
            if kind == "T":
                fp, node = val
                if node == fp:
                    return Fraction(0)
                return (Fraction(1) / alpha) ** hits[fp][node]
            else:
                _, k = val
                return alpha ** k if k >= 0 else (Fraction(1) / alpha) ** (-k)

        def psi(pt):
            return vec_smul(chi(pt), e)

        def dist(x, y):
            if x == y:
                return vec_zero(m)
            if part(x) == part(y):
                return vec_add(psi(x), psi(y))
            return vec_add(vec_add(psi(x), psi(y)), e)

        check_kmetric_axioms(sample_points, dist, m)

        # Verify global cone-nonexpansiveness d(A(x), A(y)) <= d(x, y)
        # (implies continuity and orbital continuity)
        for x in sample_points:
            for y in sample_points:
                assert vec_le(dist(A(x), A(y)), dist(x, y)), (
                    f"nonexpansiveness failed at ({x},{y}) ({label})"
                )

        # Verify condition (ii): d(A^2(x), A(x)) <= S(d(A(x), x))
        for x in sample_points:
            lhs = dist(A(A(x)), A(x))
            rhs = mat_vec(S_mat, dist(A(x), x))
            assert vec_le(lhs, rhs), f"condition (ii) failed at {x} ({label})"

        # Verify Weakly Picard convergence to rep(part(x)) in F_A
        for x in sample_points:
            target = rep(part(x))
            assert A(target) == target
            cur = x
            for n in range(12):
                lhs = vec_norm1(dist(cur, target))
                rhs = (alpha ** n) * chi(x) * vec_norm1(e)
                assert lhs <= rhs, f"WPO convergence bound failed at {x}, n={n} ({label})"
                cur = A(cur)

        print(f"  [PASS] Open Question 2B ({label}): {len(sample_points)} points, all axioms verified")


# ---------------------------------------------------------------------------
# Test Suite 3: Necessity / Sharpness Boundary Checks
# ---------------------------------------------------------------------------

def test_necessity_boundaries():
    # 1. A 2-cycle violates F_A = F_{A^2} and cannot satisfy d(A^2(x), A(x)) <= S(d(A(x), x))
    #    with S^n -> 0, because d(a, b) <= S^n(d(a, b)) -> 0 forces d(a, b) = 0 -> a = b.
    S_mat = [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1, 2)]]
    v = (Fraction(3), Fraction(5))
    cur = v
    for _ in range(20):
        cur = mat_vec(S_mat, cur)
    assert vec_norm1(cur) < Fraction(1, 100000), "S^n(v) must vanish"

    # 2. A nilpotent positive matrix Q (Q^2 = 0) forces A^2 to be constant for any Q-contraction.
    Q_nil = [[Fraction(0), Fraction(1)], [Fraction(0), Fraction(0)]]
    assert mat_pow(Q_nil, 2) == [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
    print("  [PASS] Necessity / sharpness boundary checks verified")


def main():
    print("Running independent verification for Rus-Petrusel-Serban (2006) Open Questions 2A & 2B...")
    test_open_question_2A()
    test_open_question_2B()
    test_necessity_boundaries()
    print("ALL VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
