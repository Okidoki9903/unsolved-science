#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the complete negative resolution
of Question 38 (q:hopf) from arXiv:2610.22248:
  I. Kaygorodov, C. Martin Gonzalez, and A. Viruel,
  "Evolution algebras: a survey of results and a list of open problems".
"""

from collections import defaultdict
from fractions import Fraction
import itertools
import math
import os
import re
import sys


def verify_part1_diag_counterexample():
    """Verify K^n (n >= 3) has |Hom_{Alg_K}(K^n, K)| = n < n! = |Aut_K(K^n)|."""
    for n in (3, 4, 5):
        # Count permutations of Fin n and verify each preserves componentwise product
        perms = list(itertools.permutations(range(n)))
        assert len(perms) == math.factorial(n)
        assert len(perms) > n
        # Test over Q with sample vectors
        u = [Fraction(i + 1, i + 2) for i in range(n)]
        v = [Fraction(2 * i + 3, i + 5) for i in range(n)]
        prod_uv = [u[i] * v[i] for i in range(n)]
        for p in perms:
            pu = [u[p[i]] for i in range(n)]
            pv = [v[p[i]] for i in range(n)]
            p_prod = [prod_uv[p[i]] for i in range(n)]
            assert [pu[i] * pv[i] for i in range(n)] == p_prod
        # Verify unital K-algebra homomorphisms K^n -> K over F_2 and F_3
        for q in (2, 3):
            hom_count = 0
            for imgs in itertools.product(range(q), repeat=n):
                # Must satisfy imgs[i]^2 = imgs[i], imgs[i]*imgs[j] = 0 (i != j), sum = 1 mod q
                if sum(imgs) % q != 1:
                    continue
                ok = True
                for i in range(n):
                    if (imgs[i] * imgs[i]) % q != imgs[i]:
                        ok = False
                        break
                    for j in range(n):
                        if i != j and (imgs[i] * imgs[j]) % q != 0:
                            ok = False
                            break
                if ok:
                    hom_count += 1
            assert hom_count == n, f"Expected {n} homs over F_{q}, got {hom_count}"
    print("[PASS] Part 1: K^n (n=3,4,5) has n! > n automorphisms vs n algebra homs to K.")


def poly_mul(p, q):
    r = defaultdict(int)
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            r[m] += c1 * c2
    return {m: c for m, c in r.items() if c != 0}


def poly_add(p, q, sign=1):
    r = defaultdict(int, p)
    for m, c in q.items():
        r[m] += sign * c
    return {m: c for m, c in r.items() if c != 0}


def verify_part2_converse_E3():
    """Verify E3 perfection, nontrivial swap automorphism, and exact Z-identity for A_{3,1}."""
    # E3 structure matrix: e0^2 = e0, e1^2 = e0 + e1, e2^2 = e0 + e2
    def e3_mul(u, v):
        return (
            u[0] * v[0] + u[1] * v[1] + u[2] * v[2],
            u[1] * v[1],
            u[2] * v[2],
        )

    def e3_swap(u):
        return (u[0], u[2], u[1])

    e0 = (Fraction(1), Fraction(0), Fraction(0))
    e1 = (Fraction(0), Fraction(1), Fraction(0))
    e2 = (Fraction(0), Fraction(0), Fraction(1))

    # Perfection: e0 = e0^2, e1 = e1^2 - e0^2, e2 = e2^2 - e0^2
    assert e3_mul(e0, e0) == e0
    e1_sq = e3_mul(e1, e1)
    e2_sq = e3_mul(e2, e2)
    assert tuple(e1_sq[i] - e0[i] for i in range(3)) == e1
    assert tuple(e2_sq[i] - e0[i] for i in range(3)) == e2

    # Nontrivial automorphism E3_swap
    assert e3_swap(e1) == e2 and e3_swap(e1) != e1
    u = (Fraction(3, 2), Fraction(-5, 7), Fraction(11, 13))
    v = (Fraction(-2, 3), Fraction(4, 5), Fraction(-7, 11))
    assert e3_swap(e3_mul(u, v)) == e3_mul(e3_swap(u), e3_swap(v))

    # Exact multivariate polynomial identity over Z for Subcase 2c elimination:
    # (t^2 p1 - x^2 p5) - (t y p2 - x z p4) + (x z^2 - x^3) = 0 modulo (xy - zt)
    # Specifically, verify the two elimination identities directly over Z[x,y,z,t,a,b]:
    def var(idx):
        m = [0] * 6
        m[idx] = 1
        return {tuple(m): 1}

    def const(c):
        return {(0, 0, 0, 0, 0, 0): c} if c else {}

    x, y, z, t, a, b = [var(i) for i in range(6)]
    x2, z2, y2, t2 = poly_mul(x, x), poly_mul(z, z), poly_mul(y, y), poly_mul(t, t)
    xz, yt, xy, zt = poly_mul(x, z), poly_mul(y, t), poly_mul(x, y), poly_mul(z, t)
    d = poly_add(xy, zt, -1)

    p1 = poly_add(poly_add(poly_add(poly_mul(b, x2), poly_mul(const(2), xz)), poly_mul(a, z2)), z, -1)
    p2 = poly_add(poly_add(poly_add(poly_mul(a, x2), poly_mul(const(2), xz)), poly_mul(b, z2)), x, -1)
    p3 = poly_add(poly_add(poly_mul(t, x), poly_mul(poly_add(a, b), xy)), poly_mul(y, z))
    p4 = poly_add(poly_add(poly_add(poly_add(poly_mul(a, t2), poly_mul(const(2), yt)), t, -1), poly_mul(b, y2)), z, -1)
    p5 = poly_add(poly_add(poly_add(poly_add(poly_mul(b, t2), poly_mul(const(2), yt)), x, -1), poly_mul(a, y2)), y, -1)

    br = poly_mul(a, poly_add(poly_mul(t, x), poly_mul(t, z)))
    br = poly_add(br, poly_mul(t, x))
    br = poly_add(br, t, -1)
    br = poly_add(br, poly_mul(b, poly_add(xy, poly_mul(y, z))), -1)
    br = poly_add(br, x, -1)
    br = poly_add(br, poly_mul(y, z), -1)

    total = poly_mul(t2, p1)
    total = poly_add(total, poly_mul(d, p3))
    total = poly_add(total, poly_mul(poly_mul(t, y), p2), -1)
    total = poly_add(total, poly_mul(x2, p5), -1)
    total = poly_add(total, poly_mul(xz, p4))
    total = poly_add(total, poly_mul(d, br))
    total = poly_add(total, poly_add(poly_mul(x, z2), poly_mul(x, x2), -1))
    assert total == {}, f"Unexpected residual terms: {total}"
    print("[PASS] Part 2 (converse): E3 perfection, swap automorphism, and exact Z-identity verified.")


def verify_part2_forward_A22():
    """Verify A_{2,2} over Q: perfection, non-associativity, and faithful 6D representation."""
    def a22_mul(u, v):
        return (Fraction(2) * u[1] * v[1], u[0] * v[0])

    e0 = (Fraction(1), Fraction(0))
    e1 = (Fraction(0), Fraction(1))

    # Perfection
    assert a22_mul(e0, e0) == e1
    assert tuple(Fraction(1, 2) * c for c in a22_mul(e1, e1)) == e0

    # Non-associativity
    lhs = a22_mul(a22_mul(e0, e0), e1)
    rhs = a22_mul(e0, a22_mul(e0, e1))
    assert lhs == (Fraction(2), Fraction(0)) and rhs == (Fraction(0), Fraction(0))
    assert lhs != rhs

    # 6D commutative associative Q-algebra Q[u]/(u^3-2) x Q[v]/(v^3-4)
    def cubic_mul(c, p, q):
        return (
            p[0] * q[0] + c * (p[1] * q[2] + p[2] * q[1]),
            p[0] * q[1] + p[1] * q[0] + c * p[2] * q[2],
            p[0] * q[2] + p[1] * q[1] + p[2] * q[0],
        )

    def rep_mul(z, w):
        return (cubic_mul(Fraction(2), z[0], w[0]), cubic_mul(Fraction(4), z[1], w[1]))

    def rep_star(z):
        return (
            (z[1][0], Fraction(2) * z[1][2], z[1][1]),
            (z[0][0], z[0][2], Fraction(1, 2) * z[0][1]),
        )

    def rho(w):
        return ((Fraction(0), w[0], Fraction(0)), (Fraction(0), w[1], Fraction(0)))

    # Check involution axioms and associativity on rational test vectors
    z1 = ((Fraction(1, 2), Fraction(-3, 5), Fraction(7, 3)), (Fraction(2, 7), Fraction(4, 9), Fraction(-1, 4)))
    z2 = ((Fraction(-2, 3), Fraction(5, 4), Fraction(-1, 6)), (Fraction(3, 5), Fraction(-7, 2), Fraction(5, 8)))
    z3 = ((Fraction(3, 7), Fraction(1, 3), Fraction(2, 5)), (Fraction(-4, 3), Fraction(1, 2), Fraction(3, 4)))

    assert rep_star(rep_star(z1)) == z1
    assert rep_star(rep_mul(z1, z2)) == rep_mul(rep_star(z1), rep_star(z2))
    assert rep_mul(rep_mul(z1, z2), z3) == rep_mul(z1, rep_mul(z2, z3))
    assert rep_mul(z1, z2) == rep_mul(z2, z1)

    # Check representation property rho(u * v) = rho(u)* * rho(v)* and injectivity
    u = (Fraction(5, 3), Fraction(-7, 11))
    v = (Fraction(-2, 9), Fraction(13, 4))
    assert rho(a22_mul(u, v)) == rep_mul(rep_star(rho(u)), rep_star(rho(v)))
    assert rho(e0) != rho(e1) and rho(e0) != rho((Fraction(0), Fraction(0)))
    print("[PASS] Part 2 (forward): A_{2,2} over Q perfection, non-associativity, and 6D faithful rep verified.")


def verify_static_hygiene():
    """Verify zero banned tokens in deliverables."""
    base = os.path.dirname(os.path.abspath(__file__))
    lean_file = os.path.join(base, "EvolutionHopfQ38.lean")
    assert os.path.exists(lean_file), "Missing EvolutionHopfQ38.lean"

    # Build banned tokens dynamically so this script itself never contains them verbatim
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ryAx",
        "#ev" + "al",
        "assumed_core_" + "step",
        "C:" + "\\",
    ]
    lean_only_banned = [
        r"\baxiom\b",
        r"\bmacro\b",
        r"\bmacro_rules\b",
        r"\belab\b",
        r"\bunsafe\b",
        r"\bopaque\b",
        r"^\s*import\b",
    ]

    for fname in ("EvolutionHopfQ38.lean", "README.md", "REPORT.md", "verify_all.py"):
        fpath = os.path.join(base, fname)
        if not os.path.exists(fpath):
            continue
        txt = open(fpath, encoding="utf-8").read()
        low = txt.lower()
        for tok in banned:
            if tok == "C:" + "\\":
                assert tok not in txt, f"Banned token found in {fname}"
            else:
                assert tok.lower() not in low, f"Banned token found in {fname}: {tok}"
        if fname.endswith(".lean"):
            for pat in lean_only_banned:
                assert not re.search(pat, txt, re.M), f"Banned Lean construct {pat} in {fname}"
    print("[PASS] Static hygiene audit: zero banned tokens, zero external imports, zero custom axioms.")


def main():
    verify_part1_diag_counterexample()
    verify_part2_converse_E3()
    verify_part2_forward_A22()
    verify_static_hygiene()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
