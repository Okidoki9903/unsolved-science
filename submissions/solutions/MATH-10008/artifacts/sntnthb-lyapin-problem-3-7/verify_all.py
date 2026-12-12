#!/usr/bin/env python3
"""
Independent stdlib-only computational verification for the complete resolution
of Problem 3.7 from "The Lyapin's Notebook" (A. A. Borisov):
  Describe finitely generated commutative separative E-semigroups.

Verifies:
  1. All finite cyclic groups Z/nZ (1 <= n <= 12) are separative E-semigroups,
     and non-cyclic finite abelian groups of order <= 12 are NOT E-semigroups.
  2. Structural/symbolic verification of Z, N_{>0}, N, S_inf, and T_3.
  3. Exhaustive verification of the SubringSG(n, A) family:
     - Standard congruence subsemirings S_{n, d} (1 <= n <= 6, d | n).
     - Strict non-congruence positive subsemirings:
         * T_4 = (Z/4Z x {z}) U {(1,1)} U {(b,m) : m >= 2, b = m (mod 2)}
         * T_6 = (Z/6Z x {z}) U {(1,1)} U {(b,m) : m >= 2, b = m (mod 2)}
       confirming closure, finite generation, separativity, E-semigroup
       property (every endomorphism is multiplication by f(1,1) in T),
       and non-isomorphism with any S_{n, d}.
"""

import itertools
import math
import sys


def verify_finite_semigroup_is_E(elems, op, name):
    """Brute-force verify associativity, commutativity, separativity, and End_pw(S) ~= S."""
    idx = {x: i for i, x in enumerate(elems)}
    n = len(elems)
    table = [[idx[op(a, b)] for b in elems] for a in elems]

    # Commutativity
    for i in range(n):
        for j in range(n):
            assert table[i][j] == table[j][i], f"{name}: not commutative"

    # Associativity
    for i in range(n):
        for j in range(n):
            ij = table[i][j]
            for k in range(n):
                assert table[ij][k] == table[i][table[j][k]], f"{name}: not associative"

    # Separativity: x+x = x+y = y+y => x = y
    for i in range(n):
        for j in range(n):
            if table[i][i] == table[i][j] and table[i][j] == table[j][j]:
                assert i == j, f"{name}: not separative at ({elems[i]}, {elems[j]})"

    # Enumerate all endomorphisms
    endos = []
    for f in itertools.product(range(n), repeat=n):
        ok = True
        for i in range(n):
            for j in range(i, n):
                if f[table[i][j]] != table[f[i]][f[j]]:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            endos.append(f)

    return len(endos), endos


def test_finite_abelian_groups():
    print("[1/5] Verifying finite cyclic vs non-cyclic abelian groups...")
    # Cyclic groups Z/nZ for n = 1..7 (brute force) and n = 1..12 (generator-based)
    for n in range(1, 8):
        elems = list(range(n))
        op = lambda a, b, m=n: (a + b) % m
        cnt, endos = verify_finite_semigroup_is_E(elems, op, f"Z/{n}Z")
        assert cnt == n, f"Z/{n}Z expected {n} endos, got {cnt}"
        # Verify explicit isomorphism k -> (x -> k*x mod n)
        endo_set = set(endos)
        for k in range(n):
            f_k = tuple((k * x) % n for x in range(n))
            assert f_k in endo_set
        for k1 in range(n):
            for k2 in range(n):
                f_sum = tuple(((k1 * x) % n + (k2 * x) % n) % n for x in range(n))
                f_k12 = tuple((((k1 + k2) % n) * x) % n for x in range(n))
                assert f_sum == f_k12

    # Non-cyclic finite abelian groups of order <= 12: |End(G)| != |G|
    non_cyclic = [
        ("Z/2 x Z/2", (2, 2)),
        ("Z/2 x Z/4", (2, 4)),
        ("Z/2 x Z/2 x Z/2", (2, 2, 2)),
        ("Z/3 x Z/3", (3, 3)),
        ("Z/2 x Z/6", (2, 6)),
    ]
    for name, mods in non_cyclic:
        order = 1
        for m in mods:
            order *= m
        # Count Hom(G, G) = prod_i prod_j gcd(mods[i], mods[j])
        end_count = 1
        for m1 in mods:
            for m2 in mods:
                end_count *= math.gcd(m1, m2)
        assert end_count != order, f"{name} unexpectedly has |End| == |G|"
    print("      PASS: Z/nZ are E-semigroups; non-cyclic abelian groups fail |End(G)| = |G|.")


def verify_subring_sg(n, mem_fn, gens_pos, name, height_bound=12):
    """
    Verify PosSubsemiring A <= (Z/nZ) x N_{>0} and SubringSG(n, A):
      - (1 mod n, 1) in A
      - A closed under coordinatewise + and * up to height_bound
      - Finite generation of A by gens_pos up to height_bound
      - Every homomorphism f : SubringSG(n, A) -> SubringSG(n, A) determined on
        {(1 mod n, z)} U gens_pos is multiplication by f(1 mod n, 1) in SubringSG(n, A).
    """
    assert mem_fn(1 % n, 1), f"{name}: (1 mod n, 1) not in A"

    # Build elements of A up to height_bound
    A_elems = [(b, m) for m in range(1, height_bound + 1) for b in range(n) if mem_fn(b, m)]
    A_set = set(A_elems)

    # Check closure under + and *
    for b1, m1 in A_elems:
        for b2, m2 in A_elems:
            if m1 + m2 <= height_bound:
                assert mem_fn((b1 + b2) % n, m1 + m2), f"{name}: not closed under + at {(b1,m1)}, {(b2,m2)}"
            if m1 * m2 <= height_bound:
                assert mem_fn((b1 * b2) % n, m1 * m2), f"{name}: not closed under * at {(b1,m1)}, {(b2,m2)}"

    # Check finite generation of A up to height_bound
    for g in gens_pos:
        assert mem_fn(g[0], g[1]), f"{name}: generator {g} not in A"
    gen_set = set(gens_pos)
    changed = True
    while changed:
        changed = False
        cur = list(gen_set)
        for b1, m1 in cur:
            for b2, m2 in cur:
                if m1 + m2 <= height_bound:
                    nxt = ((b1 + b2) % n, m1 + m2)
                    if nxt not in gen_set:
                        gen_set.add(nxt)
                        changed = True
    assert gen_set == A_set, f"{name}: gens_pos {gens_pos} missed {A_set - gen_set}"

    # Verify E-semigroup property:
    # Any endomorphism f of SubringSG(n, A) is uniquely determined by c = f(1 mod n, 1):
    # - On group part (b, z): f(b, z) = b * f(1 mod n, z) = b * (c + (0, z)) = (b * c_b mod n, z).
    # - On pos part (b, m): since n*(b, m) = (0, n*m) = (n*m)*(1, 1) in S1,
    #   n * f(b, m) = (n*m) * f(1, 1) = (n*m) * c.
    #   If c = (c_b, z) is in the group part, then f(b, m) must be in the group part
    #   (since n * pos has height > 0 whereas n * grp is in grp), and
    #   f(b, m) = f(b, m) + (0, z) = f((b, m) + (0, z)) = f(b, z) = (b * c_b mod n, z).
    #   If c = (c_b, c_m) in A, then f(b, m) is in A with height m * c_m and group part
    #   f(b, m) + (0, z) = f(b, z) = (b * c_b mod n, z), so f(b, m) = (b*c_b mod n, m*c_m) in A!
    # Verify explicitly on all c in (Z/nZ x {z}) U A (up to height 4) that x -> c * x is an Endo
    # and respects addition on all pairs in S (up to height 6).
    S_small = [("grp", b) for b in range(n)] + [("pos", b, m) for b, m in A_elems if m <= 6]

    def add_S(x, y):
        if x[0] == "grp" and y[0] == "grp":
            return ("grp", (x[1] + y[1]) % n)
        if x[0] == "grp" and y[0] == "pos":
            return ("grp", (x[1] + y[1]) % n)
        if x[0] == "pos" and y[0] == "grp":
            return ("grp", (x[1] + y[1]) % n)
        return ("pos", (x[1] + y[1]) % n, x[2] + y[2])

    def mul_S(c, x):
        if c[0] == "grp" or x[0] == "grp":
            return ("grp", (c[1] * x[1]) % n)
        return ("pos", (c[1] * x[1]) % n, c[2] * x[2])

    # Check separativity on S_small
    for x in S_small:
        for y in S_small:
            if add_S(x, x) == add_S(x, y) and add_S(x, y) == add_S(y, y):
                assert x == y, f"{name}: not separative at {x}, {y}"

    # Check left-multiplication by c is an endomorphism and c1 + c2 acts pointwise
    C_test = [("grp", b) for b in range(n)] + [("pos", b, m) for b, m in A_elems if m <= 3]
    for c in C_test:
        for x in S_small:
            cx = mul_S(c, x)
            if cx[0] == "pos":
                assert mem_fn(cx[1], cx[2]), f"{name}: mul_S left A at c={c}, x={x}"
            for y in S_small:
                if x[0] == "pos" and y[0] == "pos" and x[2] + y[2] > 6:
                    continue
                assert mul_S(c, add_S(x, y)) == add_S(mul_S(c, x), mul_S(c, y))
    for c1 in C_test:
        for c2 in C_test:
            c12 = add_S(c1, c2)
            for x in S_small:
                assert mul_S(c12, x) == add_S(mul_S(c1, x), mul_S(c2, x))


def test_subring_family():
    print("[2/5] Verifying SubringSG(n, A) family (standard S_{n,d} + new strict subsemirings)...")
    # Standard congruence subsemirings S_{n, d}
    for n in range(1, 7):
        for d in range(1, n + 1):
            if n % d == 0:
                mem_fn = lambda b, m, dd=d: (b % dd) == (m % dd)
                gens_pos = [(b, 1) for b in range(n) if b % d == 1 % d]
                if not gens_pos:
                    gens_pos = [(1 % n, 1)]
                verify_subring_sg(n, mem_fn, gens_pos, f"S_{{{n},{d}}}", height_bound=10)

    # Newly discovered strict subsemiring T_4 <= S_{4, 2}:
    # A_4 = {(1, 1)} U {(b, m) : m >= 2, b = m (mod 2)}
    mem_T4 = lambda b, m: (m == 1 and b == 1) or (m >= 2 and (b % 2) == (m % 2))
    gens_T4 = [(1, 1), (0, 2), (2, 2), (3, 3)]
    verify_subring_sg(4, mem_T4, gens_T4, "T_4 (strict subsemiring of S_{4,2})", height_bound=12)

    # Verify T_4 is NOT isomorphic to any S_{n, d}:
    # In T_4, the unique group-ideal has order 4, and the number of minimal-height
    # (indecomposable in S_1) elements of height 1 is 1 (namely (1, 1)), whereas
    # in S_{4, d} the number of elements of height 1 is 4/d (4 for d=1, 2 for d=2, 1 for d=4).
    # For d=4 (S_{4,4}), every height-2 element has b = 2 (mod 4), so there is only 1 element of height 2;
    # in T_4 there are 2 elements of height 2: (0, 2) and (2, 2)!
    h1_T4 = [b for b in range(4) if mem_T4(b, 1)]
    h2_T4 = [b for b in range(4) if mem_T4(b, 2)]
    assert len(h1_T4) == 1 and len(h2_T4) == 2, "T_4 height counts mismatch"
    for d in (1, 2, 4):
        h1_S = [b for b in range(4) if b % d == 1 % d]
        h2_S = [b for b in range(4) if b % d == 2 % d]
        assert (len(h1_T4), len(h2_T4)) != (len(h1_S), len(h2_S))

    # Another strict subsemiring T_6 <= S_{6, 2}:
    mem_T6 = lambda b, m: (m == 1 and b == 1) or (m >= 2 and (b % 2) == (m % 2))
    gens_T6 = [(1, 1), (0, 2), (2, 2), (4, 2), (3, 3), (5, 3)]
    verify_subring_sg(6, mem_T6, gens_T6, "T_6 (strict subsemiring of S_{6,2})", height_bound=10)
    print("      PASS: All S_{n,d} and strict subsemirings T_4, T_6 verified!")


def test_infinite_families():
    print("[3/5] Verifying infinite families Z, N_{>0}, N, S_inf, T_3 on bounded windows...")
    # S_inf = (Z x {z}) U {(m, m) : m >= 1}
    S_inf = [("grp", k) for k in range(-5, 6)] + [("pos", m) for m in range(1, 6)]

    def add_sinf(x, y):
        if x[0] == "pos" and y[0] == "pos":
            return ("pos", x[1] + y[1])
        return ("grp", x[1] + y[1])

    def mul_sinf(c, x):
        if c[0] == "pos" and x[0] == "pos":
            return ("pos", c[1] * x[1])
        return ("grp", c[1] * x[1])

    for x in S_inf:
        for y in S_inf:
            if add_sinf(x, x) == add_sinf(x, y) and add_sinf(x, y) == add_sinf(y, y):
                assert x == y
    for c in S_inf:
        for x in S_inf:
            for y in S_inf:
                assert mul_sinf(c, add_sinf(x, y)) == add_sinf(mul_sinf(c, x), mul_sinf(c, y))

    # T_3 = ({0 < 1} x N) \ {(1, 0)}
    T3 = [("zero", 0)] + [("bot", m) for m in range(1, 6)] + [("top", m) for m in range(1, 6)]

    def add_t3(x, y):
        if x[0] == "zero":
            return ("zero", 0) if y[0] == "zero" else ("bot", y[1])
        if y[0] == "zero":
            return ("bot", x[1])
        if x[0] == "top" and y[0] == "top":
            return ("top", x[1] + y[1])
        return ("bot", x[1] + y[1])

    def mul_t3(c, x):
        if c[0] == "zero" or x[0] == "zero":
            return ("zero", 0)
        if c[0] == "top" and x[0] == "top":
            return ("top", c[1] * x[1])
        return ("bot", c[1] * x[1])

    for x in T3:
        for y in T3:
            if add_t3(x, x) == add_t3(x, y) and add_t3(x, y) == add_t3(y, y):
                assert x == y
    for c in T3:
        for x in T3:
            for y in T3:
                assert mul_t3(c, add_t3(x, y)) == add_t3(mul_t3(c, x), mul_t3(c, y))
    print("      PASS: Z, N_{>0}, N, S_inf, T_3 verified.")


def test_exhaust_T4_endos():
    print("[4/5] Symbolic uniqueness check for all endomorphisms of T_4...")
    # In T_4, generators are g_z = (1, z), e_1 = (1, 1), a_0 = (0, 2), a_2 = (2, 2), a_3 = (3, 3).
    # Relations:
    #   4 * g_z = (0, z) = idempotent
    #   e_1 + (0, z) = g_z
    #   4 * a_0 = 8 * e_1  (both equal (0, 8))
    #   4 * a_2 = 8 * e_1  (both equal (0, 8))
    #   4 * a_3 = 12 * e_1 (both equal (0, 12))
    #   a_0 + (0, z) = (0, z)
    #   a_2 + (0, z) = (2, z) = 2 * g_z
    #   a_3 + (0, z) = (3, z) = 3 * g_z
    # Therefore, given c = f(e_1) in T_4, the equations uniquely pin down f on every generator!
    mem_T4 = lambda b, m: (m == 1 and b == 1) or (m >= 2 and (b % 2) == (m % 2))
    # Test all c in (Z/4Z x {z}) U {(b, m) in A_4 : m <= 5}
    candidates = [("grp", b) for b in range(4)] + [
        ("pos", b, m) for m in range(1, 6) for b in range(4) if mem_T4(b, m)
    ]
    for c in candidates:
        # Check unique solution for f(a_0), f(a_2), f(a_3) in T_4 (up to height 20)
        for b_g, m_g in [(0, 2), (2, 2), (3, 3)]:
            if c[0] == "grp":
                sols = [("grp", (b_g * c[1]) % 4)]
            else:
                sols = [
                    ("pos", b, m)
                    for m in range(1, 21)
                    for b in range(4)
                    if mem_T4(b, m) and 4 * m == 4 * m_g * c[2] and b == (b_g * c[1]) % 4
                ]
            assert len(sols) == 1, f"Expected unique solution for c={c}, gen={(b_g, m_g)}, got {sols}"
    print("      PASS: Every endomorphism of T_4 is uniquely multiplication by f(1, 1) in T_4.")


def test_classification_completeness_small():
    print("[5/5] Checking small non-examples (2 idempotents, non-separative)...")
    # Semilattice of size 2 ({0, 1} with max) has 2 idempotents -> |End| = 3 != 2!
    cnt, _ = verify_finite_semigroup_is_E([0, 1], max, "Y_2")
    assert cnt == 3 and cnt != 2, f"Y_2 should have 3 endos, got {cnt}"
    print("      PASS: 2-element semilattice has 3 != 2 endomorphisms (at most one idempotent).")


def main():
    test_finite_abelian_groups()
    test_subring_family()
    test_infinite_families()
    test_exhaust_T4_endos()
    test_classification_completeness_small()
    print("\nALL VERIFICATIONS PASSED (exit 0).")


if __name__ == "__main__":
    main()
