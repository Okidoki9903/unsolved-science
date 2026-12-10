#!/usr/bin/env python3
"""
Independent stdlib-only verification script for the resolution of
Problem 5.1 (Michael Kinyon, NCS 2018, ADAM 2 (2019) #P2.09).

Verifies:
  1. Concrete counterexamples lrb3 (n=3), lrb4A/lrb4B (n=4), lrb5A/lrb5B (n=5).
  2. Exhaustive non-isomorphism of lrb5A and lrb5B over all 5! = 120 bijections.
  3. Exhaustive enumeration of all left regular bands for n = 1, 2, 3, 4:
     - Sharp minimality of n = 3 for non-LNB / non-unique Kinyon infima.
     - Sharp minimality of n = 4 for distinct LRB operations with identical (pre, le).
     - Sharp minimality of n = 5 for non-isomorphic LRBs with identical (pre, le).
     - Empirical verification of (unique infima <=> PropStar <=> left normal) on all 345 LRBs (n <= 4).
"""

from itertools import product, permutations


def is_lrb(n, table):
    for x in range(n):
        if table[x][x] != x:
            return False
    for x in range(n):
        for y in range(n):
            xy = table[x][y]
            if table[xy][x] != xy:
                return False
            for z in range(n):
                if table[xy][z] != table[x][table[y][z]]:
                    return False
    return True


def is_lnb(n, table):
    return all(
        table[table[x][y]][z] == table[table[x][z]][y]
        for x in range(n)
        for y in range(n)
        for z in range(n)
    )


def natural_orders(n, table):
    pre = frozenset(
        (x, y)
        for x in range(n)
        for y in range(n)
        if table[table[x][y]][x] == x
    )
    le = frozenset(
        (x, y)
        for x in range(n)
        for y in range(n)
        if table[x][y] == x and table[y][x] == x
    )
    return pre, le


def kinyon_infima(n, pre, le, a, b):
    infs = []
    for c in range(n):
        if (c, a) in le and (c, b) in pre:
            if all(
                (x, c) in pre
                for x in range(n)
                if (x, a) in pre and (x, b) in pre
            ):
                infs.append(c)
    return infs


def satisfies_prop_star(n, pre, le):
    for x in range(n):
        for y in range(n):
            if (x, y) in pre and (y, x) in pre:
                for z in range(n):
                    if (x, z) in le and (y, z) in le and x != y:
                        return False
    return True


def are_isomorphic(n, t1, t2):
    for p in permutations(range(n)):
        if all(p[t1[x][y]] == t2[p[x]][p[y]] for x in range(n) for y in range(n)):
            return True
    return False


def enumerate_lrbs(n):
    # Each row f_x must be an idempotent self-map of range(n) fixing x.
    idem_rows = [[] for _ in range(n)]
    for x in range(n):
        for row in product(range(n), repeat=n):
            if row[x] == x and all(row[row[y]] == row[y] for y in range(n)):
                idem_rows[x].append(row)

    lrbs = []
    table = [None] * n

    def backtrack(idx):
        if idx == n:
            if is_lrb(n, table):
                lrbs.append(tuple(table))
            return
        for row in idem_rows[idx]:
            table[idx] = row
            ok = True
            for x in range(idx + 1):
                xy = table[x][idx]
                if xy <= idx and table[xy][x] != xy:
                    ok = False
                    break
                yx = table[idx][x]
                if yx <= idx and table[yx][idx] != yx:
                    ok = False
                    break
            if ok:
                backtrack(idx + 1)

    backtrack(0)
    return lrbs


def main():
    # 1. Verify lrb3
    lrb3 = (
        (0, 1, 2),
        (1, 1, 1),
        (2, 2, 2),
    )
    assert is_lrb(3, lrb3)
    assert not is_lnb(3, lrb3)
    pre3, le3 = natural_orders(3, lrb3)
    infs3 = kinyon_infima(3, pre3, le3, 0, 1)
    assert infs3 == [1, 2], f"Expected [1, 2], got {infs3}"
    print("[PASS] lrb3 (n=3): LRB, non-LNB, pair (0,1) has two infima [1, 2].")

    # 2. Verify lrb4A and lrb4B
    lrb4A = (
        (0, 1, 2, 1),
        (1, 1, 1, 1),
        (2, 2, 2, 2),
        (3, 3, 3, 3),
    )
    lrb4B = (
        (0, 1, 2, 2),
        (1, 1, 1, 1),
        (2, 2, 2, 2),
        (3, 3, 3, 3),
    )
    assert is_lrb(4, lrb4A) and is_lrb(4, lrb4B)
    assert not is_lnb(4, lrb4A) and not is_lnb(4, lrb4B)
    assert lrb4A != lrb4B
    assert natural_orders(4, lrb4A) == natural_orders(4, lrb4B)
    print("[PASS] lrb4A, lrb4B (n=4): distinct LRB operations with identical (natPre, natLe).")

    # 3. Verify lrb5A and lrb5B
    lrb5A = (
        (0, 1, 2, 1, 1),
        (1, 1, 1, 1, 1),
        (2, 2, 2, 2, 2),
        (3, 3, 3, 3, 3),
        (4, 4, 4, 4, 4),
    )
    lrb5B = (
        (0, 1, 2, 1, 2),
        (1, 1, 1, 1, 1),
        (2, 2, 2, 2, 2),
        (3, 3, 3, 3, 3),
        (4, 4, 4, 4, 4),
    )
    assert is_lrb(5, lrb5A) and is_lrb(5, lrb5B)
    assert not is_lnb(5, lrb5A) and not is_lnb(5, lrb5B)
    assert natural_orders(5, lrb5A) == natural_orders(5, lrb5B)
    assert not are_isomorphic(5, lrb5A, lrb5B)
    print("[PASS] lrb5A, lrb5B (n=5): non-isomorphic LRBs with identical (natPre, natLe).")

    # 4. Exhaustive verification for n = 1, 2, 3, 4
    expected = {
        1: (1, 0, 0, False),
        2: (3, 0, 0, False),
        3: (22, 3, 0, False),
        4: (319, 106, 12, False),
    }
    for n in (1, 2, 3, 4):
        lrbs = enumerate_lrbs(n)
        non_lnb = 0
        by_ord = {}
        for m in lrbs:
            lnb = is_lnb(n, m)
            if not lnb:
                non_lnb += 1
            pre, le = natural_orders(n, m)
            pstar = satisfies_prop_star(n, pre, le)
            uniq = all(len(kinyon_infima(n, pre, le, a, b)) == 1 for a in range(n) for b in range(n))
            assert lnb == pstar == uniq, f"Boundary mismatch on n={n}"
            by_ord.setdefault((pre, le), []).append(m)

        multi = {o: ms for o, ms in by_ord.items() if len(ms) > 1}
        has_noniso = any(
            not are_isomorphic(n, ms[0], m)
            for ms in multi.values()
            for m in ms[1:]
        )
        got = (len(lrbs), non_lnb, len(multi), has_noniso)
        assert got == expected[n], f"n={n}: expected {expected[n]}, got {got}"
        print(
            f"[PASS] n={n}: total LRBs={len(lrbs)}, non-LNB={non_lnb}, "
            f"order-collisions={len(multi)}, non-iso collision={has_noniso}"
        )

    print("\nALL CHECKS PASSED SUCCESSFULLY.")


if __name__ == "__main__":
    main()
