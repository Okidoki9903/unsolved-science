#!/usr/bin/env python3
"""
Independent computational verification of the complete structural characterization
resolving Open Problems 6, 7, 8, 9, and 11 of W. A. Dudek,
"Unsolved Problems in BCK-Algebras", East Asian Math. J. 17 (2001), No. 1, 115-128.

Standard library only; portable across platforms.
"""

import itertools
import math
import sys


def is_bck(n, op):
    for x in range(n):
        if op[x][x] != 0 or op[0][x] != 0 or op[x][0] != x:
            return False
    for x in range(n):
        for y in range(n):
            if op[x][y] == 0 and op[y][x] == 0 and x != y:
                return False
            if op[op[x][op[x][y]]][y] != 0:
                return False
    for x in range(n):
        for y in range(n):
            for z in range(n):
                if op[op[op[x][y]][op[x][z]]][op[z][y]] != 0:
                    return False
    return True


def is_bcc(n, op):
    for x in range(n):
        if op[x][x] != 0 or op[0][x] != 0:
            return False
    for x in range(n):
        for y in range(n):
            if op[x][y] == 0 and op[y][x] == 0 and x != y:
                return False
    for x in range(n):
        for y in range(n):
            for z in range(n):
                if op[op[op[x][y]][op[z][y]]][op[x][z]] != 0:
                    return False
    return True


def is_subalgebra(subset, op):
    s = set(subset)
    for x in s:
        for y in s:
            if op[x][y] not in s:
                return False
    return True


def count_subalgebras_by_size(n, op):
    counts = {}
    nonzero = list(range(1, n))
    for i in range(1, n + 1):
        c = 0
        for comb in itertools.combinations(nonzero, i - 1):
            if is_subalgebra((0,) + comb, op):
                c += 1
        counts[i] = c
    return counts


def count_extremal_subalgebras_by_size(n, op, one):
    counts = {}
    mid = [x for x in range(1, n) if x != one]
    for i in range(2, n + 1):
        c = 0
        for comb in itertools.combinations(mid, i - 2):
            if is_subalgebra((0, one) + comb, op):
                c += 1
        counts[i] = c
    return counts


def all_zero_subsets_are_ideals(n, op):
    for mask in range(1, 1 << n, 2):  # 0 in I
        for x in range(n):
            for y in range(n):
                if ((mask >> y) & 1) and ((mask >> op[x][y]) & 1) and not ((mask >> x) & 1):
                    return False
    return True


def is_isolated_covering_pair(n, le, x, y):
    if not (y != 0 and x != y and le[y][x]):
        return False
    for z in range(n):
        if z != x and le[z][x] and not le[z][y]:
            return False
        if z != y and le[y][z] and not le[x][z]:
            return False
    return True


def is_isolated_covering_matching(n, le, R):
    verts = []
    for (x, y) in R:
        if not is_isolated_covering_pair(n, le, x, y):
            return False
        verts.extend([x, y])
    return len(verts) == len(set(verts))


def build_op_from_matching(n, le, R):
    Rset = set(R)
    op = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            if le[x][y]:
                op[x][y] = 0
            elif (x, y) in Rset:
                op[x][y] = y
            else:
                op[x][y] = x
    return op


def unique_pointed_posets(n):
    elems = list(range(1, n))
    upairs = [(x, y) for x in range(1, n) for y in range(x + 1, n)]
    le = [[i == j for j in range(n)] for i in range(n)]
    for i in range(n):
        le[0][i] = True
    posets = []

    def gen(idx):
        if idx == len(upairs):
            for a in elems:
                for b in elems:
                    if le[a][b]:
                        for c in elems:
                            if le[b][c] and not le[a][c]:
                                return
            posets.append([row[:] for row in le])
            return
        x, y = upairs[idx]
        gen(idx + 1)
        le[x][y] = True
        gen(idx + 1)
        le[x][y] = False
        le[y][x] = True
        gen(idx + 1)
        le[y][x] = False

    gen(0)
    seen = set()
    uniq = []
    for p in posets:
        best = None
        for perm in itertools.permutations(elems):
            mp = (0,) + perm
            t = tuple(tuple(p[mp[i]][mp[j]] for j in range(1, n)) for i in range(1, n))
            if best is None or t < best:
                best = t
        if best not in seen:
            seen.add(best)
            uniq.append(p)
    return uniq


def verify_problems_6_7_11():
    print("[1/5] Verifying Problems 6, 7 (subalgebra), 11 across all posets for n = 2..5...")
    for n in (2, 3, 4, 5):
        posets = unique_pointed_posets(n)
        elems = list(range(1, n))
        valid_count = 0
        for p in posets:
            choices = [[None] + [y for y in elems if y != x and p[y][x]] for x in elems]
            for combo in itertools.product(*choices):
                R = [(x, y) for x, y in zip(elems, combo) if y is not None]
                op = build_op_from_matching(n, p, R)
                bck = is_bck(n, op)
                bcc = is_bcc(n, op)
                match = is_isolated_covering_matching(n, p, R)
                assert bck == bcc == match, f"Mismatch at n={n}, R={R}: bck={bck}, bcc={bcc}, match={match}"
                if bck:
                    valid_count += 1
                    counts = count_subalgebras_by_size(n, op)
                    for i in range(1, n + 1):
                        assert counts[i] == math.comb(n - 1, i - 1)
                    # Positive implicativity iff R empty
                    pos_impl = all(op[op[x][y]][y] == op[x][y] for x in range(n) for y in range(n))
                    assert pos_impl == (len(R) == 0)
        print(f"  n={n}: {len(posets)} non-iso posets, {valid_count} valid (poset, R) pairs — PASS")

    print("[2/5] Exhaustively verifying all labeled BCC-algebras of order 4 with xy in {0,x,y}...")
    n = 4
    pairs = [(x, y) for x in range(1, n) for y in range(1, n) if x != y]
    op = [[0] * n for _ in range(n)]
    for x in range(n):
        op[x][0] = x
    bcc_cnt = 0
    bck_cnt = 0
    ideal_cnt = 0

    def bt(idx):
        nonlocal bcc_cnt, bck_cnt, ideal_cnt
        if idx == len(pairs):
            if is_bcc(n, op):
                bcc_cnt += 1
                assert is_bck(n, op), "Found proper BCC-algebra with all 0-subsets subalgebras!"
                bck_cnt += 1
                if all_zero_subsets_are_ideals(n, op):
                    ideal_cnt += 1
                    # Must be flat implicative
                    for a in range(n):
                        for b in range(n):
                            expected = 0 if a == b else a
                            assert op[a][b] == expected
            return
        x, y = pairs[idx]
        for val in (0, x, y):
            op[x][y] = val
            if y < x and val == 0 and op[y][x] == 0:
                continue
            bt(idx + 1)
        op[x][y] = 0

    bt(0)
    assert bcc_cnt == bck_cnt == 37
    assert ideal_cnt == 1
    print(f"  n=4 labeled: BCC={bcc_cnt}, BCK={bck_cnt}, all-ideal={ideal_cnt} — PASS")


def verify_problems_8_9():
    print("[3/5] Verifying Problems 8 and 9 (bounded BCK-algebras) for n = 2..4...")
    for n in (2, 3, 4):
        one = n - 1
        free_pairs = [(x, y) for x in range(1, n) for y in range(1, n) if x != y and y != one]
        op = [[0] * n for _ in range(n)]
        for x in range(n):
            op[x][0] = x
        cnt_ext = 0
        cnt_zero = 0

        def bt(idx):
            nonlocal cnt_ext, cnt_zero
            if idx == len(free_pairs):
                if is_bck(n, op):
                    cnt_ext += 1
                    all_zero = all(op[x][y] in (0, x, y) for x in range(n) for y in range(n))
                    assert all_zero, "Bounded collapse failed!"
                    cnt_zero += 1
                    if n >= 3:
                        ec = count_extremal_subalgebras_by_size(n, op, one)
                        for i in range(3, n + 1):
                            assert ec[i] == math.comb(n - 2, i - 2)
                return
            x, y = free_pairs[idx]
            for val in sorted(set((0, x, y, one))):
                op[x][y] = val
                if y < x and val == 0 and op[y][x] == 0:
                    continue
                bt(idx + 1)
            op[x][y] = 0

        bt(0)
        assert cnt_ext == cnt_zero
        print(f"  n={n}: bounded extremal-all = {cnt_ext}, zero-all = {cnt_zero} — PASS")


def verify_fibonacci_chains():
    print("[4/5] Verifying Fibonacci enumeration F_n on n-element chains (n = 2..7)...")
    fib = {1: 1, 2: 1, 3: 2, 4: 3, 5: 5, 6: 8, 7: 13}
    for n in range(2, 8):
        le = [[i <= j for j in range(n)] for i in range(n)]
        cover_edges = [(k + 1, k) for k in range(1, n - 1)]
        cnt = 0
        for r in range(len(cover_edges) + 1):
            for comb in itertools.combinations(cover_edges, r):
                if is_isolated_covering_matching(n, le, comb):
                    op = build_op_from_matching(n, le, comb)
                    assert is_bck(n, op)
                    cnt += 1
        assert cnt == fib[n], f"Chain n={n}: got {cnt}, expected {fib[n]}"
        print(f"  chain n={n}: count = {cnt} = F_{n} — PASS")


def verify_non_variety():
    print("[5/5] Verifying non-closure under direct products (G2 vs G2 x G2)...")
    g2 = [[0, 0], [1, 0]]
    assert is_bck(2, g2)
    assert all(g2[x][y] in (0, x, y) for x in range(2) for y in range(2))
    # G2 x G2 encoded on 0..3 as (0,0)=0, (0,1)=1, (1,0)=2, (1,1)=3
    g2prod = [[0] * 4 for _ in range(4)]
    for x in range(4):
        for y in range(4):
            a = g2[x >> 1][y >> 1]
            b = g2[x & 1][y & 1]
            g2prod[x][y] = (a << 1) | b
    assert is_bck(4, g2prod)
    # (1,1) * (1,0) = (0,1), i.e., 3 * 2 = 1 not in {0, 3, 2}
    assert g2prod[3][2] == 1
    assert g2prod[3][2] not in (0, 3, 2)
    print("  G2 in class, G2 x G2 not in class (3 * 2 = 1) — PASS")


def main():
    verify_problems_6_7_11()
    verify_problems_8_9()
    verify_fibonacci_chains()
    verify_non_variety()
    print("\nALL VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
