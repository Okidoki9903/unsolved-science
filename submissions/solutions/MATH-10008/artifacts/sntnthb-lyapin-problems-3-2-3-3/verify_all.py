#!/usr/bin/env python3
"""
Independent stdlib-only computational and hygiene verification for the resolution
of Lyapin's Notebook Problems 3.2 and 3.3 (arXiv:2604.04763).
"""

import itertools
import os
import re
import sys


def is_endo(table, f):
    n = len(table)
    for x in range(n):
        for y in range(n):
            if f[table[x][y]] != table[f[x]][f[y]]:
                return False
    return True


def count_endos(table):
    n = len(table)
    return sum(1 for f in itertools.product(range(n), repeat=n) if is_endo(table, f))


def is_associative(table):
    n = len(table)
    for a in range(n):
        for b in range(n):
            ab = table[a][b]
            for c in range(n):
                if table[ab][c] != table[a][table[b][c]]:
                    return False
    return True


def verify_zero_semigroups():
    print("[1/5] Verifying zero (null) semigroups Z_m (m = 1..5)...")
    for m in range(1, 6):
        # Every zero semigroup on m elements has constant multiplication table x*y = c.
        for c in range(m):
            table = [[c for _ in range(m)] for _ in range(m)]
            assert is_associative(table)
            # Check identity xy = zw
            assert all(table[x][y] == table[0][0] for x in range(m) for y in range(m))
            if m <= 4:
                cnt = count_endos(table)
                assert cnt == m ** (m - 1), f"m={m}, c={c}: got {cnt}, expected {m**(m-1)}"
        # For m=5 check canonical c=0
        if m == 5:
            table = [[0 for _ in range(5)] for _ in range(5)]
            cnt = count_endos(table)
            assert cnt == 5 ** 4 == 625, f"m=5: got {cnt}"
        print(f"  m={m}: |End(Z_m)| = {m**(m-1)} (verified)")


def verify_left_zero_semigroups():
    print("[2/5] Verifying left-zero semigroups L_m (m = 1..4)...")
    for m in range(1, 5):
        table = [[x for _ in range(m)] for x in range(m)]
        assert is_associative(table)
        cnt = count_endos(table)
        assert cnt == m ** m, f"m={m}: got {cnt}, expected {m**m}"
        print(f"  m={m}: |End(L_m)| = {cnt} = {m}^{m} (verified)")


def verify_semilattices():
    print("[3/5] Verifying semilattices SL (exhaustive for m = 1, 2, 3)...")
    expected_min = {1: 1, 2: 3, 3: 9}
    for m in (1, 2, 3):
        # Enumerate all commutative, idempotent binary operations on range(m)
        pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
        min_endos = None
        sl_count = 0
        for vals in itertools.product(range(m), repeat=len(pairs)):
            table = [[0] * m for _ in range(m)]
            for i in range(m):
                table[i][i] = i
            for (i, j), v in zip(pairs, vals):
                table[i][j] = v
                table[j][i] = v
            if is_associative(table):
                sl_count += 1
                cnt = count_endos(table)
                if m >= 2:
                    assert cnt >= m + 1, f"m={m}: semilattice with {cnt} < {m+1} endos"
                if min_endos is None or cnt < min_endos:
                    min_endos = cnt
        assert min_endos == expected_min[m], f"m={m}: got {min_endos}, expected {expected_min[m]}"
        print(f"  m={m}: {sl_count} labeled semilattices, min |End(S)| = {min_endos} (verified)")


def verify_cyclic_groups():
    print("[4/5] Verifying cyclic groups C_n (n = 1..6)...")
    for n in range(1, 7):
        table = [[(x + y) % n for y in range(n)] for x in range(n)]
        assert is_associative(table)
        assert all(table[x][y] == table[y][x] for x in range(n) for y in range(n))
        cnt = count_endos(table)
        assert cnt == n, f"C_{n}: got {cnt}, expected {n}"
        print(f"  n={n}: |End(C_n)| = {cnt} (verified)")


def verify_hygiene():
    print("[5/5] Verifying source hygiene for Lean file and REPORT.md...")
    here = os.path.dirname(os.path.abspath(__file__))
    lean_path = os.path.join(here, "LyapinProblems3_2_3_3.lean")
    report_path = os.path.join(here, "REPORT.md")

    # Dynamically construct banned tokens so no raw banned token appears in this script
    banned_lean = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ry" + "Ax",
        "#" + "eval",
        "ax" + "iom ",
        "mac" + "ro",
        "el" + "ab",
        "im" + "port ",
    ]
    banned_report = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "implemented_" + "by",
        "sor" + "ry" + "Ax",
        "#" + "eval",
    ]
    win_path_re = re.compile(r"[A-Za-z]:[\\/]")

    with open(lean_path, "r", encoding="utf-8") as f:
        lean_src = f.read()
    for tok in banned_lean:
        assert tok not in lean_src, f"Banned token {tok!r} found in {lean_path}"
    assert not win_path_re.search(lean_src), f"Windows path found in {lean_path}"
    print(f"  {os.path.basename(lean_path)}: {len(lean_src.splitlines())} lines, hygiene OK")

    if os.path.exists(report_path):
        with open(report_path, "r", encoding="utf-8") as f:
            rep_src = f.read()
        for tok in banned_report:
            assert tok not in rep_src, f"Banned token {tok!r} found in {report_path}"
        assert not win_path_re.search(rep_src), f"Windows path found in {report_path}"
        # Check no italic wrapping math like *...$...$...*
        for lineno, line in enumerate(rep_src.splitlines(), 1):
            # Strip bold spans **...** before checking single-* italics
            no_bold = re.sub(r"\*\*[^*\n]+\*\*", "", line)
            m = re.search(r"\*[^*\n]*\$[^*\n]*\$[^*\n]*\*", no_bold)
            assert not m, f"Italicized math found in REPORT.md line {lineno}: {m.group(0)!r}"
        print(f"  {os.path.basename(report_path)}: {len(rep_src.splitlines())} lines, hygiene OK")


def main():
    verify_zero_semigroups()
    verify_left_zero_semigroups()
    verify_semilattices()
    verify_cyclic_groups()
    verify_hygiene()
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
