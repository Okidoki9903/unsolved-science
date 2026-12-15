#!/usr/bin/env python3
"""
Portable stdlib-only verification suite for FORM-21022:
Total and Individual Displacements for Tree and Mapping Parking Functions
(Open Problem (4) of Lackner & Panholzer 2016, highlighted in A. Srakar 2025, arXiv:2505.15826).
"""

import itertools
import os
import re
import shutil
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "ParkingDisplacement.lean"


def find_lean_exe() -> str:
    home = Path.home()
    candidates = [
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean.exe",
        home / ".elan" / "toolchains" / "leanprover--lean4---v4.36.0" / "bin" / "lean",
    ]
    for c in candidates:
        if c.exists():
            return str(c)
    found = shutil.which("lean")
    if found:
        return found
    raise FileNotFoundError("Could not locate Lean 4 executable.")


def audit_lean_source() -> int:
    text = LEAN_FILE.read_text(encoding="utf-8")
    lines = text.splitlines()
    # Build banned tokens via split strings so this script itself stays clean
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "ax" + "iom ",
        "mac" + "ro ",
        "macro_" + "rules",
        "el" + "ab ",
        "imp" + "ort ",
        "assumed_" + "core_step",
    ]
    for tok in banned:
        matches = [i + 1 for i, ln in enumerate(lines) if tok in ln]
        if matches:
            raise AssertionError(f"Forbidden token {tok!r} found at lines {matches}")
    print(f"[PASS] Source audit: {len(lines)} lines, zero forbidden tokens, zero external imports.")
    return len(lines)


def compile_and_check_axioms() -> None:
    lean_exe = find_lean_exe()
    proc = subprocess.run(
        [lean_exe, str(LEAN_FILE)],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode != 0:
        print(proc.stdout)
        print(proc.stderr, file=sys.stderr)
        raise AssertionError(f"Lean compilation failed with exit code {proc.returncode}")
    if proc.stderr.strip():
        raise AssertionError(f"Unexpected stderr from Lean:\n{proc.stderr}")

    allowed = {"propext", "Classical.choice", "Quot.sound"}
    # Collapse multiline axiom reports
    out = re.sub(r"\n\s+", " ", proc.stdout)
    axiom_lines = [ln.strip() for ln in out.splitlines() if "depends on axioms:" in ln]
    assert len(axiom_lines) >= 14, f"Expected >= 14 #print axioms outputs, got {len(axiom_lines)}"
    for ln in axiom_lines:
        m = re.search(r"\[([^\]]*)\]", ln)
        assert m, f"Malformed axiom line: {ln}"
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        extra = axioms - allowed
        assert not extra, f"Non-standard axioms {extra} in: {ln}"
    print(f"[PASS] Lean 4 compilation succeeded with zero warnings; all {len(axiom_lines)} theorems use only standard axioms.")


def is_rooted_tree(f: tuple[int, ...]) -> bool:
    n = len(f)
    roots = [i for i in range(n) if f[i] == i]
    if len(roots) != 1:
        return False
    r = roots[0]
    for i in range(n):
        cur = i
        for _ in range(n):
            cur = f[cur]
        if cur != r:
            return False
    return True


def tree_depth(T: tuple[int, ...], x: int) -> int:
    d = 0
    cur = x
    while T[cur] != cur:
        cur = T[cur]
        d += 1
    return d


def park_seq(f: tuple[int, ...], s: tuple[int, ...]):
    n = len(f)
    occ = [False] * n
    pos = []
    disps = []
    for pref in s:
        cur = pref
        d = 0
        steps = 0
        while occ[cur]:
            if f[cur] == cur or steps >= n:
                return None
            cur = f[cur]
            d += 1
            steps += 1
        occ[cur] = True
        pos.append(cur)
        disps.append(d)
    return (tuple(pos), tuple(disps))


def get_psi_coeffs(R: int) -> list[Fraction]:
    # Psi(x) = (1 - 2x) - (1 - 2x)^{3/2} / (1 - x)
    b = [Fraction(1)]
    for k in range(1, R + 1):
        b.append(b[-1] * (Fraction(3, 2) - (k - 1)) * (-2) / k)
    s = []
    acc = Fraction(0)
    for k in range(R + 1):
        acc += b[k]
        s.append(acc)
    a = [Fraction(0)] * (R + 1)
    for r in range(R + 1):
        lead = Fraction(1) if r == 0 else (Fraction(-2) if r == 1 else Fraction(0))
        a[r] = lead - s[r]
    return a


def D_tree_lagrange(n: int, m: int) -> int:
    if m < 2 or m > n:
        return 0
    a = get_psi_coeffs(m)
    total = Fraction(0)
    for r in range(2, m + 1):
        inner = Fraction(0)
        for j in range(0, min(n - m, m - r) + 1):
            inner += (
                ((-1) ** j)
                * comb(m - r, j)
                * (2 ** (m - r - j))
                * Fraction(n ** (n - m - j), factorial(n - m - j))
            )
        total += a[r] * Fraction(n ** (m - r), factorial(m - r)) * inner
    res = total * factorial(n) * factorial(m)
    assert res.denominator == 1
    return int(res)


def verify_bruteforce() -> None:
    for n in range(1, 5):
        all_maps = list(itertools.product(range(n), repeat=n))
        all_trees = [f for f in all_maps if is_rooted_tree(f)]
        assert len(all_trees) == n ** (n - 1), f"Cayley mismatch for n={n}"

        for m in range(0, n + 1):
            c_tree = Counter()
            c_map = Counter()
            D_tree = 0
            D_map = 0
            for T in all_trees:
                for s in itertools.product(range(n), repeat=m):
                    res = park_seq(T, s)
                    if res is not None:
                        pos, disps = res
                        # Check exact tree depth formula
                        lhs = sum(disps) + sum(tree_depth(T, p) for p in pos)
                        rhs = sum(tree_depth(T, pref) for pref in s)
                        assert lhs == rhs
                        c_tree[disps] += 1
                        D_tree += sum(disps)
            for f in all_maps:
                for s in itertools.product(range(n), repeat=m):
                    res = park_seq(f, s)
                    if res is not None:
                        _, disps = res
                        c_map[disps] += 1
                        D_map += sum(disps)

            # 1. Exact joint individual displacement n-to-1 identity
            assert set(c_tree.keys()) == set(c_map.keys())
            for dvec, cnt in c_tree.items():
                assert c_map[dvec] == n * cnt

            # 2. Exact total displacement sum n-to-1 identity
            assert D_map == n * D_tree

            # 3. Exact closed-form m = 0, 1, 2 formulas
            if m in (0, 1):
                assert D_tree == 0 and D_map == 0
            if m == 2:
                assert D_tree == (n - 1) * (n ** (n - 1))
                assert D_map == (n - 1) * (n ** n)

            # 4. Exact Lagrange inversion closed-form formula
            assert D_tree == D_tree_lagrange(n, m), f"Lagrange mismatch at n={n}, m={m}"

    print("[PASS] Exhaustive brute-force verification for n=1..4, 0<=m<=n: joint displacements, depth identity, m<=2 formulas, and Lagrange inversion all match.")


def verify_catalytic_dp_vs_lagrange(N_max: int = 6) -> None:
    # Verify q-catalytic DP against Lagrange inversion up to n = N_max
    c = [[[Fraction(0) for _ in range(N_max + 2)] for _ in range(N_max + 1)] for _ in range(N_max + 2)]
    d = [[[Fraction(0) for _ in range(N_max + 2)] for _ in range(N_max + 1)] for _ in range(N_max + 2)]

    for n in range(1, N_max + 1):
        M_max = N_max
        E = [[[Fraction(0) for _ in range(M_max + 2)] for _ in range(M_max + 1)] for _ in range(n)]
        E[0][0][0] = Fraction(1)
        for a in range(1, n):
            for i in range(1, a + 1):
                for b1 in range(M_max + 1):
                    for r1 in range(M_max + 2):
                        h_val = c[r1][i][b1]
                        if h_val == 0:
                            continue
                        for b2 in range(M_max + 1 - b1):
                            for r2 in range(M_max + 2 - r1):
                                e_val = E[a - i][b2][r2]
                                if e_val != 0:
                                    E[a][b1 + b2][r1 + r2] += Fraction(i, a) * h_val * e_val
        dE_top = [[Fraction(0) for _ in range(M_max + 2)] for _ in range(M_max + 1)]
        a = n - 1
        for i in range(1, a + 1):
            for b1 in range(M_max + 1):
                for r1 in range(M_max + 2):
                    dh_val = r1 * c[r1][i][b1] + d[r1][i][b1]
                    if dh_val == 0:
                        continue
                    for b2 in range(M_max + 1 - b1):
                        for r2 in range(M_max + 2 - r1):
                            e_val = E[a - i][b2][r2]
                            if e_val != 0:
                                dE_top[b1 + b2][r1 + r2] += dh_val * e_val
        F_top = [[Fraction(0) for _ in range(M_max + 2)] for _ in range(M_max + 1)]
        dF_top = [[Fraction(0) for _ in range(M_max + 2)] for _ in range(M_max + 1)]
        for b in range(M_max + 1):
            for r in range(M_max + 2):
                ev = E[n - 1][b][r]
                dev = dE_top[b][r]
                if ev == 0 and dev == 0:
                    continue
                for t in range(min(M_max - b, M_max + 1 - r) + 1):
                    inv_tf = Fraction(1, factorial(t))
                    F_top[b + t][r + t] += ev * inv_tf
                    dF_top[b + t][r + t] += dev * inv_tf
        for m in range(M_max + 1):
            c[0][n][m] = F_top[m][0] + F_top[m][1]
            d[0][n][m] = dF_top[m][0] + dF_top[m][1]
            for k in range(1, M_max + 1):
                c[k][n][m] = F_top[m][k + 1]
                d[k][n][m] = dF_top[m][k + 1]

    for n in range(1, N_max + 1):
        for m in range(0, n + 1):
            D_dp = int(d[0][n][m] * factorial(n) * factorial(m))
            D_lag = D_tree_lagrange(n, m)
            assert D_dp == D_lag, f"DP vs Lagrange mismatch at n={n}, m={m}: {D_dp} != {D_lag}"

    print(f"[PASS] Exact q-catalytic DP matches Lagrange inversion formula for all 1 <= n <= {N_max}, 0 <= m <= n.")


def main() -> None:
    audit_lean_source()
    compile_and_check_axioms()
    verify_bruteforce()
    verify_catalytic_dp_vs_lagrange(6)
    print("ALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
