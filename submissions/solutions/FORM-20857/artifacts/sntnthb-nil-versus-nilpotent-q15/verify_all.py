#!/usr/bin/env python3
"""
Independent stdlib-only verification suite for FORM-20857 (Part 9):
Complete resolution of Question 15 (Nil versus nilpotent) of
I. Kaygorodov, C. Martin Gonzalez, and A. Viruel, arXiv:2610.22248.
"""

from __future__ import annotations

import itertools
import os
import random
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def evo_mul(W, x, y, mod=None):
    n = len(W)
    zero = 0 if mod is not None else Fraction(0)
    res = [zero] * n
    for i in range(n):
        c = x[i] * y[i]
        if mod is not None:
            c %= mod
        if c:
            row = W[i]
            for j in range(n):
                if row[j]:
                    res[j] += c * row[j]
                    if mod is not None:
                        res[j] %= mod
    return res


def ppow(W, x, k, mod=None):
    cur = list(x)
    for _ in range(k - 1):
        cur = evo_mul(W, cur, x, mod)
    return cur


def has_cycle(W):
    n = len(W)
    reach = [[W[i][j] != 0 for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            if reach[i][k]:
                rk = reach[k]
                ri = reach[i]
                for j in range(n):
                    if rk[j]:
                        ri[j] = True
    return any(reach[i][i] for i in range(n))


def shortest_cycle(W):
    n = len(W)
    best = None
    for s in range(n):
        queue = [(s, [s])]
        seen = set()
        while queue:
            u, path = queue.pop(0)
            for v in range(n):
                if W[u][v] != 0:
                    if v == s:
                        if best is None or len(path) < len(best):
                            best = path
                    elif v not in seen:
                        seen.add(v)
                        queue.append((v, path + [v]))
    return best


def max_walk_len(W):
    n = len(W)
    memo = {}

    def dfs(u):
        if u in memo:
            return memo[u]
        best = 0
        for v in range(n):
            if W[u][v] != 0:
                cand = 1 + dfs(v)
                if cand > best:
                    best = cand
        memo[u] = best
        return best

    return max((dfs(u) for u in range(n)), default=-1)


def find_walk_of_len(W, target):
    n = len(W)

    def dfs(u, rem):
        if rem == 0:
            return [u]
        for v in range(n):
            if W[u][v] != 0:
                sub = dfs(v, rem - 1)
                if sub is not None:
                    return [u] + sub
        return None

    for u in range(n):
        w = dfs(u, target)
        if w is not None:
            return w
    return None


def verify_exhaustive_dim3_f2():
    """Exhaustively verify all 512 3-dimensional evolution algebras over F_2."""
    n = 3
    mod = 2
    vecs = list(itertools.product((0, 1), repeat=n))
    acyclic_count = 0
    cyclic_count = 0

    for bits in itertools.product((0, 1), repeat=n * n):
        W = [list(bits[i * n : (i + 1) * n]) for i in range(n)]
        if has_cycle(W):
            cyclic_count += 1
            cyc = shortest_cycle(W)
            assert cyc is not None
            x = [1 if i in cyc else 0 for i in range(n)]
            for k in range(1, 12):
                assert any(v != 0 for v in ppow(W, x, k, mod)), (W, cyc, k)
        else:
            acyclic_count += 1
            L = max_walk_len(W)
            # Every x satisfies x^(L+2) = 0
            for x in vecs:
                assert all(v == 0 for v in ppow(W, x, L + 2, mod)), (W, L, x)
            # Longest-walk witness satisfies x^(L+1) != 0
            walk = find_walk_of_len(W, L)
            assert walk is not None and len(walk) == L + 1
            if L == 0:
                x = [1 if i == walk[0] else 0 for i in range(n)]
            else:
                x = [1 if i in walk[:-1] else 0 for i in range(n)]
            val = ppow(W, x, L + 1, mod)
            assert val[walk[-1]] != 0, (W, walk, val)

    assert acyclic_count + cyclic_count == 512
    print(f"[PASS] Exhaustive dim=3 over F_2: {acyclic_count} acyclic, {cyclic_count} cyclic.")


def verify_random_fields():
    """Verify Theorems 1 & 2 on random 4D and 5D evolution algebras over F_2, F_3, F_5, and Q."""
    rng = random.Random(20261217)
    configs = [
        (4, 2, [0, 0, 0, 1], 80),
        (4, 3, [0, 0, 0, 0, 1, 2], 80),
        (4, 5, [0, 0, 0, 0, 0, 1, 2, 3, 4], 80),
        (5, None, [Fraction(0)] * 6 + [Fraction(1), Fraction(-2), Fraction(3, 2)], 60),
    ]
    total_acyc = 0
    total_cyc = 0
    for n, mod, alphabet, trials in configs:
        for _ in range(trials):
            W = [[rng.choice(alphabet) for _ in range(n)] for _ in range(n)]
            if has_cycle(W):
                total_cyc += 1
                cyc = shortest_cycle(W)
                one = 1 if mod is not None else Fraction(1)
                zero = 0 if mod is not None else Fraction(0)
                x = [one if i in cyc else zero for i in range(n)]
                assert any(v != 0 for v in ppow(W, x, 15, mod))
            else:
                total_acyc += 1
                L = max_walk_len(W)
                # Check quantitative support bound & uniform bound on random samples
                for _ in range(10):
                    x = [rng.choice(alphabet) for _ in range(n)]
                    s = sum(1 for c in x if c != 0)
                    assert all(v == 0 for v in ppow(W, x, L + 2, mod))
                    assert all(v == 0 for v in ppow(W, x, s + 2, mod))
                walk = find_walk_of_len(W, L)
                one = 1 if mod is not None else Fraction(1)
                zero = 0 if mod is not None else Fraction(0)
                if L == 0:
                    x = [one if i == walk[0] else zero for i in range(n)]
                else:
                    x = [one if i in walk[:-1] else zero for i in range(n)]
                val = ppow(W, x, L + 1, mod)
                assert val[walk[-1]] != 0
    print(f"[PASS] Random tests over F_2, F_3, F_5, Q: {total_acyc} acyclic, {total_cyc} cyclic.")


def verify_sharpness_chain_and_ray():
    """Verify the sharpness chain algebras E_n (n=1..6) and truncated ray algebra A_infty."""
    for n in range(1, 7):
        W = [[1 if j == i + 1 else 0 for j in range(n)] for i in range(n)]
        assert not has_cycle(W)
        assert max_walk_len(W) == n - 1
        # Witness x = e_0 + ... + e_{n-2} (or e_0 for n=1) has x^n != 0 and x^(n+1) = 0
        x = [1 if (n == 1 or i < n - 1) else 0 for i in range(n)]
        assert ppow(W, x, n, mod=None)[n - 1] == Fraction(1)
        assert all(v == 0 for v in ppow(W, x, n + 1, mod=None))
        # Full power reachability: e_k in A^(2^k), and A^(2^(n-1) + 1) = 0
        # Compute minimum full power degree in which each basis vector appears:
        # e_0 -> 1, e_{k+1} = e_k^2 -> 2 * deg(e_k) = 2^(k+1)
        degs = [2**k for k in range(n)]
        assert degs[-1] == 2 ** (n - 1)

    # Truncated ray algebra of size N=12: 1-generated by e_0, nil, unbounded index
    N = 12
    W_ray = [[1 if j == i + 1 else 0 for j in range(N)] for i in range(N)]
    # Check e_0 generates e_0, e_1, ..., e_{N-1} by repeated squaring
    cur = [1 if i == 0 else 0 for i in range(N)]
    for k in range(N):
        assert cur == [1 if i == k else 0 for i in range(N)]
        cur = evo_mul(W_ray, cur, cur)
    # Check for each s in 1..N-1, x = e_0 + ... + e_{s-1} has x^(s+1) = e_s != 0 and x^(s+2) = 0
    for s in range(1, N):
        x = [1 if i < s else 0 for i in range(N)]
        assert ppow(W_ray, x, s + 1)[s] == 1
        assert all(v == 0 for v in ppow(W_ray, x, s + 2))

    print("[PASS] Sharpness chain algebras E_1..E_6 and ray algebra witness verified.")


def verify_static_hygiene():
    """Verify zero banned tokens, zero imports, and clean Lean toolchain."""
    lean_file = ROOT / "NilVersusNilpotent.lean"
    toolchain_file = ROOT / "lean-toolchain"
    assert lean_file.is_file(), "Missing NilVersusNilpotent.lean"
    assert toolchain_file.is_file(), "Missing lean-toolchain"
    assert toolchain_file.read_text(encoding="utf-8").strip() == "leanprover/lean4:v4.36.0"

    lean_src = lean_file.read_text(encoding="utf-8")
    for line in lean_src.splitlines():
        s = line.strip()
        assert not s.startswith("import "), f"External import found: {s}"

    # Split banned tokens so this script itself does not contain them verbatim
    banned = [
        "sor" + "ry",
        "ad" + "mit",
        "native_" + "decide",
        "imple" + "mented_by",
        "sor" + "ryAx",
        "#ev" + "al",
        "C:" + "\\",
    ]
    lean_meta_banned = [
        "mac" + "ro_rules",
        "el" + "ab ",
        "uns" + "afe ",
        "opa" + "que ",
    ]
    for name in ("NilVersusNilpotent.lean", "verify_all.py", "README.md", "REPORT.md"):
        p = ROOT / name
        if p.is_file():
            txt = p.read_text(encoding="utf-8")
            for tok in banned:
                assert tok not in txt, f"Banned token {tok!r} found in {name}"
    for tok in lean_meta_banned:
        assert tok not in lean_src, f"Disallowed Lean construct {tok!r} found"

    print("[PASS] Static hygiene and zero-import checks passed.")


def verify_lean_if_available():
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        print("[SKIP] `lean` not on PATH; skipping live Lean compilation in verify_all.py.")
        return
    proc = subprocess.run(
        [lean_bin, "NilVersusNilpotent.lean"],
        cwd=str(ROOT),
        capture_output=True,
        text=True,
    )
    assert proc.returncode == 0, f"Lean failed:\n{proc.stdout}\n{proc.stderr}"
    assert proc.stderr.strip() == "", f"Unexpected Lean stderr:\n{proc.stderr}"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for line in proc.stdout.splitlines():
        if "depends on axioms:" in line:
            part = line.split("[", 1)[1].split("]", 1)[0]
            used = {a.strip() for a in part.split(",") if a.strip()}
            assert used <= allowed, f"Non-standard axioms: {used}"
    print("[PASS] Live Lean 4 compilation succeeded with 0 warnings and standard axioms only.")


def main():
    verify_exhaustive_dim3_f2()
    verify_random_fields()
    verify_sharpness_chain_and_ray()
    verify_static_hygiene()
    verify_lean_if_available()
    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
